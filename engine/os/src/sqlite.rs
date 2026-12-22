//! What SQLite asks of an operating system, on firmware: a file system over the boot volume, and the few functions of
//! the C library it calls (libc/). One program runs and nothing else opens the volume, so a lock is always granted.
//! SQLite is built with SQLITE_OS_OTHER and calls sqlite3_os_init for its file system.
use rusqlite::ffi::*;
use std::ffi::{c_char, c_int, c_void, CStr};
use std::fs::{File, OpenOptions};
use std::io::{Read, Seek, SeekFrom, Write};
use std::mem::size_of;

// ---- the file system ---------------------------------------------------------------------------------------------

#[repr(C)]
struct Handle { base: sqlite3_file, file: *mut Open }
struct Open { file: File, size: u64, path: String, scratch: bool }

unsafe fn open_of<'a>(f: *mut sqlite3_file) -> &'a mut Open { &mut *(*f.cast::<Handle>()).file }
unsafe fn path_of(p: *const c_char) -> String { CStr::from_ptr(p).to_string_lossy().into_owned() }

fn code(r: std::io::Result<()>, wrong: c_int) -> c_int { if r.is_ok() { SQLITE_OK } else { wrong } }

unsafe extern "C" fn open(_: *mut sqlite3_vfs, name: *const c_char, f: *mut sqlite3_file, flags: c_int, out: *mut c_int) -> c_int {
    (*f).pMethods = std::ptr::null();
    // a file without a name is a temporary one, which SQLITE_TEMP_STORE=3 keeps in memory
    if name.is_null() { return SQLITE_CANTOPEN; }
    let path = path_of(name);
    let write = flags & SQLITE_OPEN_READWRITE != 0;
    let mut how = OpenOptions::new();
    how.read(true).write(write);
    if flags & SQLITE_OPEN_CREATE != 0 && !std::fs::exists(&path).unwrap_or(false) { how.create(true); }
    let opened = how.open(&path).and_then(|file| Ok((file.metadata()?.len(), file)));
    let Ok((size, file)) = opened else { return SQLITE_CANTOPEN };
    let scratch = flags & SQLITE_OPEN_DELETEONCLOSE != 0;
    (*f.cast::<Handle>()).file = Box::into_raw(Box::new(Open { file, size, path, scratch }));
    (*f).pMethods = &METHODS;
    if !out.is_null() { *out = flags; }
    SQLITE_OK
}

unsafe extern "C" fn close(f: *mut sqlite3_file) -> c_int {
    let open = Box::from_raw((*f.cast::<Handle>()).file);
    (*f).pMethods = std::ptr::null();
    let Open { file, path, scratch, .. } = *open;
    drop(file);
    if scratch { let _ = std::fs::remove_file(path); }
    SQLITE_OK
}

unsafe extern "C" fn read(f: *mut sqlite3_file, to: *mut c_void, n: c_int, at: sqlite3_int64) -> c_int {
    let (open, to) = (open_of(f), std::slice::from_raw_parts_mut(to.cast::<u8>(), n as usize));
    // the firmware refuses a read that starts past the end
    let have = open.size.saturating_sub(at as u64).min(n as u64) as usize;
    let (found, past) = to.split_at_mut(have);
    past.fill(0);
    if have > 0 && open.file.seek(SeekFrom::Start(at as u64)).and_then(|_| open.file.read_exact(found)).is_err() { return SQLITE_IOERR_READ; }
    if past.is_empty() { SQLITE_OK } else { SQLITE_IOERR_SHORT_READ }
}

unsafe extern "C" fn write(f: *mut sqlite3_file, from: *const c_void, n: c_int, at: sqlite3_int64) -> c_int {
    let (open, from) = (open_of(f), std::slice::from_raw_parts(from.cast::<u8>(), n as usize));
    let r = open.file.seek(SeekFrom::Start(at as u64)).and_then(|_| open.file.write_all(from));
    if r.is_ok() { open.size = open.size.max(at as u64 + n as u64); }
    code(r, SQLITE_IOERR_WRITE)
}

unsafe extern "C" fn truncate(f: *mut sqlite3_file, size: sqlite3_int64) -> c_int {
    let open = open_of(f);
    let r = open.file.set_len(size as u64);
    if r.is_ok() { open.size = size as u64; }
    code(r, SQLITE_IOERR_TRUNCATE)
}

unsafe extern "C" fn sync(f: *mut sqlite3_file, _: c_int) -> c_int { code(open_of(f).file.sync_all(), SQLITE_IOERR_FSYNC) }
unsafe extern "C" fn file_size(f: *mut sqlite3_file, out: *mut sqlite3_int64) -> c_int { *out = open_of(f).size as i64; SQLITE_OK }
unsafe extern "C" fn lock(_: *mut sqlite3_file, _: c_int) -> c_int { SQLITE_OK }
unsafe extern "C" fn reserved(_: *mut sqlite3_file, out: *mut c_int) -> c_int { *out = 0; SQLITE_OK }
unsafe extern "C" fn control(_: *mut sqlite3_file, _: c_int, _: *mut c_void) -> c_int { SQLITE_NOTFOUND }
unsafe extern "C" fn sector(_: *mut sqlite3_file) -> c_int { 4096 }
unsafe extern "C" fn device(_: *mut sqlite3_file) -> c_int { 0 }

static METHODS: sqlite3_io_methods = sqlite3_io_methods {
    iVersion: 1, xClose: Some(close), xRead: Some(read), xWrite: Some(write), xTruncate: Some(truncate), xSync: Some(sync),
    xFileSize: Some(file_size), xLock: Some(lock), xUnlock: Some(lock), xCheckReservedLock: Some(reserved), xFileControl: Some(control),
    xSectorSize: Some(sector), xDeviceCharacteristics: Some(device), xShmMap: None, xShmLock: None, xShmBarrier: None, xShmUnmap: None,
    xFetch: None, xUnfetch: None,
};

unsafe extern "C" fn delete(_: *mut sqlite3_vfs, name: *const c_char, _: c_int) -> c_int {
    let path = path_of(name);
    if !std::fs::exists(&path).unwrap_or(false) { return SQLITE_IOERR_DELETE_NOENT; }
    code(std::fs::remove_file(path), SQLITE_IOERR_DELETE)
}

unsafe extern "C" fn access(_: *mut sqlite3_vfs, name: *const c_char, _: c_int, out: *mut c_int) -> c_int {
    *out = std::fs::exists(path_of(name)).unwrap_or(false) as c_int;
    SQLITE_OK
}

// a path is already whole: every one here starts at the volume's root
unsafe extern "C" fn full(_: *mut sqlite3_vfs, name: *const c_char, n: c_int, out: *mut c_char) -> c_int {
    let b = CStr::from_ptr(name).to_bytes_with_nul();
    if b.len() > n as usize { return SQLITE_CANTOPEN; }
    std::ptr::copy_nonoverlapping(b.as_ptr().cast(), out, b.len());
    SQLITE_OK
}

unsafe extern "C" fn random(_: *mut sqlite3_vfs, n: c_int, out: *mut c_char) -> c_int {
    let mut b = std::hash::BuildHasher::hash_one(&std::hash::RandomState::new(), n).to_le_bytes().into_iter().cycle();
    for i in 0..n as usize { *out.add(i) = b.next().unwrap() as c_char; }
    n
}

unsafe extern "C" fn sleep(_: *mut sqlite3_vfs, micros: c_int) -> c_int {
    std::thread::sleep(std::time::Duration::from_micros(micros as u64));
    micros
}

// the Julian day, in milliseconds
unsafe extern "C" fn now(_: *mut sqlite3_vfs, out: *mut sqlite3_int64) -> c_int {
    let Ok(t) = std::time::SystemTime::now().duration_since(std::time::UNIX_EPOCH) else { return SQLITE_ERROR };
    *out = 210_866_760_000_000 + t.as_millis() as i64;
    SQLITE_OK
}

unsafe extern "C" fn day(v: *mut sqlite3_vfs, out: *mut f64) -> c_int {
    let mut ms = 0;
    let r = now(v, &mut ms);
    *out = ms as f64 / 86_400_000.0;
    r
}

unsafe extern "C" fn last(_: *mut sqlite3_vfs, _: c_int, _: *mut c_char) -> c_int { 0 }

#[no_mangle]
unsafe extern "C" fn sqlite3_os_init() -> c_int {
    let vfs = sqlite3_vfs {
        iVersion: 2, szOsFile: size_of::<Handle>() as c_int, mxPathname: 512, pNext: std::ptr::null_mut(), zName: c"firmware".as_ptr(),
        pAppData: std::ptr::null_mut(), xOpen: Some(open), xDelete: Some(delete), xAccess: Some(access), xFullPathname: Some(full),
        xDlOpen: None, xDlError: None, xDlSym: None, xDlClose: None, xRandomness: Some(random), xSleep: Some(sleep), xCurrentTime: Some(day),
        xGetLastError: Some(last), xCurrentTimeInt64: Some(now), xSetSystemCall: None, xGetSystemCall: None, xNextSystemCall: None,
    };
    sqlite3_vfs_register(Box::leak(Box::new(vfs)), 1)
}

#[no_mangle]
extern "C" fn sqlite3_os_end() -> c_int { SQLITE_OK }

// ---- mutexes: one thread runs, so to take one is nothing --------------------------------------------------------

unsafe extern "C" fn mutex() -> c_int { SQLITE_OK }
// rusqlite refuses the value SQLite's own no-op mutexes have, taking it for a library that threads might share unsafely
unsafe extern "C" fn mutex_new(_: c_int) -> *mut sqlite3_mutex { 16 as *mut _ }
unsafe extern "C" fn mutex_take(_: *mut sqlite3_mutex) {}
unsafe extern "C" fn mutex_try(_: *mut sqlite3_mutex) -> c_int { SQLITE_OK }
unsafe extern "C" fn mutex_held(_: *mut sqlite3_mutex) -> c_int { 1 }

static MUTEXES: sqlite3_mutex_methods = sqlite3_mutex_methods {
    xMutexInit: Some(mutex), xMutexEnd: Some(mutex), xMutexAlloc: Some(mutex_new), xMutexFree: Some(mutex_take), xMutexEnter: Some(mutex_take),
    xMutexTry: Some(mutex_try), xMutexLeave: Some(mutex_take), xMutexHeld: Some(mutex_held), xMutexNotheld: Some(mutex_held),
};

/// Before the first database is opened.
pub fn configure() -> Result<(), String> {
    match unsafe { sqlite3_config(SQLITE_CONFIG_MUTEX, &MUTEXES as *const sqlite3_mutex_methods) } {
        SQLITE_OK => Ok(()),
        code => Err(format!("SQLite takes no mutexes: {}", code)),
    }
}

// ---- the C library: what compiler_builtins does not already give ---------------------------------------------------

// a block remembers its size in the 16 bytes before it
unsafe fn layout(n: usize) -> std::alloc::Layout { std::alloc::Layout::from_size_align_unchecked(n + 16, 16) }

#[no_mangle]
unsafe extern "C" fn malloc(n: usize) -> *mut c_void {
    if n > isize::MAX as usize - 32 { return std::ptr::null_mut(); }
    let p = std::alloc::alloc(layout(n));
    if p.is_null() { return p.cast(); }
    p.cast::<usize>().write(n);
    p.add(16).cast()
}

#[no_mangle]
unsafe extern "C" fn free(p: *mut c_void) {
    if p.is_null() { return; }
    let p = p.cast::<u8>().sub(16);
    std::alloc::dealloc(p, layout(p.cast::<usize>().read()));
}

#[no_mangle]
unsafe extern "C" fn realloc(p: *mut c_void, n: usize) -> *mut c_void {
    if p.is_null() { return malloc(n); }
    let new = malloc(n);
    if !new.is_null() {
        std::ptr::copy_nonoverlapping(p.cast::<u8>(), new.cast(), n.min(p.cast::<u8>().sub(16).cast::<usize>().read()));
        free(p);
    }
    new
}

unsafe fn bytes<'a>(p: *const c_char) -> &'a [u8] { CStr::from_ptr(p).to_bytes_with_nul() }

#[no_mangle]
unsafe extern "C" fn strncmp(x: *const c_char, y: *const c_char, n: usize) -> c_int {
    for i in 0..n {
        let (c, d) = (*x.add(i) as u8, *y.add(i) as u8);
        if c != d || c == 0 { return c as c_int - d as c_int; }
    }
    0
}
#[no_mangle]
unsafe extern "C" fn strcmp(x: *const c_char, y: *const c_char) -> c_int { strncmp(x, y, usize::MAX) }
#[no_mangle]
unsafe extern "C" fn memchr(s: *const c_void, c: c_int, n: usize) -> *const c_void {
    std::slice::from_raw_parts(s.cast::<u8>(), n).iter().position(|b| *b == c as u8).map_or(std::ptr::null(), |i| s.add(i))
}
#[no_mangle]
unsafe extern "C" fn strchr(s: *const c_char, c: c_int) -> *const c_char {
    bytes(s).iter().position(|b| *b == c as u8).map_or(std::ptr::null(), |i| s.add(i))
}
#[no_mangle]
unsafe extern "C" fn strrchr(s: *const c_char, c: c_int) -> *const c_char {
    bytes(s).iter().rposition(|b| *b == c as u8).map_or(std::ptr::null(), |i| s.add(i))
}
#[no_mangle]
unsafe extern "C" fn strcspn(s: *const c_char, of: *const c_char) -> usize { bytes(s).iter().position(|b| bytes(of).contains(b)).unwrap_or(0) }
#[no_mangle]
unsafe extern "C" fn strspn(s: *const c_char, of: *const c_char) -> usize {
    let of = CStr::from_ptr(of).to_bytes();
    bytes(s).iter().position(|b| !of.contains(b)).unwrap_or(0)
}
