//! Small blocks from lists of free ones, for a sequence lives shortly and the system's own allocator is slow at that.
use std::alloc::{GlobalAlloc, Layout, System};
use std::cell::Cell;
use std::ptr::null_mut;

const STEP: usize = 16;
const CLASSES: usize = 32;
const CHUNK: usize = 1 << 20;
struct Lists {
    free: [Cell<*mut u8>; CLASSES],
    at: Cell<*mut u8>,
    left: Cell<usize>,
}
thread_local! {
    static LISTS: Lists = const { Lists { free: [const { Cell::new(null_mut()) }; CLASSES], at: Cell::new(null_mut()), left: Cell::new(0) } };
}
fn class(l: Layout) -> Option<usize> {
    if l.align() <= STEP && l.size() > 0 && l.size() <= STEP * CLASSES { Some((l.size() - 1) / STEP) } else { None }
}
pub struct Small;
// A free block holds the address of the next one, and a block that is freed goes to the list of the thread that frees it.
unsafe impl GlobalAlloc for Small {
    unsafe fn alloc(&self, l: Layout) -> *mut u8 {
        let Some(c) = class(l) else { return unsafe { System.alloc(l) } };
        LISTS.with(|s| {
            let p = s.free[c].get();
            if !p.is_null() {
                s.free[c].set(unsafe { *(p as *mut *mut u8) });
                return p;
            }
            let n = (c + 1) * STEP;
            if s.left.get() < n {
                let p = unsafe { System.alloc(Layout::from_size_align_unchecked(CHUNK, STEP)) };
                if p.is_null() {
                    return p;
                }
                s.at.set(p);
                s.left.set(CHUNK);
            }
            let p = s.at.get();
            s.at.set(unsafe { p.add(n) });
            s.left.set(s.left.get() - n);
            p
        })
    }
    unsafe fn dealloc(&self, p: *mut u8, l: Layout) {
        match class(l) {
            None => unsafe { System.dealloc(p, l) },
            Some(c) => LISTS.with(|s| {
                unsafe { *(p as *mut *mut u8) = s.free[c].get() };
                s.free[c].set(p);
            }),
        }
    }
}
