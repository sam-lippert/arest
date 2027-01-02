# engine/os

One app served by the core on bare UEFI firmware, with no operating system
under it. It is the [Rust host](../../tools/rust-host/README.md) in a boot
image: the same evaluator, registrations and HTTP. `src/sqlite.rs` gives SQLite
a file system over the volume the image booted from, so what is committed stays
when the power goes.

## Build

With the nightly toolchain, its `x86_64-unknown-uefi` target, and `clang` on
`PATH` (Visual Studio's is in `VC/Tools/Llvm/x64/bin`):

```sh
cargo +nightly build --release --target x86_64-unknown-uefi
```

`--features mini` builds a console instead, which takes a verb and its JSON
arguments, and `--features full` shows the panes on the screen.

## Boot

The volume holds the image and a store directory that the Java host compiled:

```
EFI/BOOT/BOOTX64.EFI
arest/base            lambda/base
arest/sqlite          lambda/sqlite
arest/app.lam
arest/store.db
```

`python -B tools/lean-host/tests/uefi.py` boots one under QEMU, holds its
answers to the Java host's, and cuts the power after a write.

## What it does not do

- The address is fixed: 10.0.2.15, the one QEMU's network gives.
- A request says nothing of who sends it, so it is nobody's, and the app
  decides what anyone may do. There is no encryption on the wire either.
- One request is answered at a time. There are no event streams.
- It makes no calls outside. One the app owes is recorded as failed, as any
  call is that gets no reply.
- It checks no signature. `crypt:verify` is bottom there, an unresolved atom.
- There is no write-ahead log. SQLite asks the firmware to flush each commit.
