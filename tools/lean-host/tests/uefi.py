"""Check that the UEFI image serves a store the core built as the Java host does, and keeps what it commits.

Run python -B tools/lean-host/tests/uefi.py after building readings-census, the Java host and, with clang on PATH,
  cargo +nightly build --release --target x86_64-unknown-uefi (in engine/os).
QEMU boots the image under its own firmware, without hardware acceleration, from a volume with the store directory.
Its programs are looked for on PATH and in Program Files. The volume is a copy: the test cuts the power.
"""

import os
import shutil
import socket
import subprocess
import sys
import time
import unittest

import hosts
from effects import ROOT

EFI = ROOT / "engine/os/target/x86_64-unknown-uefi/release/arest-os.efi"
QEMU_DIR = os.path.join(os.environ.get("ProgramFiles", ""), "qemu")
PATHS = os.pathsep.join([os.environ["PATH"], QEMU_DIR])
QEMU, IMG = (shutil.which(name, path=PATHS) for name in ("qemu-system-x86_64", "qemu-img"))


class Uefi(hosts.PeerHttp):
    """The requests of hosts.py, on firmware. Any name reaches this server, so a foreign Host is no reason to refuse."""

    def boot(self):
        """Start the machine and wait for the server's line on its console."""
        console = self.root / "serial.log"
        console.unlink(missing_ok=True)
        with socket.socket() as free:
            free.bind(("127.0.0.1", 0))
            self.port = free.getsockname()[1]
        self.machine = subprocess.Popen([
            QEMU, "-machine", "q35", "-m", "2048M", "-cpu", "max", "-display", "none", "-no-reboot",
            "-device", "virtio-rng-pci", "-device", "virtio-net-pci,netdev=n0",
            "-netdev", f"user,id=n0,hostfwd=tcp:127.0.0.1:{self.port}-:80",
            "-drive", "if=pflash,format=raw,readonly=on,file=code.fd", "-drive", "if=pflash,format=raw,file=vars.fd",
            "-drive", "format=raw,file=disk.img", "-serial", "file:serial.log"],
            cwd=self.root, stdout=subprocess.DEVNULL, stderr=subprocess.DEVNULL)
        self.addCleanup(self.machine.wait, 30)
        self.addCleanup(self.machine.kill)
        for _ in range(240):
            time.sleep(1)
            said = console.read_text(encoding="utf-8", errors="replace") if console.exists() else ""
            if "wire: listening" in said:
                return
            if "refused:" in said or "panicked" in said or self.machine.poll() is not None:
                break
        self.fail(said[-1500:])

    def test_requests(self):
        self.assertTrue(QEMU and IMG, "QEMU is not installed")
        requests = [r for r in hosts.REQUESTS if "Host" not in r[2]]
        for name in ("requests", "arest"):
            shutil.copytree(self.root / "registry", self.root / name)
        self.start("Host", "requests", "--http", "0")
        theirs = [self.ask(*request) for request in requests]

        volume = self.root / "volume"
        (volume / "EFI/BOOT").mkdir(parents=True)
        shutil.copyfile(EFI, volume / "EFI/BOOT/BOOTX64.EFI")
        shutil.move(self.root / "arest", volume / "arest")
        for part in ("base", "sqlite"):
            shutil.copyfile(ROOT / "lambda" / part, volume / "arest" / part)
        subprocess.run([IMG, "convert", "-O", "raw", "fat:volume", "disk.img"], cwd=self.root, check=True)
        firmware = os.path.join(os.path.dirname(QEMU), "share")
        shutil.copyfile(os.path.join(firmware, "edk2-x86_64-code.fd"), self.root / "code.fd")
        shutil.copyfile(os.path.join(firmware, "edk2-i386-vars.fd"), self.root / "vars.fd")
        began = time.monotonic()
        self.boot()
        print(f"booted in {time.monotonic() - began:.0f} s", file=sys.stderr)
        for request, expected in zip(requests, theirs):
            with self.subTest(request=request):
                began = time.monotonic()
                self.assertEqual(self.ask(*request), expected)
                print(f"{time.monotonic() - began:6.2f} s  {request[0]} {request[1]}", file=sys.stderr)
        item = "/SupportCase/SC-1042"
        before = self.ask("GET", item, {}, None)
        self.assertEqual(before[2]["state"], "Closed")
        self.machine.kill()
        self.machine.wait(30)
        self.boot()
        self.assertEqual(self.ask("GET", item, {}, None), before)


if __name__ == "__main__":
    unittest.main(argv=[sys.argv[0], "Uefi", *sys.argv[1:]])
