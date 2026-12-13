# SPDX-License-Identifier: Apache-2.0

"""Build the probe and run it in a pinned Debian kernel, using an isolated initramfs."""
import argparse
import hashlib
import pathlib
import re
import stat
import subprocess
import tempfile

KERNEL_SHA256 = "6666d20333fbc37f4ed797cbce0e790abb73abba0c9a6ca8734e676dbbc05127"
SOURCE = pathlib.Path(__file__).resolve().parent


def build_elf(clang: str, linker: str, source: str, target: pathlib.Path) -> None:
    obj = target.with_suffix(".o")
    subprocess.run(
        [clang, "--target=riscv64-unknown-linux-gnu", "-march=rv64i", "-mabi=lp64",
         "-mno-relax", "-ffreestanding", "-fno-stack-protector", "-O2", "-c",
         str(SOURCE / source), "-o", str(obj)],
        check=True,
    )
    subprocess.run([linker, "-m", "elf64lriscv", "--no-relax", "-static",
                    "-e", "_start", "-o", str(target), str(obj)], check=True)


def newc_entry(
    archive: bytearray,
    inode: int,
    name: str,
    mode: int,
    contents: bytes = b"",
    device: tuple[int, int] = (0, 0),
) -> None:
    """Append one four-byte-aligned initramfs entry, including its null-terminated name."""
    name_bytes = name.encode() + b"\0"
    fields = [inode, mode, 0, 0, 1, 0, len(contents), 0, 0, *device, len(name_bytes), 0]
    archive.extend(b"070701")
    archive.extend("".join(f"{field:08x}" for field in fields).encode())
    archive.extend(name_bytes)
    archive.extend(b"\0" * (-len(archive) % 4))
    archive.extend(contents)
    archive.extend(b"\0" * (-len(archive) % 4))


def main() -> None:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("kernel", type=pathlib.Path)
    parser.add_argument("--clang", default="clang")
    parser.add_argument("--ld", default="ld.lld")
    parser.add_argument("--qemu", default="qemu-system-riscv64")
    args = parser.parse_args()
    if hashlib.sha256(args.kernel.read_bytes()).hexdigest() != KERNEL_SHA256:
        parser.error("kernel hash differs from the selected Debian kernel")

    with tempfile.TemporaryDirectory(prefix="cslib-rv64-") as scratch:
        output = pathlib.Path(scratch)
        build_elf(args.clang, args.ld, "probe.S", output / "probe")
        build_elf(args.clang, args.ld, "guest_init.c", output / "init")
        probe = (output / "probe").read_bytes()
        print("Probe ELF SHA-256", hashlib.sha256(probe).hexdigest(), flush=True)
        archive = bytearray()
        newc_entry(archive, 1, "dev", stat.S_IFDIR | 0o755)
        newc_entry(archive, 2, "dev/console", stat.S_IFCHR | 0o600, device=(5, 1))
        newc_entry(archive, 3, "init", stat.S_IFREG | 0o755, (output / "init").read_bytes())
        newc_entry(archive, 4, "probe", stat.S_IFREG | 0o755, probe)
        newc_entry(archive, 5, "TRAILER!!!", 0)
        initrd = output / "initramfs.cpio"
        initrd.write_bytes(archive)
        command = [
            args.qemu, "-machine", "virt", "-m", "256M", "-smp", "1", "-bios", "default",
            "-nographic", "-nic", "none", "-no-reboot", "-kernel", str(args.kernel),
            "-initrd", str(initrd), "-append", "console=ttyS0 rdinit=/init panic=-1",
        ]
        try:
            result = subprocess.run(
                command, stdout=subprocess.PIPE, stderr=subprocess.STDOUT, timeout=45,
            )
        except subprocess.TimeoutExpired as error:
            print((error.stdout or b"").decode("utf-8", errors="replace"), end="")
            raise SystemExit("guest did not shut down within 45 seconds") from None
        terminal = result.stdout.replace(b"\r\n", b"\n")
        version = re.search(rb"(?m)^.*Linux version ([^ ]+) ", terminal)
        observation = re.search(rb"(?m)^OK\nCSLIB ABI probe exited 42\n", terminal)
        if result.returncode or version is None or observation is None:
            print(terminal.decode("utf-8", errors="replace"), end="")
            raise SystemExit("guest did not boot and report the expected stdout and exit status")
        print("Guest kernel", version.group(1).decode("ascii"))
        print(observation.group().decode("ascii"), end="")


if __name__ == "__main__":
    main()
