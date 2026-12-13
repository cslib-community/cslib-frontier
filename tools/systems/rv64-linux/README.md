# RV64 Linux ABI probe

The probe is a small freestanding ELF that exercises two Linux system calls. A
`write` to file descriptor `-1` must return `-EBADF`. A second `write` sends
the three bytes `OK\n` to standard output. The probe exits with status 42
only if both return values match.

`guest_init.c` runs as PID 1 in a temporary initramfs. It starts the probe as
a child, checks its exit status with `wait4`, and powers down the guest. The
runner checks the serial console for the expected output and supervisor
message. The guest has one hart and no virtual network interface.

## Run it

Use Python 3.9 or later, LLVM Clang with the RISC-V target, LLD, and
`qemu-system-riscv64` with its default OpenSBI firmware. From this directory:

```sh
curl -fL 'https://deb.debian.org/debian/dists/trixie/main/installer-riscv64/20250803+deb13u8/images/netboot/debian-installer/riscv64/linux' -o /tmp/cslib-rv64-linux
python3 run_guest.py /tmp/cslib-rv64-linux
```

On Apple Silicon with Homebrew LLVM, pass
`--clang /opt/homebrew/opt/llvm/bin/clang`. The runner checks the kernel's
SHA-256 against the [Debian installer manifest][debian]. The checked run used Debian Linux
`6.12.117+deb13-riscv64`, QEMU 11.0.3, OpenSBI 1.7, and LLVM 22.1.7.

```text
Probe ELF SHA-256 186f3a9fe706b2ca565ee9cef19e95833465515a86d87c955f4e65b3f59f34b2
Guest kernel 6.12.117+deb13-riscv64
OK
CSLIB ABI probe exited 42
```

This run checks one compiled executable on a named guest. The next step in
[#11885][issue] is to connect the ELF bytes to a Lean execution theorem with
an explicit syscall contract. The tested branch requires descriptor 1 to
accept all three bytes. Partial writes take the failure path.

[debian]: https://deb.debian.org/debian/dists/trixie/main/installer-riscv64/20250803+deb13u8/images/SHA256SUMS
[issue]: https://github.com/cslib-community/cslib-frontier/issues/11885
