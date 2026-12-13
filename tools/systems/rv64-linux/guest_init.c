/* SPDX-License-Identifier: Apache-2.0 */

/* Minimal Linux initramfs supervisor for the RV64 ABI probe. */
enum {
    SYS_WRITE = 64,
    SYS_EXIT = 93,
    SYS_REBOOT = 142,
    SYS_CLONE = 220,
    SYS_EXECVE = 221,
    SYS_WAIT4 = 260,
};

enum {
    STDOUT = 1,
    SIGCHLD = 17,
    PROBE_SUCCESS = 42,
    EXEC_FAILED = 127,
};

static long syscall5(long number, long first, long second, long third, long fourth, long fifth)
{
    register long a0 __asm__("a0") = first;
    register long a1 __asm__("a1") = second;
    register long a2 __asm__("a2") = third;
    register long a3 __asm__("a3") = fourth;
    register long a4 __asm__("a4") = fifth;
    register long a7 __asm__("a7") = number;
    __asm__ volatile ("ecall" : "+r"(a0) : "r"(a1), "r"(a2), "r"(a3), "r"(a4), "r"(a7) : "memory");
    return a0;
}

#define WRITE_LITERAL(s) syscall5(SYS_WRITE, STDOUT, (long)(s), sizeof(s) - 1, 0, 0)

__attribute__((noreturn)) void _start(void)
{
    const char *argv[] = {"/probe", 0};
    const char *envp[] = {0};
    int status = 0;
    /* Giving clone only SIGCHLD creates a separate process with a copied stack. */
    long pid = syscall5(SYS_CLONE, SIGCHLD, 0, 0, 0, 0);
    if (pid == 0) {
        syscall5(SYS_EXECVE, (long)argv[0], (long)argv, (long)envp, 0, 0);
        syscall5(SYS_EXIT, EXEC_FAILED, 0, 0, 0, 0);
    } else if (pid > 0 && syscall5(SYS_WAIT4, pid, (long)&status, 0, 0, 0) == pid
               && status == (PROBE_SUCCESS << 8)) {
        WRITE_LITERAL("CSLIB ABI probe exited 42\n");
    } else {
        WRITE_LITERAL("CSLIB ABI probe failed\n");
    }
    /* Linux reboot magic values followed by LINUX_REBOOT_CMD_POWER_OFF. */
    syscall5(SYS_REBOOT, 0xfee1dead, 0x28121969, 0x4321fedc, 0, 0);
    for (;;) {
        __asm__ volatile ("nop");
    }
}
