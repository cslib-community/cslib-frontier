# SPDX-License-Identifier: Apache-2.0

#define SYS_WRITE 64
#define SYS_EXIT 93
#define STDOUT 1
#define EBADF 9
#define SUCCESS_STATUS 42

    .option norelax
    .text
    .globl _start
_start:
    li a0, -1
    lla a1, message
    li a2, message_end - message
    li a7, SYS_WRITE
    ecall                   # write returns -EBADF
    li t0, -EBADF
    bne a0, t0, failed

    li a0, STDOUT
    lla a1, message
    li a2, message_end - message
    li a7, SYS_WRITE
    ecall                   # write to stdout
    li t0, message_end - message
    bne a0, t0, failed

    li a0, SUCCESS_STATUS
    j exit
failed:
    li a0, 1
exit:
    li a7, SYS_EXIT
    ecall
    unimp

    .section .rodata
message:
    .ascii "OK\n"
message_end:
