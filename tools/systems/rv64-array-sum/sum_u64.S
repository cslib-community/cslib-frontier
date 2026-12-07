# SPDX-License-Identifier: Apache-2.0

    .option push
    .option norvc
    .option norelax
    .section .text.sum,"ax",@progbits
    .p2align 2
    .globl sum_u64
    .type sum_u64, @function
# uint64_t sum_u64(const uint64_t *words, size_t count)
# a0 holds the array address, a1 the count. Return the sum modulo 2^64 in a0.
sum_u64:
    addi sp, sp, -32
    sd ra, 24(sp)
    sd s0, 16(sp)
    sd s1, 8(sp)
    sd s2, 0(sp)

    mv s0, a0              # next word
    mv s1, a1              # words remaining
    li s2, 0               # running sum
.Lsum_loop:
    beqz s1, .Lsum_done
    ld a1, 0(s0)
    mv a0, s2
    jal ra, add_words
    mv s2, a0
    addi s0, s0, 8
    addi s1, s1, -1
    j .Lsum_loop

.Lsum_done:
    mv a0, s2
    ld s2, 0(sp)
    ld s1, 8(sp)
    ld s0, 16(sp)
    ld ra, 24(sp)
    addi sp, sp, 32
    ret
    .size sum_u64, . - sum_u64

    .type add_words, @function
add_words:
    add a0, a0, a1
    ret
    .size add_words, . - add_words

    .option pop

# The ELF entry is a separate minimal Linux caller, outside the proved image.
    .section .text.entry,"ax",@progbits
    .option push
    .option norvc
    .option norelax
    .globl _start
_start:
    li a0, 0
    li a1, 0
    call sum_u64
    li a7, 93
    ecall
    .option pop
