# The RV64I conditional selector proved in Cslib.RISCV.RV64I.Select.
    .option norelax
    .text
    .globl select_word
select_word:
    sub t0, zero, a0
    xor t1, a1, a2
    and t1, t1, t0
    xor a0, a2, t1
    ret
