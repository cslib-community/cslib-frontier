/* Copyright (c) 2026 Karn Seth. All rights reserved.
 * Released under Apache 2.0 license as described in the file LICENSE.
 * Authors: Karn Seth
 */
.text
.globl cslib_canary_add_u64
.type cslib_canary_add_u64, @function
cslib_canary_add_u64:
    movq %rdi, %rax
    addq %rsi, %rax
    ret
.size cslib_canary_add_u64, .-cslib_canary_add_u64
.section .note.GNU-stack,"",@progbits
