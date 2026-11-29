    .section .text.start,"ax",@progbits
    .balign 4
    .globl _start
    .type _start,@function
_start:
    .option push
    .option norelax
    la sp, _stack_top
    la gp, __global_pointer$
    .option pop
    tail __zkvm_ref_start
    .size _start, .-_start
