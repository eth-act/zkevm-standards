    .section .text,"ax",@progbits
    .globl _start
_start:
#if defined(TRY_WRITE_CODE)
    la t0, _start
    sb zero, 0(t0)
    li a0, 1
    tail __zkvm_ref_exit
#elif defined(TRY_EXEC_DATA)
    la t0, across
    jalr zero, 0(t0)
#else
    la t0, across
    ld t1, 0(t0)
    li t2, 0x8877665544332211
    xor t1, t1, t2
    snez a0, t1
    tail __zkvm_ref_exit
#endif

    .section .seam.left,"a",@progbits
    .globl across
across:
#if defined(TRY_EXEC_DATA)
    li a0, 0
    j __zkvm_ref_exit
#else
    .byte 0x11, 0x22, 0x33, 0x44
#endif

    .section .seam.right,"aw",@progbits
    .byte 0x55, 0x66, 0x77, 0x88
