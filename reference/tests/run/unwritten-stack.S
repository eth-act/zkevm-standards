    .text
    .balign 4
    .globl main
    .type main, @function
main:
    # Native _start sets sp to the stack top without initializing the stack.
    ld a0, -8(sp)
    ret
    .size main, .-main
