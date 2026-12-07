/* Test the reference's host _start at the machine boundary, before any compiler
 * prologue, and return a deliberately noncanonical a0 to test low-32-bit exit. */
__asm__(
    ".pushsection .text\n"
    ".balign 4\n"
    ".globl main\n"
    ".type main, @function\n"
    ".option push\n"
    ".option norelax\n"
    "main:\n"
    "  lla t0, _stack_top\n"
    "  bne sp, t0, 1f\n"
    "  lla t0, __global_pointer$\n"
    "  bne gp, t0, 1f\n"
    "  lla t0, _start\n"
    "  bne ra, t0, 1f\n"
    "  li a0, 0x5a5a5a5a00000025\n"
    "  ret\n"
    "1:\n"
    "  li a0, 99\n"
    "  ret\n"
    ".size main, . - main\n"
    ".option pop\n"
    ".popsection\n");
