int main(void) {
  int result;
  __asm__ volatile(".balign 4\n"
                   "li t0, -1\n"
                   "beq t0, zero, .+6\n nop\n"
                   "bne t0, t0, .+6\n nop\n"
                   "blt zero, t0, .+6\n nop\n"
                   "bge t0, zero, .+6\n nop\n"
                   "bltu t0, zero, .+6\n nop\n"
                   "bgeu zero, t0, .+6\n nop\n"
                   "lla t0, 2f\n"
                   "lla t1, 1f\n"
                   "jalr t2, 1(t0)\n"
                   "1: li %0, 1\n j 3f\n"
                   "2: bne t2, t1, 1b\n"
                   "li %0, 0\n"
                   "3:"
                   : "=r"(result) :: "t0", "t1", "t2");
  return result;
}
