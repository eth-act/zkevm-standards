/* The aligned target contains a valid return instruction, but it is data. */
__asm__(".pushsection .data\n"
        ".balign 4\n"
        "target_data_ret: .4byte 0x00008067\n"
        ".popsection\n");

int main(void) {
  __asm__ volatile("lla t0, target_data_ret\n li a0, 0\n jalr zero, 0(t0)\n" ::: "t0", "a0");
  return 0;
}
