#include <stddef.h>
#include <stdint.h>

#include "zkvm_io.h"

/* t0 = all ones is negative for BLT/BGE but above zero for BLTU/BGEU.
 * Falling through a taken branch or rounding its target down returns success. */
#define BAD_BRANCH(condition) \
  __asm__ volatile(".balign 4\n li t0, -1\n" condition ", 1f+2\n 1: nop\n nop\n" ::: "t0")

int main(void) {
  const uint8_t *input;
  size_t size;
  read_input(&input, &size);
  switch (size == 0 ? '0' : input[0]) {
  case '0': BAD_BRANCH("beq t0, t0"); break;
  case '1': BAD_BRANCH("bne t0, zero"); break;
  case '2': BAD_BRANCH("blt t0, zero"); break;
  case '3': BAD_BRANCH("bge zero, t0"); break;
  case '4': BAD_BRANCH("bltu zero, t0"); break;
  case '5': BAD_BRANCH("bgeu t0, zero"); break;
  case '6':
    __asm__ volatile(".balign 4\n jal zero, 1f+2\n 1: nop\n nop\n");
    break;
  case '7':
    __asm__ volatile(".balign 4\n lla t0, 1f\n jalr zero, 3(t0)\n 1: nop\n nop\n" ::: "t0");
    break;
  }
  return 0;
}
