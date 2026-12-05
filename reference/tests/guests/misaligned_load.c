#include <stddef.h>
#include <stdint.h>

#include "zkvm_io.h"

_Alignas(8) static uint8_t buf[32] = {1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16};

int main(void) {
  /* Actual scalar instructions, not misaligned C lvalues (undefined behavior). */
  uint64_t aligned, unaligned;
  __asm__ volatile("ld %0, 0(%2)\n"
                   "ld %1, 3(%2)\n"
                   "sd %0, 24(%2)\n"
                   "sd %1, 17(%2)\n"
                   : "=&r"(aligned), "=&r"(unaligned) : "r"(buf) : "memory");
  if (aligned != 0x0807060504030201ULL || unaligned != 0x0b0a090807060504ULL)
    return 1;
  /* The two destination spans overlap at byte 24. The unaligned store runs last. */
  if (buf[16] != 0 || buf[24] != 11 || buf[25] != 2 || buf[31] != 8)
    return 2;
  write_output(buf + 17, 8);
  return 0;
}
