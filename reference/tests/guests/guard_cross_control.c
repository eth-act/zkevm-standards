#include "guard_cross.h"

int main(void) {
    // Same page offset as the guard-crossing cases, with two adjacent RW pages.
    uintptr_t addr = (uintptr_t)_heap_end - 4097;
    volatile uint8_t *bytes = (volatile uint8_t *)addr;
    const uint64_t stored = UINT64_C(0x8123456789abcdef);
    const uint64_t loaded = UINT64_C(0xff00f00f1f3f7f80);
    bytes[-1] = 0xc3;
    bytes[8] = 0x5a;
    guard_sd(addr, stored);
    for (unsigned i = 0; i < 8; ++i) {
        if (bytes[i] != (uint8_t)(stored >> (8 * i)))
            return 1;
        bytes[i] = (uint8_t)(loaded >> (8 * i));
    }
    if (guard_ld(addr) != loaded)
        return 2;
    return bytes[-1] != 0xc3 || bytes[8] != 0x5a;
}
