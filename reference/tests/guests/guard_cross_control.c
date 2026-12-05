#include "guard_cross.h"

int main(void) {
    // Same page offset as the guard-crossing cases, with two adjacent RW pages.
    uintptr_t addr = (uintptr_t)_heap_end - 4097;
    uint64_t value = UINT64_C(0x8123456789abcdef);
    guard_sd(addr, value);
    return guard_ld(addr) != value;
}
