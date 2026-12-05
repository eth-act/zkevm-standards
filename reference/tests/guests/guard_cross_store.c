#include "guard_cross.h"

int main(void) {
    // Start in mapped RAM; the other seven bytes of the doubleword are in the guard.
    uintptr_t addr = (uintptr_t)_heap_end - 1;
    guard_sd(addr, UINT64_C(0x8123456789abcdef));
    return 0;
}
