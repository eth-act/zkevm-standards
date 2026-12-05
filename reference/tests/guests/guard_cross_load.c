#include "guard_cross.h"

int main(void) {
    // Start in mapped RAM; the other seven bytes of the doubleword are in the guard.
    uintptr_t addr = (uintptr_t)_heap_end - 1;
    // Initialize the byte below the guard without reading it first.
    __asm__ volatile("sb zero, 0(%0)" : : "r"(addr) : "memory");
    (void)guard_ld(addr);
    return 0;
}
