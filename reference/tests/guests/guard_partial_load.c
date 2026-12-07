#include <stdint.h>

int main(void)
{
    uint64_t value;
    uintptr_t start = UINT64_C(0x88000ffc); /* Last four bytes of the stack guard. */
    __asm__ volatile("ld %0, 0(%1)" : "=r"(value) : "r"(start) : "memory");
    return value == 0;
}
