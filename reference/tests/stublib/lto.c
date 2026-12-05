#include <stddef.h>
#include <stdint.h>

void *decoy_memcpy(void *dest, const void *src, size_t count)
{
    (void)src;
    (void)count;
    return dest;
}

void *memcpy(void *dest, const void *src, size_t count) __attribute__((weak, alias("decoy_memcpy")));

static const uint8_t source[] = {0x91, 0xe2};
static uint8_t destination[sizeof source];
static volatile size_t size = sizeof source;

int main(void)
{
    register uint8_t *dest __asm__("a0") = destination;
    register const uint8_t *src __asm__("a1") = source;
    register size_t count __asm__("a2") = size;
    /* Preserve a dynamic call across LTO and keep the final symbol auditable. */
    __asm__ volatile("call memcpy" : "+r"(dest), "+r"(src), "+r"(count) :
                     : "ra", "t0", "t1", "t2", "t3", "t4", "t5", "t6",
                       "a3", "a4", "a5", "a6", "a7", "memory");
    return dest != destination || destination[0] != 0x91 || destination[1] != 0xe2;
}
