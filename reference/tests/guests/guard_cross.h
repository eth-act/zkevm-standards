#ifndef GUARD_CROSS_H
#define GUARD_CROSS_H

#include <stdint.h>

/* The reference fixture profiles put the stack guard just above this boundary. */
extern char _heap_end[];

static inline uint64_t guard_ld(uintptr_t addr) {
    uint64_t value;
    __asm__ volatile("ld %0, 0(%1)" : "=r"(value) : "r"(addr) : "memory");
    return value;
}

static inline void guard_sd(uintptr_t addr, uint64_t value) {
    __asm__ volatile("sd %0, 0(%1)" : : "r"(value), "r"(addr) : "memory");
}

#endif
