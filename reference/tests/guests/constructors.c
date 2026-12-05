#include <stdint.h>
#include "zkvm_io.h"

extern int __cxa_atexit(void (*call)(void *), void *arg, void *dso);

static volatile unsigned stored;

static void emit(uint8_t value)
{
    write_output(&value, 1);
}

static void preinit(void)
{
    if (stored == 0)
        emit('P');
}

/* Preserve the output witnesses for the priority arrays, but make 'b' and 'a'
 * depend on exactly one reverse-order pass through the registered destructors. */
static void registered_first(void *arg)
{
    stored = stored == 29 && arg == (void *)&stored ? 41 : 0;
}

static void registered_second(void *arg)
{
    stored = stored == 18 && arg == 0 ? 29 : 0;
}

static void (*const before_init)(void)
    __attribute__((used, section(".preinit_array"))) = preinit;

__attribute__((constructor(110))) static void first(void)
{
    stored = 7;
    emit('A');
    if (__cxa_atexit(registered_first, (void *)&stored, 0) != 0)
        stored = 0;
}

__attribute__((constructor(210))) static void second(void)
{
    stored += 11;
    emit('B');
    if (__cxa_atexit(registered_second, 0, 0) != 0)
        stored = 0;
}

__attribute__((destructor(110))) static void dispose_first(void)
{
    if (stored == 52)
        emit('a');
    /* A void callback may overwrite caller-saved a0. The private exit must
     * still receive main's saved C int, not this value. */
    __asm__ volatile ("li a0, 99" ::: "a0");
}

__attribute__((destructor(210))) static void dispose_second(void)
{
    if (stored == 41) {
        stored = 52;
        emit('b');
    }
}

int main(void)
{
    if (stored != 18)
        return 1;
    emit('M');
    return 37;
}
