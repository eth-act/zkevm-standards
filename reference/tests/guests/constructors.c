#include <stdint.h>
#include "zkvm_io.h"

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

static void (*const before_init)(void)
    __attribute__((used, section(".preinit_array"))) = preinit;

__attribute__((constructor(110))) static void first(void)
{
    stored = 7;
    emit('A');
}

__attribute__((constructor(210))) static void second(void)
{
    stored += 11;
    emit('B');
}

__attribute__((destructor(110))) static void dispose_first(void)
{
    emit('a');
}

__attribute__((destructor(210))) static void dispose_second(void)
{
    emit('b');
}

int main(void)
{
    if (stored != 18)
        return 1;
    emit('M');
    return 37;
}
