#include <stdint.h>

#include "zkvm_accelerators.h"

static const uint8_t abc[] = {0x61, 0x62, 0x63};
static const uint8_t keccak_abc[32] = {
    0x4e, 0x03, 0x65, 0x7a, 0xea, 0x45, 0xa9, 0x4f, 0xc7, 0xd4, 0x7b, 0xa8,
    0x26, 0xc8, 0xd6, 0x67, 0xc0, 0xd1, 0xe6, 0xe3, 0x3a, 0x64, 0xa0, 0x36,
    0xec, 0x44, 0xf5, 0x8f, 0xa1, 0x2d, 0x6c, 0x45,
};

int main(void)
{
    struct { volatile uint64_t before; zkvm_keccak256_hash hash; volatile uint64_t after; } result = {
        .before = 0x1122334455667788, .after = 0x8877665544332211,
    };
    if (zkvm_keccak256(abc, sizeof abc, &result.hash) != ZKVM_EOK)
        return 1;
    for (unsigned i = 0; i < sizeof keccak_abc; ++i)
        if (result.hash.data[i] != keccak_abc[i])
            return 2;
    if (result.before != 0x1122334455667788 || result.after != 0x8877665544332211)
        return 3;

    uint8_t base = 2, exponent = 3, modulus[] = {1, 1};
    uint8_t output[] = {0x2a, 0x7f, 0x7f, 0x2b};
    if (zkvm_modexp(&base, 1, &exponent, 1, modulus, 2, output + 1) != ZKVM_EOK)
        return 4;
    if (output[0] != 0x2a || output[1] != 0 || output[2] != 8 || output[3] != 0x2b)
        return 5;
    if (zkvm_modexp(&base, 0, &exponent, 0, modulus, 0, output + 1) != ZKVM_EOK)
        return 6;
    if (output[1] != 0 || output[2] != 8)
        return 7;

    zkvm_blake2f_state state = {{0}};
    zkvm_blake2f_message message = {{0}};
    zkvm_blake2f_offset offset = {{0}};
    state.data[0] = 0xaa;
    if (zkvm_blake2f(1, &state, &message, &offset, 2) != ZKVM_EFAIL || state.data[0] != 0xaa)
        return 8;
    for (unsigned i = 1; i < sizeof state.data; ++i)
        if (state.data[i] != 0)
            return 9;

    zkvm_bn254_pairing_pair pair = {0};
    bool verified = false;
    if (zkvm_bn254_pairing(&pair, 0, &verified) != ZKVM_EOK || !verified)
        return 10;
    return 0;
}
