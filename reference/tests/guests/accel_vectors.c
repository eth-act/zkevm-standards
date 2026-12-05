#include <stdint.h>
#include <stddef.h>

#include "zkvm_accelerators.h"
#include "accel_vectors.h"

int memcmp(const void *, const void *, size_t);
#define CHECK(condition) do { if (!(condition)) return __LINE__; } while (0)

static const uint8_t abc[] = {0x61, 0x62, 0x63};

int main(void)
{
    struct {
        volatile uint64_t before;
        zkvm_blake2f_state state;
        volatile uint64_t after;
    } blake = { .before = 0x23, .state = blake_initial, .after = 0x45 };
    struct {
        volatile uint8_t before;
        bool value;
        volatile uint8_t after;
    } check = { .before = 0xa5, .value = false, .after = 0x5a };
    zkvm_sha256_hash sha;
    zkvm_ripemd160_hash ripemd;
    CHECK(zkvm_sha256(abc, sizeof abc, &sha) == ZKVM_EOK);
    CHECK(memcmp(&sha, &sha256_abc, sizeof sha) == 0);
    CHECK(zkvm_ripemd160(abc, sizeof abc, &ripemd) == ZKVM_EOK);
    CHECK(memcmp(&ripemd, &ripemd160_abc, sizeof ripemd) == 0);

    zkvm_secp256k1_hash hash = {{[31] = 1}};
    zkvm_secp256k1_pubkey recovered;
    CHECK(zkvm_secp256k1_verify(&hash, &secp256k1_sig, &secp256k1_key, &check.value) == ZKVM_EOK);
    CHECK(check.value);
    CHECK(zkvm_secp256k1_ecrecover(&hash, &secp256k1_sig, 0, &recovered) == ZKVM_EOK);
    CHECK(memcmp(&recovered, &secp256k1_key, sizeof recovered) == 0);
    CHECK(zkvm_secp256r1_verify(&hash, &secp256r1_sig, &secp256r1_key, &check.value) == ZKVM_EOK);
    CHECK(check.value);
    hash.data[31] = 2;
    CHECK(zkvm_secp256k1_verify(&hash, &secp256k1_sig, &secp256k1_key, &check.value) == ZKVM_EOK);
    CHECK(!check.value);

    zkvm_bn254_g1_point bn_out, bn_infinity = {{0}};
    zkvm_bn254_scalar two = {{[31] = 2}};
    CHECK(zkvm_bn254_g1_add(&bn_generator, &bn_infinity, &bn_out) == ZKVM_EOK);
    CHECK(memcmp(&bn_out, &bn_generator, sizeof bn_out) == 0);
    CHECK(zkvm_bn254_g1_mul(&bn_generator, &two, &bn_out) == ZKVM_EOK);
    CHECK(memcmp(&bn_out, &bn_doubled, sizeof bn_out) == 0);

    zkvm_blake2f_message message = {{0x61, 0x62, 0x63}};
    zkvm_blake2f_offset offset = {{3}};
    CHECK(zkvm_blake2f(12, &blake.state, &message, &offset, 1) == ZKVM_EOK);
    CHECK(memcmp(&blake.state, &blake_expected, sizeof blake.state) == 0);
    CHECK(blake.before == 0x23 && blake.after == 0x45);

    zkvm_bls12_381_g1_point bls_out, g1_infinity = {{0}};
    zkvm_bls12_381_g2_point bls_out2, g2_infinity = {{0}};
    zkvm_bls12_381_g1_msm_pair g1 = {.point = bls_generator, .scalar = {{[31] = 1}}};
    zkvm_bls12_381_g2_msm_pair g2 = {.point = bls_generator2, .scalar = {{[31] = 1}}};
    zkvm_bls12_381_pairing_pair pair = {.g1 = bls_generator, .g2 = g2_infinity};
    CHECK(zkvm_bls12_g1_add(&bls_generator, &g1_infinity, &bls_out) == ZKVM_EOK);
    CHECK(memcmp(&bls_out, &bls_generator, sizeof bls_out) == 0);
    CHECK(zkvm_bls12_g1_msm(&g1, 1, &bls_out) == ZKVM_EOK);
    CHECK(memcmp(&bls_out, &bls_generator, sizeof bls_out) == 0);
    CHECK(zkvm_bls12_g2_add(&bls_generator2, &g2_infinity, &bls_out2) == ZKVM_EOK);
    CHECK(memcmp(&bls_out2, &bls_generator2, sizeof bls_out2) == 0);
    CHECK(zkvm_bls12_g2_msm(&g2, 1, &bls_out2) == ZKVM_EOK);
    CHECK(memcmp(&bls_out2, &bls_generator2, sizeof bls_out2) == 0);
    CHECK(zkvm_bls12_pairing(&pair, 1, &check.value) == ZKVM_EOK);
    CHECK(check.value);
    CHECK(zkvm_bls12_map_fp_to_g1(&fp_to_G1_input, &bls_out) == ZKVM_EOK);
    CHECK(memcmp(&bls_out, &fp_to_G1_answer, sizeof bls_out) == 0);
    CHECK(zkvm_bls12_map_fp2_to_g2(&fp2_to_G2_input, &bls_out2) == ZKVM_EOK);
    CHECK(memcmp(&bls_out2, &fp2_to_G2_answer, sizeof bls_out2) == 0);

    CHECK(zkvm_kzg_point_eval(&kzg_commitment, &kzg_z, &kzg_y, &kzg_proof, &check.value) == ZKVM_EOK);
    CHECK(check.value);
    CHECK(zkvm_kzg_point_eval(&kzg_commitment, &kzg_z, &kzg_y, &kzg_incorrect_proof, &check.value) == ZKVM_EOK);
    CHECK(!check.value);
    CHECK(check.before == 0xa5 && check.after == 0x5a);
    return 0;
}
