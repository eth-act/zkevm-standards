# Proposed fidelity clarifications

These clauses are proposed for review. Existing requirement IDs and coverage
labels retain their current meanings until the amendments and evidence are
reviewed. The examples give expected results under the proposed wording.

| Issue and scope | Proposed wording | Acceptance examples |
| --- | --- | --- |
| [#54](https://github.com/eth-act/zkevm-standards/issues/54), ELF10 and library exports | Section headers and symbols must have no effect on validation, loaded memory, byte permissions, or execution of the same program. Validate library export and entry-symbol requirements against the unstripped build artifacts. The executable requires no external symbol map. | Run an ELF before and after stripping section headers and symbols, and with altered section metadata. Require identical acceptance and observations. Check a missing archive export independently. |
| [#55](https://github.com/eth-act/zkevm-standards/issues/55), ELF15/ELF17/ELF23 | Each loadable segment has its own byte interval and permissions. Sharing a page is allowed when the intervals do not overlap. | Place text and data in one page. Both load. A text write and a data fetch fail. A byte overlap rejects the ELF. |
| [#56](https://github.com/eth-act/zkevm-standards/issues/56), ELF14 | On RV64IM, executable segment starts and the entry point must be 4-byte aligned. Non-executable segment starts have no additional ISA alignment requirement. ELF structural constraints still apply. | Load valid unaligned data. Reject an unaligned executable start and an unaligned entry independently. |
| [#57](https://github.com/eth-act/zkevm-standards/issues/57), termination and I/O | Successful runs must agree on public output. Failed runs may retain diagnostics or partial output for debugging. The portable failure verdict checks the outcome and applicable error code. A verification API must check any output explicitly bound by its statement as well as any required failure code. | Two failed executions with the same relevant code and different diagnostic output match. A success output mismatch or wrong authenticated code fails. |
| [#53](https://github.com/eth-act/zkevm-standards/issues/53), [#63](https://github.com/eth-act/zkevm-standards/issues/63), guest state | A guest must use only the input bytes within the supplied length and must not depend on uninitialized memory or registers. The platform has no portable obligation to return zeros or fault for unspecified reads. The executable reference may report an unspecified read as a separate diagnostic. | A bounded sample run may detect a read after the last input byte. Model error, fuel exhaustion, and guest fault have distinct outcomes. |
| [#58](https://github.com/eth-act/zkevm-standards/issues/58), MEM3–8 | Require canonical C behavior on defined operands. The sign of the signed C return of `memcmp` follows the first differing unsigned byte. `memmove` produces the same destination as copying a snapshot of the source. Overlap is outside the `memcpy` contract. Defined calls with length zero access no bytes. | Compare `0x80` against `0x7f`, copy overlapping ranges in each direction using `memmove`, and verify zero-length calls leave memory untouched. |
| [#51](https://github.com/eth-act/zkevm-standards/issues/51), LAY3 | A platform that advertises a supported libc and toolchain configuration identifies it and provides its required symbols without guest linker-script patches. Standard heap bounds apply independently. | Link against an advertised configuration and inspect its symbols. Where a platform advertises none, the libc check is inapplicable and the heap checks still run. |
| [#59](https://github.com/eth-act/zkevm-standards/issues/59), LIB11/LIB16 | ELF BSS must be zero at entry to `_start`. At entry to `main` its contents include any writes performed by conforming startup code and constructors. | Observe a zero global before initialization and its constructor-written value in `main`. Observe finalizer execution after a nonzero `main` return. |
| [#46](https://github.com/eth-act/zkevm-standards/pull/46), TER13 | Exercise abnormal termination through the declared runtime configuration. Treat a mandatory `abort` export as a separate proposal. | Build C assertions with `NDEBUG` unset and Rust with `panic=abort`. Each runtime exposes a success control and an observed failure. A freestanding control covers its declared freestanding runtime. |

## Accelerator encodings and validity

The following C ABI conventions are proposed under [#61](https://github.com/eth-act/zkevm-standards/issues/61).
The [C header](../../standards/c-interface-accelerators/zkvm_accelerators.h)
defines object sizes and function parameters. LP64 lengths and counts are
numerical `size_t` values. A zero-length input requires no byte access. The
existing recommendation to panic on NULL remains a SHOULD. Validate lengths
and count products before accessing guest memory. Invalid encoded operands
give status failure and leave output unchanged. For verification functions a
well-formed input whose equation is false gives status success and a false
boolean, represented by one byte. The same convention distinguishes malformed
operands from a valid negative pairing or KZG check.

| C export | Proposed input and output convention |
| --- | --- |
| `zkvm_keccak256` | Hash exactly the supplied bytes, including the empty byte string, using Keccak-256's original domain suffix. Output 32 digest bytes. [Keccak specifications](https://keccak.team/keccak_specs_summary.html) |
| `zkvm_sha256` | Hash exactly the supplied bytes, including empty input. Output the 32 SHA-256 digest bytes in the specified order. [FIPS 180-4](https://csrc.nist.gov/pubs/fips/180-4/upd1/final) |
| `zkvm_ripemd160` | Hash exactly the supplied bytes, including empty input. Put 12 zero bytes before the 20 digest bytes. [RIPEMD-160 authors' specification](https://homes.esat.kuleuven.be/~bosselae/ripemd160.html) |
| `zkvm_secp256k1_verify` | Interpret the hash, signature `r || s`, and affine public key `x || y` as 32-byte big-endian components. Require `1 ≤ r,s < n` and a finite valid public key. Use the ECDSA equation without an additional low-s policy. [SEC 1](https://www.secg.org/sec1-v2.pdf), [SEC 2](https://www.secg.org/sec2-v2.pdf) |
| `zkvm_secp256k1_ecrecover` | Use the same hash and signature encoding and range checks. Propose recovery IDs 0 and 1 for Ethereum's parity choice with `x=r`. Output the finite affine key as `x || y`. Reject an unsupported recovery ID or failure to recover a key. Keep IDs 2 and 3 provisional because the C header does not specify whether to include the general SEC 1 candidates with `x=r+n`. [SEC 1](https://www.secg.org/sec1-v2.pdf) |
| `zkvm_modexp` | Decode each operand as unsigned big-endian, with an empty operand denoting zero. Output exactly `mod_len` bytes, big-endian and left-padded. A zero modulus yields that many zero bytes. An empty modulus yields zero output bytes. [EIP-198](https://eips.ethereum.org/EIPS/eip-198) |
| `zkvm_bn254_g1_add` | Encode each point as `x || y`, two canonical 32-byte big-endian field elements. All zero denotes infinity. Require on-curve finite points and encode the result in the same form. [EIP-196](https://eips.ethereum.org/EIPS/eip-196) |
| `zkvm_bn254_g1_mul` | Use the same G1 encoding and a 32-byte unsigned big-endian scalar, including zero and scalars at least the subgroup order. [EIP-196](https://eips.ethereum.org/EIPS/eip-196) |
| `zkvm_bn254_pairing` | Take `num_pairs` 192-byte objects with G1 then G2. In G2, encode x then y, each with the imaginary component before the real component. Require canonical coefficients, on-curve finite points and G2 subgroup membership. All-zero point coordinates encode infinity. The empty product verifies true. [EIP-197](https://eips.ethereum.org/EIPS/eip-197) |
| `zkvm_blake2f` | Take `rounds` as a numerical `uint32_t`, including zero. Decode the EIP's big-endian round count only when translating from its wire format. Decode state, message, and counter words as little-endian. Accept flag 0 or 1, and update exactly the 64-byte state in place. [EIP-152](https://eips.ethereum.org/EIPS/eip-152) |
| `zkvm_kzg_point_eval` | Take canonical compressed 48-byte G1 commitment and proof encodings, with the Ethereum identity encoding allowed by its validation rule, plus two canonical 32-byte big-endian scalar-field elements `z` and `y`. Check the point-evaluation predicate using the Ethereum trusted setup. This API receives four cryptographic inputs and returns a boolean. [EIP-4844](https://eips.ethereum.org/EIPS/eip-4844) |
| `zkvm_bls12_g1_add` | Use the compact BLS encoding below. Require on-curve finite points, with no additional subgroup check for addition. |
| `zkvm_bls12_g1_msm` | Use a nonempty list of 128-byte G1 point and scalar pairs. Require subgroup membership. Each unsigned big-endian 32-byte scalar may reach or exceed the group order. |
| `zkvm_bls12_g2_add` | Use the compact BLS encoding below. Require on-curve finite points, with no additional subgroup check for addition. |
| `zkvm_bls12_g2_msm` | Use a nonempty list of 224-byte G2 point and scalar pairs. Require subgroup membership. Each unsigned big-endian 32-byte scalar may reach or exceed the group order. |
| `zkvm_bls12_pairing` | Use a nonempty list of 288-byte G1 and G2 pairs. Require both subgroups. Return whether the product of pairings is one. |
| `zkvm_bls12_map_fp_to_g1` | Map a canonical 48-byte base-field value using the EIP mapping and output the compact G1 encoding. |
| `zkvm_bls12_map_fp2_to_g2` | Map a canonical 96-byte extension-field value using the EIP mapping and output the compact G2 encoding. |
| `zkvm_secp256r1_verify` | Interpret the hash, `r || s`, and finite affine public key `x || y` as 32-byte big-endian components. Require valid scalar ranges and an on-curve key. Return the P-256 ECDSA verification result. [RIP-7212](https://github.com/ethereum/RIPs/blob/master/RIPS/rip-7212.md) |

The compact BLS encoding uses an unsigned, canonical, 48-byte big-endian
integer for each base-field coefficient. Encode Fp2 as `c0 || c1` for
`c0 + c1*u`, and points as `x || y`. The all-zero coordinates encode
infinity in either group. The equations, mapping and subgroup rules come
from EIP-2537. Its wire encoding pads each base-field coefficient to 64
bytes, while the C structs have room for only 48. Test the bridge with published
positive and malformed vectors, including swapped Fp2 coefficients and
noncanonical elements. [EIP-2537](https://eips.ethereum.org/EIPS/eip-2537)

Add positive and negative vectors with guard bytes around outputs. For
example, `2^3 mod 257` produces `00 08` in a two-byte buffer, a malformed
ECDSA public key gives status failure, and a well-formed nonmatching
signature gives status success with false. Include the identity encoding
and zero scalar for the point operations and flag `2` for BLAKE2f.
