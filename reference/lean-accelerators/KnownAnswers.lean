import ZkvmAccelerators

open ZkvmAccelerators

private def bytes (xs : List UInt8) : ByteArray := ⟨xs.toArray⟩

private def check (name : String) (expected actual : ByteArray) : IO Unit :=
  unless expected.data == actual.data do
    throw <| IO.userError s!"{name}: expected {expected.data}, got {actual.data}"

def main : IO Unit := do
  check "SHA-256 empty"
    (bytes [0xe3,0xb0,0xc4,0x42,0x98,0xfc,0x1c,0x14,0x9a,0xfb,0xf4,0xc8,0x99,0x6f,0xb9,0x24,
            0x27,0xae,0x41,0xe4,0x64,0x9b,0x93,0x4c,0xa4,0x95,0x99,0x1b,0x78,0x52,0xb8,0x55])
    (sha256 ByteArray.empty)
  check "SHA-256 abc"
    (bytes [0xba,0x78,0x16,0xbf,0x8f,0x01,0xcf,0xea,0x41,0x41,0x40,0xde,0x5d,0xae,0x22,0x23,
            0xb0,0x03,0x61,0xa3,0x96,0x17,0x7a,0x9c,0xb4,0x10,0xff,0x61,0xf2,0x00,0x15,0xad])
    (sha256 "abc".toUTF8)
  check "modexp padded result" (bytes [0,8]) (modExp (bytes [2]) (bytes [3]) (bytes [1,1]))
  check "modexp zero modulus" (bytes [0,0]) (modExp (bytes [2]) (bytes [3]) (bytes [0,0]))
  check "modexp empty modulus" ByteArray.empty (modExp (bytes [2]) (bytes [3]) ByteArray.empty)
  check "modexp zero exponent" (bytes [1]) (modExp ByteArray.empty ByteArray.empty (bytes [3]))
  check "Keccak-256 empty"
    (encodeBE 32 0xc5d2460186f7233c927e7db2dcc703c0e500b653ca82273b7bfad8045d85a470)
    (keccak256 ByteArray.empty)
  check "Keccak-256 abc"
    (encodeBE 32 0x4e03657aea45a94fc7d47ba826c8d667c0d1e6e33a64a036ec44f58fa12d6c45)
    (keccak256 "abc".toUTF8)
  check "RIPEMD-160 empty with ABI padding"
    (encodeBE 32 0x9c1185a5c5e9fc54612808977ee8f548b2258d31)
    (ripemd160 ByteArray.empty)
  check "RIPEMD-160 abc with ABI padding"
    (encodeBE 32 0x8eb208f7e05d987a9b044a8e98c6b087f15a0bfc)
    (ripemd160 "abc".toUTF8)
  -- The final abc block in EIP-152 matches the RFC 7693 hash example.
  let h := encodeBE 64 0x48c9bdf267e6096a3ba7ca8485ae67bb2bf894fe72f36e3cf1361d5f3af54fa5d182e6ad7f520e511f6c3e2b8c68059b6bbd41fbabd9831f79217e1319cde05b
  let m := "abc".toUTF8 ++ bytes (List.replicate 125 0)
  let t := encodeLE 16 3
  let some result := blake2f 12 h m t 1 | throw (IO.userError "BLAKE2f rejected the EIP-152 abc vector")
  check "BLAKE2f EIP-152 abc"
    (encodeBE 64 0xba80a53f981c4d0d6a2797b69f12f6e94c212f14685ac4b74b12bb6fdbffa2d17d87c5392aab792dc252d5de4533cc9518d38aa8dbf1925ab92386edd4009923)
    result
  unless (blake2f 12 h m t 2).isNone do
    throw (IO.userError "BLAKE2f accepted an out-of-range final flag")

  let g1 := encodeBE 32 1 ++ encodeBE 32 2
  let zeroBn := encodeBE 64 0
  let doubled := encodeBE 32 0x030644e72e131a029b85045b68181585d97816a916871ca8d3c208c16d87cfd3 ++
    encodeBE 32 0x15ed738c0e0a7c92e7845f96b2ae9c0a68a6a449e3538fc7ff3ebf7a5a18a2c4
  check "BN254 infinity identity" g1 ((bn254G1Add g1 zeroBn).getD .empty)
  check "BN254 generator doubling" doubled ((bn254G1Mul g1 (encodeBE 32 2)).getD .empty)
  unless (bn254G1Add (encodeBE 32 bn254Prime ++ encodeBE 32 2) g1).isNone do
    throw (IO.userError "BN254 accepted a noncanonical field element")
  unless bn254Pairing .empty == some true do
    throw (IO.userError "BN254 rejected the empty pairing product")
  -- go-ethereum bn256Pairing.json at 6fe8b63d41be9218808adb9b25d6b21c55b37b54.
  let jeff1 := encodeBE 64 0x1c76476f4def4bb94541d57ebba1193381ffa7aa76ada664dd31c16024c43f593034dd2920f673e204fee2811c678745fc819b55d3e9d294e45c9b03a76aef41 ++
    encodeBE 64 0x209dd15ebff5d46c4bd888e51a93cf99a7329636c63514396b4a452003a35bf704bf11ca01483bfa8b34b43561848d28905960114c8ac04049af4b6315a41678 ++
    encodeBE 64 0x2bb8324af6cfc93537a2ad1a445cfd0ca2a71acd7ac41fadbf933c2a51be344d120a2a4cf30c1bf9845f20c6fe39e07ea2cce61f0c9bb048165fe5e4de877550 ++
    encodeBE 64 0x111e129f1cf1097710d41c4ac70fcdfa5ba2023c6ff1cbeac322de49d1b6df7c2032c61a830e3c17286de9462bf242fca2883585b93870a73853face6a6bf411 ++
    encodeBE 64 0x198e9393920d483a7260bfb731fb5d25f1aa493335a9e71297e485b7aef312c21800deef121f1e76426a00665e5c4479674322d4f75edadd46debd5cd992f6ed ++
    encodeBE 64 0x090689d0585ff075ec9e99ad690c3395bc4b313370b38ef355acdadcd122975b12c85ea5db8c6deb4aab71808dcb408fe3d1e7690c43d37b4ce6cc0166fa7daa
  unless bn254Pairing jeff1 == some true do
    throw (IO.userError "BN254 published jeff1 pairing result disagreed")
  let one_point := encodeBE 64 0x00000000000000000000000000000000000000000000000000000000000000010000000000000000000000000000000000000000000000000000000000000002 ++
    encodeBE 64 0x198e9393920d483a7260bfb731fb5d25f1aa493335a9e71297e485b7aef312c21800deef121f1e76426a00665e5c4479674322d4f75edadd46debd5cd992f6ed ++
    encodeBE 64 0x090689d0585ff075ec9e99ad690c3395bc4b313370b38ef355acdadcd122975b12c85ea5db8c6deb4aab71808dcb408fe3d1e7690c43d37b4ce6cc0166fa7daa
  unless bn254Pairing one_point == some false do
    throw (IO.userError "BN254 published one_point pairing result disagreed")
  let gx := 0x79be667ef9dcbbac55a06295ce870b07029bfcdb2dce28d959f2815b16f81798
  let key := encodeBE 32 gx ++ encodeBE 32 0x483ada7726a3c4655da4fbfc0e1108a8fd17b448a68554199c47d08ffb10d4b8
  -- ECDSA with private key 1, nonce 1, and digest 1.
  let signature := encodeBE 32 gx ++ encodeBE 32 (gx + 1)
  unless secp256k1Verify (encodeBE 32 1) signature key == some true &&
      secp256k1Verify (encodeBE 32 2) signature key == some false &&
      (secp256k1Verify (encodeBE 32 1) (encodeBE 64 0) key).isNone do
    throw (IO.userError "secp256k1 valid, false, or invalid result disagreed")
  check "secp256k1 recovery" key ((secp256k1Recover (encodeBE 32 1) signature 0).getD .empty)
  let x := 0x6b17d1f2e12c4247f8bce6e563a440f277037d812deb33a0f4a13945d898c296
  let key := encodeBE 32 x ++ encodeBE 32 0x4fe342e2fe1a7f9b8ee7eb4a7c0f9e162bce33576b315ececbb6406837bf51f5
  unless secp256r1Verify (encodeBE 32 1) (encodeBE 32 x ++ encodeBE 32 (x + 1)) key == some true do
    throw (IO.userError "P-256 valid signature rejected")
  let blsGenerator := encodeBE 48 0x17f1d3a73197d7942695638c4fa9ac0fc3688c4f9774b905a14e3a3f171bac586c55e83ff97a1aeffb3af00adb22c6bb ++
    encodeBE 48 0x08b3f481e3aaa0f1a09e30ed741d8ae4fcf5e095d5d00af600db18cb2c04b3edd03cc744a2888ae40caa232946c5e7e1
  check "BLS G1 addition identity" blsGenerator ((blsG1Add blsGenerator (encodeBE 96 0)).getD .empty)
  check "BLS G1 MSM order residue" blsGenerator
    ((blsG1Msm (blsGenerator ++ encodeBE 32 (blsOrder + 1))).getD .empty)
  let blsGenerator2 := encodeBE 48 0x024aa2b2f08f0a91260805272dc51051c6e47ad4fa403b02b4510b647ae3d1770bac0326a805bbefd48056c8c121bdb8 ++
    encodeBE 48 0x13e02b6052719f607dacd3a088274f65596bd0d09920b61ab5da61bbdc7f5049334cf11213945d57e5ac7d055d042b7e ++
    encodeBE 48 0x0ce5d527727d6e118cc9cdc6da2e351aadfd9baa8cbdd3a76d429a695160d12c923ac9cc3baca289e193548608b82801 ++
    encodeBE 48 0x0606c4a02ea734cc32acd2b02bc28b99cb3e287e85a763af267492ab572e99ab3f370d275cec1da1aaa9075ff05f79be
  check "BLS G2 addition identity" blsGenerator2 ((blsG2Add blsGenerator2 (encodeBE 192 0)).getD .empty)
  check "BLS G2 MSM order residue" blsGenerator2
    ((blsG2Msm (blsGenerator2 ++ encodeBE 32 (blsOrder + 1))).getD .empty)
  unless blsPairing (blsGenerator ++ blsGenerator2) == some false do
    throw (IO.userError "BLS generator pair must not equal one")
  unless blsPairing (encodeBE 96 0 ++ blsGenerator2) == some true do
    throw (IO.userError "BLS infinity pair must equal one")

  -- Published c-kzg-4844 mainnet correct_proof_2_1 and incorrect_proof_2_1.
  let commitment := encodeBE 48 0xa421e229565952cfff4ef3517100a97da1d4fe57956fa50a442f92af03b1bf37adacc8ad4ed209b31287ea5bb94d9d06
  let z := encodeBE 32 0x0000000000000000000000000000000000000000000000000000000000000001
  let y := encodeBE 32 0x1824b159acc5056f998c4fefecbc4ff55884b7fa0003480200000001fffffffe
  let proof := encodeBE 48 0xb0c829a8d2d3405304fecbea193e6c67f7c3912a6adc7c3737ad3f8a3b750425c1531a7426f03033a3994bc82a10609f
  let incorrect := encodeBE 48 0x8e3069b19e6e71aed9b7dc8fbba13e4217d91cfc59be47cfaa7d09ef626242517541992c0f76091ddabf271682cc7c2c
  unless kzgPointEval commitment z y proof == some true do
    throw (IO.userError "KZG rejected the published correct proof")
  unless kzgPointEval commitment z y incorrect == some false do
    throw (IO.userError "KZG failed to classify the published incorrect proof")
  unless (kzgPointEval (encodeBE 48 0) z y proof).isNone do
    throw (IO.userError "KZG accepted malformed compression flags")
  -- EIP-2537 map_fp_to_G1_bls.json, first published case.
  check "BLS fp_to_G1 published vector" (encodeBE 48 0x184bb665c37ff561a89ec2122dd343f20e0f4cbcaec84e3c3052ea81d1834e192c426074b02ed3dca4e7676ce4ce48ba ++ encodeBE 48 0x04407b8d35af4dacc809927071fc0405218f1401a6d15af775810e4e460064bcc9468beeba82fdc751be70476c888bf3)
    ((blsMapFpToG1 (encodeBE 48 0x156c8a6a2c184569d69a76be144b5cdc5141d2d2ca4fe341f011e25e3969c55ad9e9b9ce2eb833c81a908e5fa4ac5f03)).getD .empty)
  -- EIP-2537 map_fp2_to_G2_bls.json, first published case.
  check "BLS fp2_to_G2 published vector" (encodeBE 48 0x00e7f4568a82b4b7dc1f14c6aaa055edf51502319c723c4dc2688c7fe5944c213f510328082396515734b6612c4e7bb7 ++ encodeBE 48 0x126b855e9e69b1f691f816e48ac6977664d24d99f8724868a184186469ddfd4617367e94527d4b74fc86413483afb35b ++ encodeBE 48 0x0caead0fd7b6176c01436833c79d305c78be307da5f6af6c133c47311def6ff1e0babf57a0fb5539fce7ee12407b0a42 ++ encodeBE 48 0x1498aadcf7ae2b345243e281ae076df6de84455d766ab6fcdaad71fab60abb2e8b980a440043cd305db09d283c895e3d)
    ((blsMapFp2ToG2 (encodeBE 48 0x07355d25caf6e7f2f0cb2812ca0e513bd026ed09dda65b177500fa31714e09ea0ded3a078b526bed3307f804d4b93b04 ++ encodeBE 48 0x02829ce3c021339ccb5caf3e187f6370e1e2a311dec9b75363117063ab2015603ff52c3d3b98f19c2f65575e99e8b78c)).getD .empty)
  IO.println "Hash, modular exponentiation, group, ECDSA, pairing, KZG and BLS mapping known answers passed"
