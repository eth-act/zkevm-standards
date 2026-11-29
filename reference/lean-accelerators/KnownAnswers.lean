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
  IO.println "Hash and modular exponentiation known answers passed"
