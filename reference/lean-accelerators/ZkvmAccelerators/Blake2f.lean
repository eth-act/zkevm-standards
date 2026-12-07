import ZkvmAccelerators.Integer

namespace ZkvmAccelerators

private def iv : Array UInt64 := #[
  0x6a09e667f3bcc908, 0xbb67ae8584caa73b, 0x3c6ef372fe94f82b, 0xa54ff53a5f1d36f1,
  0x510e527fade682d1, 0x9b05688c2b3e6c1f, 0x1f83d9abfb41bd6b, 0x5be0cd19137e2179]

private def sigma : Array (Array Nat) := #[
  #[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15],
  #[14, 10, 4, 8, 9, 15, 13, 6, 1, 12, 0, 2, 11, 7, 5, 3],
  #[11, 8, 12, 0, 5, 2, 15, 13, 10, 14, 3, 6, 7, 1, 9, 4],
  #[7, 9, 3, 1, 13, 12, 11, 14, 2, 6, 5, 10, 4, 0, 15, 8],
  #[9, 0, 5, 7, 2, 4, 10, 15, 14, 1, 11, 12, 6, 8, 3, 13],
  #[2, 12, 6, 10, 0, 11, 8, 3, 4, 13, 7, 5, 15, 14, 1, 9],
  #[12, 5, 1, 15, 14, 13, 4, 10, 0, 7, 6, 3, 9, 2, 8, 11],
  #[13, 11, 7, 14, 12, 1, 3, 9, 5, 0, 15, 4, 8, 6, 2, 10],
  #[6, 15, 14, 9, 11, 3, 0, 8, 12, 2, 13, 7, 1, 4, 10, 5],
  #[10, 2, 8, 4, 7, 6, 1, 5, 15, 11, 9, 14, 3, 12, 13, 0]]

private def ror (word count : UInt64) : UInt64 :=
  (word >>> count) ||| (word <<< (64 - count))

private def mix (v : Array UInt64) (a b c d : Nat) (x y : UInt64) : Array UInt64 :=
  let wa := v[a]! + v[b]! + x
  let wd := ror (v[d]! ^^^ wa) 32
  let wc := v[c]! + wd
  let wb := ror (v[b]! ^^^ wc) 24
  let wa := wa + wb + y
  let wd := ror (wd ^^^ wa) 16
  let wc := wc + wd
  let wb := ror (wb ^^^ wc) 63
  (((v.set! a wa).set! b wb).set! c wc).set! d wd

private def words (bytes : ByteArray) : Array UInt64 :=
  (Array.range (bytes.size / 8)).map fun i =>
    (decodeLE (bytes.extract (8 * i) (8 * i + 8))).toUInt64

/-- EIP-152/RFC 7693 compression. Rounds is the numerical C argument.
The state, message, and offsets use little-endian 64-bit words. -/
def blake2f (rounds : UInt32) (state message offsets : ByteArray) (flag : UInt8) :
    Option ByteArray := do
  if state.size != 64 || message.size != 128 || offsets.size != 16 || flag > 1 then
    none
  else
    let h := words state
    let m := words message
    let t := words offsets
    let initial := h ++ iv
    let initial := (initial.set! 12 (initial[12]! ^^^ t[0]!)).set! 13 (initial[13]! ^^^ t[1]!)
    let mut v := if flag == 1 then initial.set! 14 (~~~initial[14]!) else initial
    let columns : Array (Nat × Nat × Nat × Nat) :=
      #[(0,4,8,12), (1,5,9,13), (2,6,10,14), (3,7,11,15),
        (0,5,10,15), (1,6,11,12), (2,7,8,13), (3,4,9,14)]
    for round in [0:rounds.toNat] do
      let s := sigma[round % 10]!
      for i in [0:8] do
        let (a,b,c,d) := columns[i]!
        v := mix v a b c d m[s[2 * i]!]! m[s[2 * i + 1]!]!
    return (Array.range 8).foldl
      (fun bytes i => bytes ++ encodeLE 8 (h[i]! ^^^ v[i]! ^^^ v[i + 8]!).toNat) .empty

end ZkvmAccelerators
