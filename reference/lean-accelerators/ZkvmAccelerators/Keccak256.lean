import ZkvmAccelerators.Integer

namespace ZkvmAccelerators

private def constants : Array UInt64 := #[
  0x0000000000000001, 0x0000000000008082, 0x800000000000808a, 0x8000000080008000,
  0x000000000000808b, 0x0000000080000001, 0x8000000080008081, 0x8000000000008009,
  0x000000000000008a, 0x0000000000000088, 0x0000000080008009, 0x000000008000000a,
  0x000000008000808b, 0x800000000000008b, 0x8000000000008089, 0x8000000000008003,
  0x8000000000008002, 0x8000000000000080, 0x000000000000800a, 0x800000008000000a,
  0x8000000080008081, 0x8000000000008080, 0x0000000080000001, 0x8000000080008008]

private def rotations : Array UInt64 := #[
  0, 1, 62, 28, 27,
  36, 44, 6, 55, 20,
  3, 10, 43, 25, 39,
  41, 45, 15, 21, 8,
  18, 2, 61, 56, 14]

private def rol (word distance : UInt64) : UInt64 :=
  if distance == 0 then word else (word <<< distance) ||| (word >>> (64 - distance))

private def keccakRound (a : Array UInt64) (constant : UInt64) : Array UInt64 := Id.run do
  let mut columns := #[]
  for x in [0:5] do
    columns := columns.push (a[x]! ^^^ a[x + 5]! ^^^ a[x + 10]! ^^^ a[x + 15]! ^^^ a[x + 20]!)
  let mut b := Array.replicate 25 0
  for y in [0:5] do
    for x in [0:5] do
      let delta := columns[(x + 4) % 5]! ^^^ rol columns[(x + 1) % 5]! 1
      let i := x + 5 * y
      b := b.set! (y + 5 * ((2 * x + 3 * y) % 5)) (rol (a[i]! ^^^ delta) rotations[i]!)
  let mut next := #[]
  for y in [0:5] do
    for x in [0:5] do
      let offset := 5 * y
      next := next.push (b[offset + x]! ^^^
        ((~~~b[offset + (x + 1) % 5]!) &&& b[offset + (x + 2) % 5]!))
  return next.set! 0 (next[0]! ^^^ constant)

/-- Ethereum Keccak-256, using pad10*1 in the 1088-bit rate. -/
def keccak256 (input : ByteArray) : ByteArray := Id.run do
  let rate := 136
  let remaining := rate - input.size % rate
  let padded := if remaining == 1 then input.push 0x81 else
    (input.push 1 ++ ⟨Array.replicate (remaining - 2) 0⟩).push 0x80
  let mut lanes : Array UInt64 := Array.replicate 25 0
  for block in [0:padded.size / rate] do
    for lane in [0:rate / 8] do
      let offset := block * rate + lane * 8
      let word := (decodeLE (padded.extract offset (offset + 8))).toUInt64
      lanes := lanes.set! lane (lanes[lane]! ^^^ word)
    lanes := constants.foldl keccakRound lanes
  return (lanes.extract 0 4).foldl (fun bytes lane => bytes ++ encodeLE 8 lane.toNat) .empty

end ZkvmAccelerators
