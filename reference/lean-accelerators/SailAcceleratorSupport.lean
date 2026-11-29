import ZkvmAccelerators

/-- Adapt Sail bytes to the independent executable kernel and back. -/
def zkvmAccelKernel (slot : BitVec 8) (input : List (BitVec 8)) : List (BitVec 8) :=
  let bytes := input.foldl (fun acc byte => acc.push (UInt8.ofNat byte.toNat)) ByteArray.empty
  let result := ZkvmAccelerators.applySlot (UInt8.ofNat slot.toNat) bytes
  result.data.toList.map (fun byte => BitVec.ofNat 8 byte.toNat)
