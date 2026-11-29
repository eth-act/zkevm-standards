import ZkvmRef.Loader

open LeanRV64DExecutable.Functions

namespace ZkvmRef

def AddressEnd (region : zkvm_range) : Int :=
  (region.base.toNat : Int) + (region.size.toNat : Int)

def InAddressSpace (region space : zkvm_range) : Prop :=
  region.size = 0 ∨ space.base.toNat ≤ region.base.toNat ∧ AddressEnd region ≤ AddressEnd space

def RangeHasByte (region : zkvm_range) (addr : Int) : Prop :=
  (region.base.toNat : Int) ≤ addr ∧ addr < AddressEnd region

def SeparateRanges (left right : zkvm_range) : Prop :=
  ¬ ∃ byte, RangeHasByte left byte ∧ RangeHasByte right byte

def LoadableMemoryWellFormed (space : zkvm_range) (ranges : List zkvm_range) : Prop :=
  (∀ r ∈ ranges, r.size ≠ 0 ∧ InAddressSpace r space) ∧ ranges.Pairwise SeparateRanges

/-- Admissibility of a configured profile, independently of any ELF and of
the executable validator. The mandatory null reservation may cut RAM. -/
def ProfileWellFormed (profile : MemoryProfile) : Prop :=
  let space := profile.address_space
  let nullGuard : zkvm_range := ⟨0, 4096⟩
  let stackGuard : zkvm_range := ⟨profile.stack.base - 4096, 4096⟩
  space.size ≠ 0 ∧ AddressEnd space ≤ 2^64 ∧ profile.memory ≠ [] ∧
  LoadableMemoryWellFormed space profile.memory ∧
  InAddressSpace profile.input space ∧ InAddressSpace profile.stack space ∧
  SeparateRanges profile.input nullGuard ∧ SeparateRanges profile.stack nullGuard ∧
  SeparateRanges profile.input profile.stack ∧
  (profile.stack.size ≠ 0 → 4096 ≤ profile.stack.base.toNat ∧ InAddressSpace stackGuard space ∧
    SeparateRanges profile.input stackGuard)

/-- Some interval grants these attributes to this particular byte. -/
def IntervalAttributesAt (rs : List zkvm_interval) (addr : Int)
    (perm : zkvm_perm) (owner : zkvm_owner) : Prop :=
  ∃ r ∈ rs, r.lo ≤ addr ∧ addr < r.hi ∧ r.perm = perm ∧ r.owner = owner

end ZkvmRef
