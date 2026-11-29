/-
Properties the loader must establish (standards/elf-loading-and-validation,
standards/memory-layout-restrictions, standards/memory-safety-guard-regions), stated over the
machine state `load` produces. Definitions only; nothing here is proved.
-/
import ZkvmRef.Loader
import ZkvmRef.StaticLibrary

open LeanRV64DExecutable.Functions

namespace ZkvmRef

/-- The memory image of a segment: its `p_filesz` file bytes followed by `p_memsz - p_filesz`
zero bytes. -/
def segmentBytes (b : ByteArray) (ph : zkvm_phdr) : ByteArray :=
  let off := ph.offset.toNat
  b.extract off (off + ph.filesz.toNat) ++ ⟨Array.replicate (ph.memsz.toNat - ph.filesz.toNat) 0⟩

/-- Every non-empty `PT_LOAD` segment is in memory at `p_vaddr`: its file bytes followed by
`p_memsz - p_filesz` zeros (bss zeroing). [ELF11][ELF12][ELF28] -/
def SegmentsLoaded (bytes : ByteArray) (img : Image) (s : MState) : Prop :=
  ∀ ph ∈ img.elf.phdrs, ph.ptype = ZKVM_PT_LOAD → ph.memsz ≠ 0 →
    readMem s ph.vaddr.toNat ph.memsz.toNat = some (segmentBytes bytes ph)

/-- Execution starts at `e_entry`. -/
def PcAtEntry (img : Image) (s : MState) : Prop := pc s = BitVec.ofInt 64 img.elf.entry

/-- No memory region contains a byte of the null page or of the stack guard page. [GUA3][GUA8] -/
def GuardsUnmapped (p : MemoryProfile) (s : MState) : Prop :=
  ∀ r ∈ pmaRegions s, ∀ x,
    (InRange zkvm_null_page.base.toNat zkvm_null_page.size.toNat x ∨
      InRange (zkvm_stack_guard p).base.toNat (zkvm_stack_guard p).size.toNat x) →
      ¬ InRange r.base.toNat r.size.toNat x

/-- No memory region is both writable and executable. [ELF17] -/
def WXRespected (s : MState) : Prop :=
  ∀ r ∈ pmaRegions s, ¬ (r.attributes.writable = true ∧ r.attributes.executable = true)

/-- Executable memory is readable exactly under a read+execute profile. [ELF21][ELF22] -/
def ExecMatchesProfile (p : MemoryProfile) (s : MState) : Prop :=
  ∀ r ∈ pmaRegions s, r.attributes.executable = true →
    (r.attributes.readable = true ↔ p.exec_perm = .ZKVM_EXEC_RX)

/-- Whenever the loader accepts an ELF, the resulting machine satisfies all of the above. -/
def LoaderCorrect (p : MemoryProfile) : Prop :=
  ∀ bytes m s img, validate p bytes = .ok img → load p bytes m = .ok s →
    SegmentsLoaded bytes img s ∧ PcAtEntry img s ∧ GuardsUnmapped p s ∧ WXRespected s ∧
      ExecMatchesProfile p s

/-- File bytes are extended with zero outside the supplied vector. -/
def sourceByte {length : Nat} (file : Vector (BitVec 8) length) (offset : Int) : BitVec 8 :=
  if 0 ≤ offset ∧ offset < length then file[offset.toNat]! else 0

/-- Pure memory updates for the loader stream, using the architectural address width. -/
abbrev ByteMemory := Std.ExtHashMap Nat (BitVec 8)

def writeAtOffset {length : Nat} (file : Vector (BitVec 8) length) (offset : Int)
    (addressAndMemory : BitVec 64 × ByteMemory) (i : Nat) : BitVec 64 × ByteMemory :=
  let (address, mem) := addressAndMemory
  (Sail.BitVec.addInt address 1, mem.insert address.toNat (sourceByte file (offset + i)))

/-- The file slice precedes the zero tail for every loadable header. -/
def segmentFileWrites {length : Nat} (file : Vector (BitVec 8) length)
    (previous : ByteMemory) (segment : zkvm_phdr) : ByteMemory :=
  if segment.ptype = 1 then
    let withFile := List.foldl (writeAtOffset file segment.offset)
      (to_bits_truncate segment.vaddr, previous) (List.range' 0 segment.filesz.toNat)
    let withBss := List.foldl (writeAtOffset file length)
      (to_bits_truncate (segment.vaddr + segment.filesz), withFile.2)
      (List.range' 0 (segment.memsz - segment.filesz).toNat)
    withBss.2
  else previous

def ElfHeaderFieldWindows : List (Int × Int) :=
  [(0, 4), (4, 1), (5, 1), (16, 2), (18, 2), (24, 8), (32, 8), (54, 2), (56, 2)]

/-- ELF64 header fields that affect this loader's validation. Section
metadata, flags, and padding are outside these ranges. -/
def ElfHeaderBytesMatch {length₁ length₂ : Nat}
    (first : Vector (BitVec 8) length₁) (second : Vector (BitVec 8) length₂) : Prop :=
  ∀ window ∈ ElfHeaderFieldWindows, ∀ i, 0 ≤ i → i < window.2 →
    sourceByte first (window.1 + i) = sourceByte second (window.1 + i)

/-- Loaded file bytes agree at every offset the program segments contribute. -/
def SegmentFileBytesMatch {length₁ length₂ : Nat}
    (first : Vector (BitVec 8) length₁) (second : Vector (BitVec 8) length₂) (headers : List zkvm_phdr) : Prop :=
  ∀ header ∈ headers, header.ptype = 1 → ∀ index, 0 ≤ index → index < header.filesz →
    sourceByte first (header.offset + index) = sourceByte second (header.offset + index)

end ZkvmRef
