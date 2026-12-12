module
prelude
public import Init.Data.BitVec.Basic
public import Trusted.MirSemantics

@[expose] public section

namespace Spec

open Trusted.MirAst Trusted.MirSemantics

def memorySizeTy : MirTy :=
  .struct_ { id := 4085189311, size := 8, alignLog2 := 3, fieldOffsets := [0] }
    [.int .i64 false]

def memoryUnitEnumTy : EnumTy :=
  { id := 72578654
    discrWidth := .isize
    discrSigned := true
    tagRepr := .scalar .i8 false
    discriminants := [0, 1, 2, 3, 4] }

noncomputable def u64LeBytes (n : Nat) : List AllocByte :=
  (leBytesOfNat 8 n).map AllocByte.init

noncomputable def memSizeAlloc (n : BitVec 64) : Allocation :=
  { allocId := 1
    alignLog2 := 3
    mutability := .shared
    bytes := u64LeBytes n.toNat
    live := true }

def memSizeRefVal : Val :=
  .ptr { allocId := some 1, offsetBytes := 0, width := .isize }

noncomputable def memSizeRefQuery (n : BitVec 64) : Query :=
  { args := [memSizeRefVal]
    callerMem := ⟨[memSizeAlloc n]⟩ }

def newQuery (n : BitVec 64) : Query :=
  { args := [.scalar ⟨.isize, false, BitVec.ofNat 128 n.toNat⟩]
    callerMem := ⟨[]⟩ }

def newOut (n : BitVec 64) : TerminalOut :=
  .returned ⟨.tuple [.scalar ⟨.i64, false, BitVec.ofNat 128 n.toNat⟩], ⟨[]⟩⟩

noncomputable def asBytesOut (n : BitVec 64) : TerminalOut :=
  .returned ⟨.scalar ⟨.isize, false, BitVec.ofNat 128 n.toNat⟩, ⟨[memSizeAlloc n]⟩⟩

noncomputable def unitOut (n : BitVec 64) (u : Nat) : TerminalOut :=
  .returned ⟨.enumVal memoryUnitEnumTy u, ⟨[memSizeAlloc n]⟩⟩

def unitThreshold : Nat → Nat
  | 0 => 0
  | 1 => 1024
  | 2 => 1048576
  | 3 => 1073741824
  | _ => 1099511627776

/-- Non-echo behavioral specification for unmodified `crates/bevy_utils/src/memory_size.rs`
(`MemorySize::new`, `MemorySize::as_bytes`, and `MemorySize::appropriate_unit`):

1. `MemorySize::new(n)` wraps every 64-bit `usize` into `MemorySize(n)` without UB.
2. `MemorySize::as_bytes(&MemorySize(n))` recovers `n` exactly without mutating memory.
3. `MemorySize::appropriate_unit(&MemorySize(n))` selects the unique largest unit `u ∈ {0..4}`
   such that `n ≥ 1024^u` (when `u > 0`) and `n < 1024^(u+1)` (when `u < 4`) — formally
   verifying the docstring *"Units are chosen such that the value is at least 1 in that unit"* —
   and is monotone in `n` across all 2^64 inputs. -/
noncomputable def memorySizeSpec (program : Program) : Prop :=
  let epNew  := entryProgForBody program 0
  let epAs   := entryProgForBody program 1
  let epUnit := entryProgForBody program 2
  -- 1. `new` wraps every usize faithfully
  (∀ n : BitVec 64,
    BehaviorV2 epNew (newQuery n) (newOut n) ∧
    ¬ DivergesV2 epNew (newQuery n)) ∧
  -- 2. `as_bytes` recovers the exact byte count from `&MemorySize`
  (∀ n : BitVec 64,
    BehaviorV2 epAs (memSizeRefQuery n) (asBytesOut n) ∧
    ¬ DivergesV2 epAs (memSizeRefQuery n)) ∧
  -- 3. `appropriate_unit` satisfies the exact power-of-1024 maximality contract for all 2^64 inputs
  (∀ n : BitVec 64,
    ∃ u : Nat,
      u ≤ 4 ∧
      BehaviorV2 epUnit (memSizeRefQuery n) (unitOut n u) ∧
      ¬ DivergesV2 epUnit (memSizeRefQuery n) ∧
      (u > 0 → unitThreshold u ≤ n.toNat) ∧
      (u < 4 → n.toNat < unitThreshold (u + 1))) ∧
  -- 4. `appropriate_unit` is monotone
  (∀ a b : BitVec 64, ∀ ua ub : Nat,
    a.toNat ≤ b.toNat →
    BehaviorV2 epUnit (memSizeRefQuery a) (unitOut a ua) →
    BehaviorV2 epUnit (memSizeRefQuery b) (unitOut b ub) →
    ua ≤ ub)

noncomputable def specs : SpecsV2 :=
  { safety := fun _ _ => True
    property := memorySizeSpec }

end Spec

end
