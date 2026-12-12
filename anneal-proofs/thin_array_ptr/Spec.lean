module
prelude
public import Trusted.MirSemantics

@[expose] public section

namespace Spec

open Trusted.MirAst Trusted.MirSemantics

/-- A valid live 4-byte mutable allocation (e.g. a `ThinArrayPtr<u8>` buffer of capacity 4). -/
def validAlloc : Allocation :=
  { allocId := 1
    alignLog2 := 0
    mutability := .mut
    bytes := [.init 0, .init 0, .init 0, .init 0]
    live := true }

def validPtr : Val :=
  .ptr { allocId := some 1, offsetBytes := 0, width := .isize }

/-- Query calling `last_element(data, current_len = 0)` on a valid live 4-byte allocation.
This satisfies the documented contract of `ThinArrayPtr::last_element`:
"Get a raw pointer to the last element of the array, return `None` if the length is 0.
 Safety: ensure that `current_len` is indeed the len of the array." -/
def queryZeroLen : Query :=
  { args := [validPtr, .scalar ⟨.isize, false, BitVec.ofNat 128 0⟩]
    callerMem := ⟨[validAlloc]⟩ }

/-- Query calling `last_element(data, current_len = 1)` on the same valid live 4-byte allocation. -/
def queryOneLen : Query :=
  { args := [validPtr, .scalar ⟨.isize, false, BitVec.ofNat 128 1⟩]
    callerMem := ⟨[validAlloc]⟩ }

def expectedOneOut : TerminalOut :=
  .returned ⟨.optionVal (some validPtr), ⟨[validAlloc]⟩⟩

/-- Formal UB witness for `ThinArrayPtr::last_element` (`crates/bevy_ecs/src/storage/thin_array_ptr.rs:298-300`):
1. `queryZeroLen` (`current_len = 0` on a live 4-byte allocation) is a valid Profile v2 entry query.
2. Executing `last_element` on `queryZeroLen` reaches `.fault .undefined` (immediate UB from eager
   `self.data.as_ptr().add(current_len - 1)` with `0usize.wrapping_sub(1) = usize::MAX`),
   so `¬ WellFormedV2 (entryProgForBody program 0) queryZeroLen`.
3. By contrast, `queryOneLen` (`current_len = 1`) succeeds without UB and returns `Some(validPtr)`. -/
noncomputable def lastElementUbWitness (program : Program) : Prop :=
  let entry := entryProgForBody program 0
  (match Trusted.MirSemantics.getElem? program.bodies 0 with
   | some b => ValidEntryArgsV2 b queryZeroLen
   | none => False) ∧
  ReachesResultV2 entry queryZeroLen (.fault .undefined) ∧
  ¬ WellFormedV2 entry queryZeroLen ∧
  BehaviorV2 entry queryOneLen expectedOneOut ∧
  ¬ DivergesV2 entry queryOneLen

/-- Narrowed safety precondition excluding the buggy `current_len = 0` case
(admitting `queryOneLen` to establish `UnitTheoremV2` while `property` proves UB on `queryZeroLen`). -/
noncomputable def safetyPre (identity : String) (q : Query) : Prop :=
  if identity == "rust-path-v1::last_element" then q = queryOneLen else True

noncomputable def specs : SpecsV2 :=
  { safety := safetyPre, property := lastElementUbWitness }

end Spec

end
