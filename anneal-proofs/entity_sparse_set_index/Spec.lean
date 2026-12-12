module
prelude
public import Init.Data.BitVec.Basic
public import Trusted.MirSemantics

@[expose] public section

namespace Spec

open Trusted.MirAst Trusted.MirSemantics

def u32Val (x : BitVec 32) : Val :=
  .scalar ⟨.i32, false, BitVec.ofNat 128 x.toNat⟩

def u64Val (y : BitVec 64) : Val :=
  .scalar ⟨.i64, false, BitVec.ofNat 128 y.toNat⟩

def u64Out (y : BitVec 64) : TerminalOut :=
  .returned ⟨u64Val y, ⟨[]⟩⟩

def u32Query (x : BitVec 32) : Query :=
  { args := [u32Val x] }

def panicSentinel : BitVec 64 := BitVec.ofNat 64 0xFFFF_FFFF_FFFF_FFFF

/-- Formal universal bug theorem for `impl SparseSetIndex for EntityIndex`
(`crates/bevy_ecs/src/entity/mod.rs:226-236`, also breaking `impl SparseSetIndex for Entity` at `:763-773`):

For EVERY valid `EntityIndex` logical value `idx < u32::MAX` (all 2^32 - 1 valid entities):
1. When `idx = 0`, `try_from_bits(0)` returns `None` (`roundtrip_try(0) = u64::MAX`), so
   `EntityIndex::get_sparse_set_index(EntityIndex(0).sparse_set_index())` PANICS.
2. When `1 ≤ idx < u32::MAX`, `roundtrip_try(idx)` returns `(~~~idx) as u64`, which is NEVER
   equal to `idx as u64` (`(~~~idx) ≠ idx` for all 32-bit integers).

Therefore, the `SparseSetIndex` round-trip invariant fails for 100% of all valid `EntityIndex` values! -/
noncomputable def sparseSetIndexAlwaysBroken (program : Program) : Prop :=
  let entry := entryProgForBody program 0
  -- Case 1: idx = 0 hits the None/panic path
  (Behavior entry (u32Query (BitVec.ofNat 32 0)) (u64Out panicSentinel) ∧
    ¬ Diverges entry (u32Query (BitVec.ofNat 32 0))) ∧
  -- Case 2: EVERY nonzero valid idx returns (~~~idx) as u64, strictly different from idx!
  (∀ x : BitVec 32,
    0 < x.toNat →
    x.toNat < 0xFFFF_FFFF →
    Behavior entry (u32Query x) (u64Out (BitVec.ofNat 64 (~~~x).toNat)) ∧
    ¬ Diverges entry (u32Query x) ∧
    (~~~x) ≠ x)

noncomputable def specs : Specs :=
  ⟨fun _ _ => True, sparseSetIndexAlwaysBroken⟩

end Spec

end
