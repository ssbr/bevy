module
prelude
public import Init.Data.BitVec.Basic
public import Trusted.MirSemantics

@[expose] public section

namespace Spec

open Trusted.MirAst Trusted.MirSemantics

def u64Val (x : BitVec 64) : Val :=
  .scalar ⟨.i64, false, BitVec.ofNat 128 x.toNat⟩

def u64Out (y : BitVec 64) : TerminalOut :=
  .returned ⟨u64Val y, ⟨[]⟩⟩

def u64Query (x : BitVec 64) : Query :=
  { args := [u64Val x] }

def low32Mask : BitVec 64 := BitVec.ofNat 64 0xFFFF_FFFF

/-- `EntityHasher::hash_for_64_bit` (body 0) and `EntityHasher::hash_for_32_bit` (body 1):
1. Both are total and UB-free on all 2^64 inputs.
2. `hash_for_64_bit` preserves the low 32 bits unchanged (pass-through for SwissTable H1).
3. `hash_for_32_bit` leaves the upper 32 bits identical to `hash_for_64_bit`.
4. Both are mathematical bijections (injective and surjective) on `u64`. -/
noncomputable def entityHashBijection (program : Program) : Prop :=
  let e64 := entryProgForBody program 0
  let e32 := entryProgForBody program 1
  -- Totality & low-32 pass-through of hash_for_64_bit
  (∀ x : BitVec 64,
    ∃ y : BitVec 64,
      Behavior e64 (u64Query x) (u64Out y) ∧
      ¬ Diverges e64 (u64Query x) ∧
      (y &&& low32Mask) = (x &&& low32Mask)) ∧
  -- Injectivity of hash_for_64_bit
  (∀ x₁ x₂ y : BitVec 64,
    Behavior e64 (u64Query x₁) (u64Out y) →
    Behavior e64 (u64Query x₂) (u64Out y) →
    x₁ = x₂) ∧
  -- Surjectivity of hash_for_64_bit
  (∀ y : BitVec 64,
    ∃ x : BitVec 64, Behavior e64 (u64Query x) (u64Out y)) ∧
  -- Totality & upper-32 preservation of hash_for_32_bit
  (∀ x : BitVec 64,
    ∃ y z : BitVec 64,
      Behavior e64 (u64Query x) (u64Out y) ∧
      Behavior e32 (u64Query x) (u64Out z) ∧
      ¬ Diverges e32 (u64Query x) ∧
      (z >>> 32) = (y >>> 32)) ∧
  -- Injectivity of hash_for_32_bit
  (∀ x₁ x₂ z : BitVec 64,
    Behavior e32 (u64Query x₁) (u64Out z) →
    Behavior e32 (u64Query x₂) (u64Out z) →
    x₁ = x₂) ∧
  -- Surjectivity of hash_for_32_bit
  (∀ z : BitVec 64,
    ∃ x : BitVec 64, Behavior e32 (u64Query x) (u64Out z))

noncomputable def specs : Specs := ⟨fun _ _ => True, entityHashBijection⟩

end Spec

end
