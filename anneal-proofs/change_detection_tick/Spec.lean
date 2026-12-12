module
prelude
public import Init.Data.BitVec.Basic
public import Trusted.MirSemantics

@[expose] public section

namespace Spec

open Trusted.MirAst Trusted.MirSemantics

def maxChangeAge : Nat := 3258167296 -- u32::MAX - (2 * 518_400_000 - 1)
def maxSummaryAge : Nat := 1110683648 -- u32::MAX / 2 - (2 * 518_400_000 - 1)
def halfU32 : Nat := 2147483648 -- 2^31

def u32Val (x : BitVec 32) : Val :=
  .scalar ⟨.i32, false, BitVec.ofNat 128 x.toNat⟩

def u32Out (x : BitVec 32) : TerminalOut :=
  .returned ⟨u32Val x, ⟨[]⟩⟩

def boolOut (b : Bool) : TerminalOut :=
  .returned ⟨.bool b, ⟨[]⟩⟩

def q1 (a : BitVec 32) : Query := { args := [u32Val a] }
def q2 (a b : BitVec 32) : Query := { args := [u32Val a, u32Val b] }
def q3 (a b c : BitVec 32) : Query := { args := [u32Val a, u32Val b, u32Val c] }

/-- Formal behavioral specification of Bevy's change-detection tick and summary-tick
wraparound arithmetic (`crates/bevy_ecs/src/change_detection/tick.rs`).

Bodies:
- body 0: `tick_is_newer_than(tick, last_run, this_run) -> bool`
- body 1: `summary_conservative(this_run) -> u32`
- body 2: `summary_may_have_changed(summary, last_run, this_run) -> bool`
- body 3: `tick_check_tick(tick, present) -> u32`
- body 4: `summary_check_tick(summary, present) -> u32`
-/
noncomputable def changeDetectionInvariants (program : Program) : Prop :=
  let epNewer := entryProgForBody program 0
  let epCons  := entryProgForBody program 1
  let epMay   := entryProgForBody program 2
  let epChkT  := entryProgForBody program 3
  let epChkS  := entryProgForBody program 4
  -- 1. Wraparound / translation invariance of `Tick::is_newer_than` over all 2^128 inputs
  (∀ c last_run this_run delta : BitVec 32,
    ∃ b : Bool,
      Behavior epNewer (q3 c last_run this_run) (boolOut b) ∧
      ¬ Diverges epNewer (q3 c last_run this_run) ∧
      Behavior epNewer (q3 (c + delta) (last_run + delta) (this_run + delta)) (boolOut b)) ∧
  -- 2. Wraparound / translation invariance of `SummaryTick::may_have_changed` over all 2^128 inputs
  (∀ s last_run this_run delta : BitVec 32,
    ∃ b : Bool,
      Behavior epMay (q3 s last_run this_run) (boolOut b) ∧
      ¬ Diverges epMay (q3 s last_run this_run) ∧
      Behavior epMay (q3 (s + delta) (last_run + delta) (this_run + delta)) (boolOut b)) ∧
  -- 3. Unconditional conservatism of `SummaryTick::conservative(this_run)`
  (∀ last_run this_run : BitVec 32,
    ∃ s : BitVec 32,
      Behavior epCons (q1 this_run) (u32Out s) ∧
      ¬ Diverges epCons (q1 this_run) ∧
      Behavior epMay (q3 s last_run this_run) (boolOut true)) ∧
  -- 4. Zero-false-negative soundness: if summary tick `s` is at least as new as component tick `c`
  --    (or in the future relative to `this_run`), any detected change in `c` implies `may_have_changed(s) = true`.
  (∀ c s last_run this_run : BitVec 32,
    ((this_run - s).toNat ≥ halfU32 ∨ (this_run - s).toNat ≤ (this_run - c).toNat) →
    Behavior epNewer (q3 c last_run this_run) (boolOut true) →
    Behavior epMay (q3 s last_run this_run) (boolOut true)) ∧
  -- 5. `Tick::check_tick` bounds relative age to `≤ MAX_CHANGE_AGE` and is idempotent
  (∀ t present : BitVec 32,
    ∃ t' : BitVec 32,
      Behavior epChkT (q2 t present) (u32Out t') ∧
      ¬ Diverges epChkT (q2 t present) ∧
      (present - t').toNat ≤ maxChangeAge ∧
      Behavior epChkT (q2 t' present) (u32Out t')) ∧
  -- 6. `AtomicSummaryTick::check_tick` bounds relative age to `≤ MAX_SUMMARY_AGE`, is idempotent,
  --    and never ages a past summary tick (preserves conservatism / no false negatives)
  (∀ s present : BitVec 32,
    ∃ s' : BitVec 32,
      Behavior epChkS (q2 s present) (u32Out s') ∧
      ¬ Diverges epChkS (q2 s present) ∧
      (present - s').toNat ≤ maxSummaryAge ∧
      Behavior epChkS (q2 s' present) (u32Out s') ∧
      ((present - s).toNat < halfU32 → (present - s').toNat ≤ (present - s).toNat))

noncomputable def specs : Specs :=
  ⟨fun _ _ => True, changeDetectionInvariants⟩

end Spec

end
