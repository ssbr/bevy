module
prelude
public import Expected
import Anneal.MirWp

namespace Proof

open Trusted.MirAst Trusted.MirSemantics Anneal.MirWp

/-- Concrete step check using `evalStepV2Choice p 0` and `ValidChoiceV2 p s 0`. -/
private noncomputable def traceFaultV2 (p : Program) : Nat → State → FaultKind → Prop
  | 0, _, _ => False
  | fuel + 1, s, k =>
      ValidChoiceV2 p s 0 ∧
      match evalStepV2Choice p 0 s with
      | .fault k' => k' = k
      | .step s' => traceFaultV2 p fuel s' k
      | .done _ => False

private theorem reaches_fault_of_trace {p : Program} {fuel : Nat} {s₀ s : State} {k : FaultKind}
    (hReach : ReachesV2 p s₀ s) (hTrace : traceFaultV2 p fuel s k) :
    ∃ sf, ReachesV2 p s₀ sf ∧ StepV2 p sf (.fault k) := by
  induction fuel generalizing s with
  | zero => exact False.elim hTrace
  | succ fuel ih =>
      unfold traceFaultV2 at hTrace
      cases hTrace with
      | intro hValid hStepProp =>
          cases hStep : evalStepV2Choice p 0 s with
          | fault k' =>
              rw [hStep] at hStepProp
              subst hStepProp
              exact ⟨s, hReach, ⟨0, hValid, hStep⟩⟩
          | step s' =>
              rw [hStep] at hStepProp
              exact ih (ReachesV2.tail hReach ⟨0, hValid, hStep⟩) hStepProp
          | done _ =>
              rw [hStep] at hStepProp
              exact False.elim hStepProp

private noncomputable def traceQueryFaultV2 (p : Program) (fuel : Nat) (q : Query) (k : FaultKind) : Prop :=
  match initStateV2 p q with
  | .error k' => k' = k
  | .ok s₀ => traceFaultV2 p fuel s₀ k

private theorem reachesResultV2_fault_of_trace {p : Program} {fuel : Nat} {q : Query} {k : FaultKind}
    (h : traceQueryFaultV2 p fuel q k) :
    ReachesResultV2 p q (.fault k) := by
  unfold ReachesResultV2
  unfold traceQueryFaultV2 at h
  cases hInit : initStateV2 p q with
  | error k' =>
      rw [hInit] at h
      subst h
      rfl
  | ok s₀ =>
      rw [hInit] at h
      exact reaches_fault_of_trace (ReachesV2.refl s₀) h

/-- Kernel-checked concrete MIR Profile v2 trace proving `last_element(validPtr, 0)` reaches `.fault .undefined`! -/
private theorem zero_len_reaches_ub :
    ReachesResultV2 (entryProgForBody Captured.program 0) Spec.queryZeroLen (.fault .undefined) :=
  reachesResultV2_fault_of_trace (fuel := 20)
    ⟨rfl, ⟨rfl, ⟨rfl, ⟨rfl, ⟨rfl, ⟨rfl, ⟨rfl, ⟨rfl, ⟨rfl, ⟨rfl, ⟨rfl, ⟨rfl, ⟨rfl, ⟨rfl, rfl⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩

private theorem zero_len_not_wf :
    ¬ WellFormedV2 (entryProgForBody Captured.program 0) Spec.queryZeroLen := by
  intro hWf
  exact hWf.2 .undefined zero_len_reaches_ub

/-- Kernel-checked execution proving `last_element(validPtr, 1)` returns `Some(validPtr)` without UB! -/
private theorem one_len_exec :
    execProgV2 (entryProgForBody Captured.program 0) 30 Spec.queryOneLen
      (fun out => out = Spec.expectedOneOut) := rfl

private theorem one_len_total :
    WellFormedV2 (entryProgForBody Captured.program 0) Spec.queryOneLen ∧
    BehaviorV2 (entryProgForBody Captured.program 0) Spec.queryOneLen Spec.expectedOneOut ∧
    ¬ DivergesV2 (entryProgForBody Captured.program 0) Spec.queryOneLen := by
  have ⟨post, terminates, out, returned, result⟩ :=
    wellFormed_and_spec_of_execV2_base (entryProgForBody Captured.program 0)
      Spec.queryOneLen 30 (fun out => out = Spec.expectedOneOut) one_len_exec
  exact ⟨post.1, result ▸ returned, terminates⟩

private theorem body0_valid_zero : ValidEntryArgsV2 Captured.body_0 Spec.queryZeroLen := by
  refine ⟨rfl, rfl, rfl, rfl, rfl⟩

private theorem property_holds : Spec.lastElementUbWitness Captured.program :=
  ⟨body0_valid_zero, zero_len_reaches_ub, zero_len_not_wf, one_len_total.2.1, one_len_total.2.2⟩

public theorem verify : Expected.claim := by
  refine ⟨rfl, rfl, rfl, rfl, rfl, rfl, ?_, property_holds⟩
  intro id body found
  cases id with
  | zero =>
      have same : Captured.program.bodies[0] = body := Option.some.inj found
      subst body
      refine ⟨found, rfl, ?_⟩
      intro q _ hPre
      have hEq : q = Spec.queryOneLen := hPre rfl
      subst hEq
      exact one_len_total.1
  | succ id => cases found

end Proof
