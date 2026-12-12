module
prelude
public import Expected
import Init.Data.BitVec.Lemmas
import Anneal.BitVec
import Anneal.MirWp
import Anneal.MirTotal.Ops
import Anneal.MirSymExec
import Anneal.MirSymExecCall

namespace Proof

open Trusted.MirAst Trusted.MirSemantics Anneal.Framework.StepWp Anneal.MirWp Anneal.MirTotal Anneal.MirSymExec Anneal.MirSymExecCall

private theorem pow2_8 : Nat.pow 2 8 = 256 := rfl
private theorem pow2_16 : Nat.pow 2 16 = 65536 := by
  change (2 : Nat) ^ (8 + 8) = 65536
  rw [Nat.pow_add]
private theorem pow2_32 : Nat.pow 2 32 = 4294967296 := by
  change (2 : Nat) ^ (16 + 16) = 4294967296
  rw [Nat.pow_add]
private theorem pow2_64 : Nat.pow 2 64 = 18446744073709551616 := by
  change (2 : Nat) ^ (32 + 32) = 18446744073709551616
  rw [Nat.pow_add]

private theorem bv_toNat_ofNat (w k : Nat) : (BitVec.ofNat w k).toNat = k % Nat.pow 2 w := rfl

private theorem pow32_le_pow64 : Nat.pow 2 32 ≤ Nat.pow 2 64 :=
  Anneal.BitVec.nat_pow_le_pow_right (by decide : 32 ≤ 64)

private theorem pow64_le_pow128 : Nat.pow 2 64 ≤ Nat.pow 2 128 :=
  Anneal.BitVec.nat_pow_le_pow_right (by decide : 64 ≤ 128)

private theorem pow32_le_pow128 : Nat.pow 2 32 ≤ Nat.pow 2 128 :=
  Nat.le_trans pow32_le_pow64 pow64_le_pow128

private theorem lt_pow64_of_lt_pow32 {n : Nat} (h : n < Nat.pow 2 32) : n < Nat.pow 2 64 :=
  Nat.lt_of_lt_of_le h pow32_le_pow64

private theorem lt_pow128_of_lt_pow32 {n : Nat} (h : n < Nat.pow 2 32) : n < Nat.pow 2 128 :=
  Nat.lt_of_lt_of_le h pow32_le_pow128

private theorem lt_pow128_of_lt_pow64 {n : Nat} (h : n < Nat.pow 2 64) : n < Nat.pow 2 128 :=
  Nat.lt_of_lt_of_le h pow64_le_pow128

private theorem u32Max_lt_pow32 : (4294967295 : Nat) < Nat.pow 2 32 := by
  rw [pow2_32]; decide

private theorem u64Max_lt_pow64 : (18446744073709551615 : Nat) < Nat.pow 2 64 := by
  rw [pow2_64]; decide

private theorem u32Max128_toNat : (BitVec.ofNat 128 4294967295).toNat = 4294967295 := by
  rw [bv_toNat_ofNat, Nat.mod_eq_of_lt (lt_pow128_of_lt_pow32 u32Max_lt_pow32)]

private theorem zero128_toNat : (BitVec.ofNat 128 0).toNat = 0 := by
  rw [bv_toNat_ofNat, Nat.zero_mod]

private theorem u64Max128_toNat : (BitVec.ofNat 128 18446744073709551615).toNat = 18446744073709551615 := by
  rw [bv_toNat_ofNat, Nat.mod_eq_of_lt (lt_pow128_of_lt_pow64 u64Max_lt_pow64)]

private def u32MaxBv : BitVec 32 := BitVec.ofNat 32 4294967295

private theorem u32MaxBv_toNat : u32MaxBv.toNat = 4294967295 := by
  rw [u32MaxBv, bv_toNat_ofNat, Nat.mod_eq_of_lt u32Max_lt_pow32]

private theorem u32MaxBv_testBit (i : Nat) (hi : i < 32) :
    u32MaxBv.toNat.testBit i = true := by
  rw [u32MaxBv_toNat]
  have hAll : ∀ k : Fin 32, (4294967295 : Nat).testBit k.val = true := by decide
  exact hAll ⟨i, hi⟩

private theorem xor_u32Max_eq_not (x : BitVec 32) : x ^^^ u32MaxBv = ~~~x := by
  apply Anneal.BitVec.eq_of_testBit_eq
  intro i hi
  change (Anneal.BitVec.xor x u32MaxBv).toNat.testBit i = (~~~x).toNat.testBit i
  rw [Anneal.BitVec.testBit_xor, u32MaxBv_testBit i hi]
  change (x.getLsbD i != true) = (~~~x).getLsbD i
  rw [BitVec.getLsbD_not, decide_eq_true hi, Bool.true_and]
  cases x.getLsbD i <;> rfl

private theorem not_ne_self_u32 (x : BitVec 32) : (~~~x) ≠ x := by
  intro h
  have h0 : (~~~x).getLsbD 0 = x.getLsbD 0 := congrArg (fun b => b.getLsbD 0) h
  rw [BitVec.getLsbD_not] at h0
  cases hx : x.getLsbD 0 <;> rw [hx] at h0 <;> cases h0

private theorem u32Val_bits_lt (x : BitVec 32) :
    (BitVec.ofNat 128 x.toNat).toNat < intWidthModulus .i32 := by
  rw [bv_toNat_ofNat, Nat.mod_eq_of_lt (lt_pow128_of_lt_pow32 x.isLt)]
  exact x.isLt

private theorem u32Val_truncate (x : BitVec 32) :
    truncateBits .i32 (BitVec.ofNat 128 x.toNat) = BitVec.ofNat 128 x.toNat :=
  truncateBits_of_toNat_lt (u32Val_bits_lt x)

private theorem u32Scalar_wf (x : BitVec 32) :
    (ScalarVal.mk .i32 false (BitVec.ofNat 128 x.toNat)).wf = true := by
  unfold ScalarVal.wf
  exact decide_eq_true (u32Val_truncate x)

private theorem checkVal_u32 (x : BitVec 32) :
    checkVal (Spec.u32Val x) (.int .i32 false) = true := by
  dsimp only [checkVal, Spec.u32Val, Val.ty?]
  rw [u32Scalar_wf x]
  rfl

private theorem valid_u32_arg (x : BitVec 32) :
    ValidEntryArgs Captured.body_0 [Spec.u32Val x] := by
  unfold ValidEntryArgs
  change (checkVal (Spec.u32Val x) (.int .i32 false) && true) = true
  rw [checkVal_u32 x]; rfl

private def symEnv (x : BitVec 32) : SymEnv := fun _ => Spec.u32Val x

private theorem symArg0_eval (x : BitVec 32) :
    ([SymVal.scalar (.var 0 .i32 false)].map (SymVal.eval (symEnv x))) = [Spec.u32Val x] := by
  dsimp only [List.map, SymVal.eval, SymScalar.eval, symEnv, Spec.u32Val]
  rw [truncateBitsComp_eq, u32Val_truncate]

private def symU32Max : SymScalar :=
  .lit ⟨.i32, false, BitVec.ofNat 128 4294967295⟩

private def symU32Zero : SymScalar :=
  .lit ⟨.i32, false, BitVec.ofNat 128 0⟩

private def symU64Max : SymScalar :=
  .lit ⟨.i64, false, BitVec.ofNat 128 18446744073709551615⟩

private def symXor1 : SymScalar :=
  .binOp .bitXor (.var 0 .i32 false) symU32Max

private def symXor2 : SymScalar :=
  .binOp .bitXor symXor1 symU32Max

private def symUsize : SymScalar :=
  .cast .isize false symXor2

private def symBits : SymScalar :=
  .cast .i32 false symUsize

private def symCond : SymBool :=
  .cmp .eq symBits symU32Zero

private def symNonzeroRet : SymScalar :=
  .cast .i64 false (.binOp .bitXor symBits symU32Max)

private def slotsBeforeSwitch : List SymSlot :=
  [ .immediate none,
    .immediate (some (.scalar (.var 0 .i32 false))),
    .immediate (some (.scalar symXor1)),
    .dead,
    .immediate (some (.scalar symXor2)),
    .dead,
    .immediate (some (.scalar symUsize)),
    .dead,
    .immediate (some (.scalar symBits)),
    .dead,
    .immediate (some (.bool symCond)),
    .immediate none,
    .dead, .dead, .dead ]

private def slotsAfterSwitch : List SymSlot :=
  [ .immediate none,
    .immediate (some (.scalar (.var 0 .i32 false))),
    .immediate (some (.scalar symXor1)),
    .dead,
    .immediate (some (.scalar symXor2)),
    .dead,
    .immediate (some (.scalar symUsize)),
    .dead,
    .immediate (some (.scalar symBits)),
    .dead,
    .immediate none,
    .immediate none,
    .dead, .dead, .dead ]

private def sMid : SymProg :=
  { frames := [{ core := { block := 0, stmt := 24, slots := slotsBeforeSwitch },
                 hdr := ⟨0, none, none, none⟩ }],
    conds := [] }

private def sBb1 : SymProg :=
  { frames := [{ core := { block := 1, stmt := 0, slots := slotsAfterSwitch },
                 hdr := ⟨0, none, none, none⟩ }],
    conds := [] }

private def sBb2 : SymProg :=
  { frames := [{ core := { block := 2, stmt := 0, slots := slotsAfterSwitch },
                 hdr := ⟨0, none, none, none⟩ }],
    conds := [] }

private def concU64Max : SymVal :=
  .conc (.scalar ⟨.i64, false, BitVec.ofNat 128 18446744073709551615⟩)

private theorem runPrefix_ok :
    symProgRunSteps (entryProgForBody Captured.program 0) 24
      (symProgEntry 0 Captured.body_0 [.scalar (.var 0 .i32 false)]) = .step sMid := rfl

private theorem runBb1_ok :
    symProgRunSteps (entryProgForBody Captured.program 0) 9 sBb1 =
      .ret concU64Max [] := rfl

private theorem runBb2_ok :
    symProgRunSteps (entryProgForBody Captured.program 0) 18 sBb2 =
      .ret (.scalar symNonzeroRet) [] := rfl

private theorem eval_binOp_of_eq (env : SymEnv) (op : BinOp) (l r : SymScalar)
    {lv rv res : ScalarVal}
    (hl : l.eval env = lv) (hr : r.eval env = rv)
    (hop : evalBinOp op (.scalar lv) (.scalar rv) = .ok (.scalar res)) :
    (SymScalar.binOp op l r).eval env = res := by
  dsimp only [SymScalar.eval]
  rw [hl, hr, evalBinOpComp_eq, hop]

private theorem eval_cast_of_eq (env : SymEnv) (dstW : IntWidth) (dstS : Bool) (src : SymScalar)
    {sv res : ScalarVal}
    (hs : src.eval env = sv)
    (hc : evalIntToIntCast (.scalar sv) (.int dstW dstS) = .ok (.scalar res)) :
    (SymScalar.cast dstW dstS src).eval env = res := by
  dsimp only [SymScalar.eval]
  rw [hs, evalIntToIntCastComp_eq, hc]

private theorem eval_bitXor_u32Max (env : SymEnv) (s : SymScalar) (y : BitVec 32)
    (hs : s.eval env = ⟨.i32, false, BitVec.ofNat 128 y.toNat⟩) :
    (SymScalar.binOp .bitXor s symU32Max).eval env =
      ⟨.i32, false, BitVec.ofNat 128 (~~~y).toNat⟩ := by
  have hMaxLt : (BitVec.ofNat 128 4294967295).toNat < intWidthModulus .i32 := by
    rw [u32Max128_toNat]; exact u32Max_lt_pow32
  have hMaxEval : symU32Max.eval env = ⟨.i32, false, BitVec.ofNat 128 4294967295⟩ := by
    dsimp only [symU32Max, SymScalar.eval]
    rw [truncateBitsComp_eq, truncateBits_of_toNat_lt hMaxLt]
  have hOp : evalBinOp .bitXor
      (.scalar ⟨.i32, false, BitVec.ofNat 128 y.toNat⟩)
      (.scalar ⟨.i32, false, BitVec.ofNat 128 4294967295⟩) =
      .ok (.scalar ⟨.i32, false, BitVec.ofNat 128 (~~~y).toNat⟩) := by
    rw [evalBinOp_bitXor_eq .i32 false _ _ (u32Val_bits_lt y) hMaxLt]
    apply congrArg Except.ok
    apply congrArg Val.scalar
    apply congrArg (ScalarVal.mk .i32 false)
    have hEq :
        BitVec.ofNat 128
          (Nat.xor (BitVec.ofNat 128 y.toNat).toNat (BitVec.ofNat 128 4294967295).toNat) =
        BitVec.ofNat 128 (~~~y).toNat := by
      apply congrArg (BitVec.ofNat 128)
      rw [u32Max128_toNat, bv_toNat_ofNat, Nat.mod_eq_of_lt (lt_pow128_of_lt_pow32 y.isLt),
        ← xor_u32Max_eq_not y, BitVec.toNat_xor, u32MaxBv_toNat]
      rfl
    rw [hEq, u32Val_truncate]
  exact eval_binOp_of_eq env .bitXor s symU32Max hs hMaxEval hOp

private theorem symBits_eval (x : BitVec 32) :
    symBits.eval (symEnv x) = ⟨.i32, false, BitVec.ofNat 128 x.toNat⟩ := by
  have hVar : (SymScalar.var 0 .i32 false).eval (symEnv x) =
      ⟨.i32, false, BitVec.ofNat 128 x.toNat⟩ := by
    dsimp only [SymScalar.eval, symEnv, Spec.u32Val]
    rw [truncateBitsComp_eq, u32Val_truncate]
  have hXor1 := eval_bitXor_u32Max (symEnv x) (.var 0 .i32 false) x hVar
  have hXor2 := eval_bitXor_u32Max (symEnv x) symXor1 (~~~x) hXor1
  rw [BitVec.not_not] at hXor2
  have hCast1 :
      symUsize.eval (symEnv x) = ⟨.isize, false, BitVec.ofNat 128 x.toNat⟩ := by
    unfold symUsize
    apply eval_cast_of_eq (symEnv x) .isize false _ hXor2
    rw [evalIntToIntCast_unsigned .i32 .isize false (BitVec.ofNat 128 x.toNat)]
    apply congrArg Except.ok
    apply congrArg Val.scalar
    apply congrArg (ScalarVal.mk .isize false)
    apply congrArg (BitVec.ofNat 128)
    rw [bv_toNat_ofNat, Nat.mod_eq_of_lt (lt_pow128_of_lt_pow32 x.isLt)]
    change (x.toNat % intWidthModulus .i32) % intWidthModulus .isize = x.toNat
    have h1 : x.toNat % intWidthModulus .i32 = x.toNat := Nat.mod_eq_of_lt x.isLt
    have h2 : x.toNat % intWidthModulus .isize = x.toNat :=
      Nat.mod_eq_of_lt (lt_pow64_of_lt_pow32 x.isLt)
    rw [h1, h2]
  unfold symBits
  apply eval_cast_of_eq (symEnv x) .i32 false _ hCast1
  rw [evalIntToIntCast_unsigned .isize .i32 false (BitVec.ofNat 128 x.toNat)]
  apply congrArg Except.ok
  apply congrArg Val.scalar
  apply congrArg (ScalarVal.mk .i32 false)
  apply congrArg (BitVec.ofNat 128)
  rw [bv_toNat_ofNat, Nat.mod_eq_of_lt (lt_pow128_of_lt_pow32 x.isLt)]
  change (x.toNat % intWidthModulus .isize) % intWidthModulus .i32 = x.toNat
  have h1 : x.toNat % intWidthModulus .isize = x.toNat :=
    Nat.mod_eq_of_lt (lt_pow64_of_lt_pow32 x.isLt)
  have h2 : x.toNat % intWidthModulus .i32 = x.toNat := Nat.mod_eq_of_lt x.isLt
  rw [h1, h2]

private theorem symCond_eval (x : BitVec 32) :
    symCond.eval (symEnv x) = (x.toNat == 0) := by
  dsimp only [symCond, SymBool.eval]
  have hZeroLt : (BitVec.ofNat 128 0).toNat < intWidthModulus .i32 := by
    rw [zero128_toNat]; rw [intWidthModulus, pow2_32]; decide
  have hZeroEval : symU32Zero.eval (symEnv x) = ⟨.i32, false, BitVec.ofNat 128 0⟩ := by
    dsimp only [symU32Zero, SymScalar.eval]
    rw [truncateBitsComp_eq, truncateBits_of_toNat_lt hZeroLt]
  rw [symBits_eval x, hZeroEval, evalBinOpComp_eq, (evalBinOp_cmp_eq .i32 false _ _).1]
  rw [decodeScalar_unsigned_of_lt (u32Val_bits_lt x), decodeScalar_unsigned_of_lt hZeroLt]
  rw [bv_toNat_ofNat, Nat.mod_eq_of_lt (lt_pow128_of_lt_pow32 x.isLt), zero128_toNat]
  cases h : (x.toNat == 0) with
  | true =>
      have hx : x.toNat = 0 := beq_iff_eq.mp h
      rw [hx]; rfl
  | false =>
      have hx : x.toNat ≠ 0 := beq_eq_false_iff_ne.mp h
      exact beq_eq_false_iff_ne.mpr (fun heq => hx (Int.ofNat.inj heq))

private theorem concU64Max_ret_eval (x : BitVec 32) :
    concU64Max.eval (symEnv x) = Spec.u64Val Spec.panicSentinel := by
  dsimp only [concU64Max, SymVal.eval, Spec.u64Val, Spec.panicSentinel]
  apply congrArg Val.scalar
  apply congrArg (ScalarVal.mk .i64 false)
  apply congrArg (BitVec.ofNat 128)
  rw [bv_toNat_ofNat, Nat.mod_eq_of_lt u64Max_lt_pow64]

private theorem symNonzeroRet_eval (x : BitVec 32) :
    (SymVal.scalar symNonzeroRet).eval (symEnv x) = Spec.u64Val (BitVec.ofNat 64 (~~~x).toNat) := by
  dsimp only [symNonzeroRet, SymVal.eval, Spec.u64Val]
  apply congrArg Val.scalar
  have hXor := eval_bitXor_u32Max (symEnv x) symBits x (symBits_eval x)
  apply eval_cast_of_eq (symEnv x) .i64 false _ hXor
  rw [evalIntToIntCast_unsigned .i32 .i64 false (BitVec.ofNat 128 (~~~x).toNat)]
  apply congrArg Except.ok
  apply congrArg Val.scalar
  apply congrArg (ScalarVal.mk .i64 false)
  apply congrArg (BitVec.ofNat 128)
  rw [bv_toNat_ofNat, Nat.mod_eq_of_lt (lt_pow128_of_lt_pow32 (~~~x).isLt)]
  change ((~~~x).toNat % intWidthModulus .i32) % intWidthModulus .i64 = (BitVec.ofNat 64 (~~~x).toNat).toNat
  have h1 : (~~~x).toNat % intWidthModulus .i32 = (~~~x).toNat := Nat.mod_eq_of_lt (~~~x).isLt
  have h2 : (~~~x).toNat % intWidthModulus .i64 = (~~~x).toNat :=
    Nat.mod_eq_of_lt (lt_pow64_of_lt_pow32 (~~~x).isLt)
  rw [h1, h2, bv_toNat_ofNat, Nat.mod_eq_of_lt (lt_pow64_of_lt_pow32 (~~~x).isLt)]

private theorem step_sMid_true (x : BitVec 32) (h : symCond.eval (symEnv x) = true) :
    evalStep (entryProgForBody Captured.program 0) 0 (sMid.toState (symEnv x)) =
      StepResult.step (sBb1.toState (symEnv x)) := by
  dsimp only [SymProg.toState, sMid, sBb1, slotsBeforeSwitch, slotsAfterSwitch,
    SymFrame.toFrame, FrameMeta.apply, SymState.toFrame, List.map, SymSlot.eval, Option.map, SymVal.eval]
  rw [h]
  rfl

private theorem step_sMid_false (x : BitVec 32) (h : symCond.eval (symEnv x) = false) :
    evalStep (entryProgForBody Captured.program 0) 0 (sMid.toState (symEnv x)) =
      StepResult.step (sBb2.toState (symEnv x)) := by
  dsimp only [SymProg.toState, sMid, sBb2, slotsBeforeSwitch, slotsAfterSwitch,
    SymFrame.toFrame, FrameMeta.apply, SymState.toFrame, List.map, SymSlot.eval, Option.map, SymVal.eval]
  rw [h]
  rfl

private theorem body0_zero_spec (x : BitVec 32) (hx : x.toNat = 0) :
    WellFormed (entryProgForBody Captured.program 0) (Spec.u32Query x) ∧
    Behavior (entryProgForBody Captured.program 0) (Spec.u32Query x)
      (Spec.u64Out Spec.panicSentinel) ∧
    ¬ Diverges (entryProgForBody Captured.program 0) (Spec.u32Query x) := by
  have hCond : symCond.eval (symEnv x) = true := by
    rw [symCond_eval, hx]; rfl
  have hExec :
      execProg (entryProgForBody Captured.program 0) (24 + (1 + 9)) (Spec.u32Query x)
        (fun o => o = Spec.u64Out Spec.panicSentinel) := by
    unfold execProg
    have hInit :
        initState (entryProgForBody Captured.program 0) (Spec.u32Query x) =
          .ok ((symProgEntry 0 Captured.body_0 [.scalar (.var 0 .i32 false)]).toState (symEnv x)) := by
      rw [symProgEntry_toState, symArg0_eval]
      exact initState_entryProgForBody (p := Captured.program) (defId := 0)
        (body := Captured.body_0) rfl (by decide) (valid_u32_arg x)
    rw [hInit]
    apply (symProgRunSteps_step_exec (p := entryProgForBody Captured.program 0)
      (onDone := fun o => o = Spec.u64Out Spec.panicSentinel)
      (onFault := fun _ => False) (symEnv x) runPrefix_ok).2 rfl
    dsimp only [execOutcomeState, execStepOutcome]
    rw [show 1 + 9 = Nat.succ 9 from rfl, execStepPred_succ_iff, step_sMid_true x hCond]
    have hPost := (symProgRunSteps_ret_exec (p := entryProgForBody Captured.program 0)
      (onFault := fun _ => False) (symEnv x) runBb1_ok).2 rfl
    rw [concU64Max_ret_eval x] at hPost
    exact hPost
  have hAll := spec_and_behavior_of_wp_eq (wpProg_of_execProg hExec)
  exact ⟨hAll.1, hAll.2.1, hAll.2.2.1⟩

private theorem body0_nonzero_spec (x : BitVec 32) (hx : x.toNat ≠ 0) :
    WellFormed (entryProgForBody Captured.program 0) (Spec.u32Query x) ∧
    Behavior (entryProgForBody Captured.program 0) (Spec.u32Query x)
      (Spec.u64Out (BitVec.ofNat 64 (~~~x).toNat)) ∧
    ¬ Diverges (entryProgForBody Captured.program 0) (Spec.u32Query x) := by
  have hCond : symCond.eval (symEnv x) = false := by
    rw [symCond_eval]
    exact beq_eq_false_iff_ne.mpr hx
  have hExec :
      execProg (entryProgForBody Captured.program 0) (24 + (1 + 18)) (Spec.u32Query x)
        (fun o => o = Spec.u64Out (BitVec.ofNat 64 (~~~x).toNat)) := by
    unfold execProg
    have hInit :
        initState (entryProgForBody Captured.program 0) (Spec.u32Query x) =
          .ok ((symProgEntry 0 Captured.body_0 [.scalar (.var 0 .i32 false)]).toState (symEnv x)) := by
      rw [symProgEntry_toState, symArg0_eval]
      exact initState_entryProgForBody (p := Captured.program) (defId := 0)
        (body := Captured.body_0) rfl (by decide) (valid_u32_arg x)
    rw [hInit]
    apply (symProgRunSteps_step_exec (p := entryProgForBody Captured.program 0)
      (onDone := fun o => o = Spec.u64Out (BitVec.ofNat 64 (~~~x).toNat))
      (onFault := fun _ => False) (symEnv x) runPrefix_ok).2 rfl
    dsimp only [execOutcomeState, execStepOutcome]
    rw [show 1 + 18 = Nat.succ 18 from rfl, execStepPred_succ_iff, step_sMid_false x hCond]
    have hPost := (symProgRunSteps_ret_exec (p := entryProgForBody Captured.program 0)
      (onFault := fun _ => False) (symEnv x) runBb2_ok).2 rfl
    rw [symNonzeroRet_eval x] at hPost
    exact hPost
  have hAll := spec_and_behavior_of_wp_eq (wpProg_of_execProg hExec)
  exact ⟨hAll.1, hAll.2.1, hAll.2.2.1⟩

private theorem property_holds : Spec.sparseSetIndexAlwaysBroken Captured.program := by
  refine ⟨?_, ?_⟩
  · have h0 : (BitVec.ofNat 32 0).toNat = 0 := by rw [bv_toNat_ofNat, Nat.zero_mod]
    have h := body0_zero_spec (BitVec.ofNat 32 0) h0
    exact ⟨h.2.1, h.2.2⟩
  · intro x hPos _
    have h := body0_nonzero_spec x (Nat.ne_of_gt hPos)
    exact ⟨h.2.1, h.2.2, not_ne_self_u32 x⟩

private theorem val_of_checkVal_u32 (v : Val)
    (h : checkVal v (.int .i32 false) = true) :
    ∃ x : BitVec 32, v = Spec.u32Val x := by
  unfold checkVal at h
  cases hty : v.ty? with
  | none => rw [hty] at h; cases h
  | some vt =>
      rw [hty] at h
      have hBeq : vt.beq (.int .i32 false) = true := h
      cases v with
      | scalar sv =>
          cases sv with
          | mk w s bits =>
              dsimp only [Val.ty?] at hty
              cases hwf : (ScalarVal.mk w s bits).wf with
              | false => rw [hwf] at hty; cases hty
              | true =>
                  rw [hwf] at hty
                  injection hty with hvt
                  subst hvt
                  cases w <;> cases s <;> try (cases hBeq)
                  have hTrunc : truncateBits .i32 bits = bits := of_decide_eq_true hwf
                  have hlt : bits.toNat < Nat.pow 2 32 := by
                    rw [← hTrunc, toNat_truncateBits]
                    exact Nat.mod_lt bits.toNat (Anneal.BitVec.nat_two_pow_pos 32)
                  refine ⟨BitVec.ofNat 32 bits.toNat, ?_⟩
                  unfold Spec.u32Val
                  apply congrArg Val.scalar
                  apply congrArg (ScalarVal.mk .i32 false)
                  apply Anneal.BitVec.eq_of_toNat_eq
                  rw [bv_toNat_ofNat, bv_toNat_ofNat,
                    Nat.mod_eq_of_lt hlt, Nat.mod_eq_of_lt (lt_pow128_of_lt_pow32 hlt)]
      | bool _ => dsimp only [Val.ty?] at hty; injection hty with hvt; subst hvt; cases hBeq
      | char _ => dsimp only [Val.ty?] at hty; injection hty with hvt; subst hvt; cases hBeq
      | ordering _ => dsimp only [Val.ty?] at hty; injection hty with hvt; subst hvt; cases hBeq
      | unit => dsimp only [Val.ty?] at hty; injection hty with hvt; subst hvt; cases hBeq
      | enumVal ety ev =>
          dsimp only [Val.ty?] at hty
          cases he : (enumAdmitted ety && ev.blt ety.discriminants.length) with
          | false => rw [he] at hty; cases hty
          | true => rw [he] at hty; injection hty with hvt; subst hvt; cases hBeq
      | tuple fields =>
          rcases Val.ty?_tuple_some hty with ⟨_, _, _, _, rfl⟩
          cases hBeq
      | _ => dsimp only [Val.ty?] at hty; cases hty

private theorem args_of_checkArgsMatch_u32 (args : List Val)
    (h : checkArgsMatch args [.int .i32 false] = true) :
    ∃ x : BitVec 32, args = [Spec.u32Val x] := by
  cases args with
  | nil => cases h
  | cons v rest =>
      cases rest with
      | nil =>
          change (checkVal v (.int .i32 false) && true) = true at h
          rw [Bool.and_true] at h
          rcases val_of_checkVal_u32 v h with ⟨x, rfl⟩
          exact ⟨x, rfl⟩
      | cons _ _ =>
          change (checkVal v (.int .i32 false) && false) = true at h
          rw [Bool.and_false] at h
          cases h

public theorem verify : Expected.claim := by
  refine ⟨rfl, rfl, rfl, rfl, rfl, rfl, ?_, property_holds⟩
  intro id body found
  cases id with
  | zero =>
      have same : Captured.program.bodies[0] = body := Option.some.inj found
      subst body
      refine ⟨found, rfl, ?_⟩
      intro args valid _
      rcases args_of_checkArgsMatch_u32 args valid with ⟨x, rfl⟩
      cases h : (x.toNat == 0) with
      | true => exact (body0_zero_spec x (beq_iff_eq.mp h)).1
      | false => exact (body0_nonzero_spec x (beq_eq_false_iff_ne.mp h)).1
  | succ id => cases found

end Proof
