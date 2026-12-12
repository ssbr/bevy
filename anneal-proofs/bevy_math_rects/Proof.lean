module
prelude
public import Expected
import Anneal.BitVec
import Anneal.MirWp
import Anneal.MirSymExec.V2

namespace Proof

open Trusted.MirAst Trusted.MirSemantics Anneal.MirWp Anneal.MirSymExec.V2

/-! ## Generic Pure Scalar/Tuple `SymTreeV2` Well-Formedness Discharger -/

private def isPureScalarIntTy : MirTy → Bool
  | .int _ _ => true
  | _ => false

private def isPureRetTy : MirTy → Bool
  | .int _ _ => true
  | .bool => true
  | .struct_ _ [t0, t1] => isPureScalarIntTy t0 && isPureScalarIntTy t1
  | _ => false

private noncomputable def scalarTyEq : MirTy → MirTy → Bool
  | .int w1 s1, .int w2 s2 => IntWidth.beq w1 w2 && (s1 == s2)
  | .bool, .bool => true
  | _, _ => false

private noncomputable def mirTyEq (t1 t2 : MirTy) : Bool :=
  match t1 with
  | .int w1 s1 =>
      match t2 with
      | .int w2 s2 => IntWidth.beq w1 w2 && (s1 == s2)
      | _ => false
  | .bool =>
      match t2 with
      | .bool => true
      | _ => false
  | .struct_ i1 fs1 =>
      match t2 with
      | .struct_ i2 fs2 =>
          match fs1, fs2 with
          | [a1, b1], [a2, b2] =>
              (i1.id == i2.id) && (i1.size == i2.size) && (i1.alignLog2 == i2.alignLog2) &&
              (i1.fieldOffsets == i2.fieldOffsets) && scalarTyEq a1 a2 && scalarTyEq b1 b2
          | _, _ => false
      | _ => false
  | _ => false

private noncomputable def isConstI32Two : SymValV2 → Bool
  | .conc (.scalar sv) =>
      IntWidth.beq sv.width .i32 && sv.signed && (sv.bits == BitVec.ofNat 128 2)
  | _ => false

private noncomputable def isConstI32Zero : SymValV2 → Bool
  | .conc (.scalar sv) =>
      IntWidth.beq sv.width .i32 && sv.signed && (sv.bits == BitVec.ofNat 128 0)
  | _ => false

private noncomputable def isConstI32Neg1 : SymValV2 → Bool
  | .conc (.scalar sv) =>
      IntWidth.beq sv.width .i32 && sv.signed && (sv.bits == BitVec.ofNat 128 4294967295)
  | _ => false

private noncomputable def pureValTy (argTys : List MirTy) : SymValV2 → Option MirTy
  | .arg i => Trusted.MirSemantics.getElem? argTys i
  | .conc (.scalar sv) => if sv.wf then some (.int sv.width sv.signed) else none
  | .conc (.bool _) => some .bool
  | .unOp .neg v =>
      match pureValTy argTys v with
      | some (.int w true) => some (.int w true)
      | _ => none
  | .binOp op l r =>
      match op with
      | .add | .sub =>
          match pureValTy argTys l with
          | some (.int w1 s1) =>
              match pureValTy argTys r with
              | some (.int w2 s2) =>
                  if IntWidth.beq w1 w2 && (s1 == s2) then some (.int w1 s1) else none
              | _ => none
          | _ => none
      | .eq | .ne | .lt | .le | .gt | .ge =>
          match pureValTy argTys l with
          | some (.int w1 s1) =>
              match pureValTy argTys r with
              | some (.int w2 s2) =>
                  if IntWidth.beq w1 w2 && (s1 == s2) then some .bool else none
              | _ => none
          | _ => none
      | .bitAnd =>
          match pureValTy argTys l with
          | some .bool =>
              match pureValTy argTys r with
              | some .bool => some .bool
              | _ => none
          | _ => none
      | .div =>
          if isConstI32Two r then
            match pureValTy argTys l with
            | some (.int .i32 true) => some (.int .i32 true)
            | _ => none
          else none
      | _ => none
  | .intCast (.int w s) v =>
      match pureValTy argTys v with
      | some (.int _ _) => some (.int w s)
      | _ => none
  | .structVal (.struct_ info [t0, t1]) [a0, a1] =>
      if isPureScalarIntTy t0 && isPureScalarIntTy t1 then
        match pureValTy argTys a0 with
        | some u0 =>
            match pureValTy argTys a1 with
            | some u1 =>
                if scalarTyEq u0 t0 && scalarTyEq u1 t1 then some (.struct_ info [t0, t1]) else none
            | none => none
        | none => none
      else none
  | _ => none

private noncomputable def isDiv2GuardFalse (argTys : List MirTy) : SymValV2 → Bool
  | .binOp .eq l r => isConstI32Two l && isConstI32Zero r
  | .binOp .bitAnd (.binOp .eq l r) rhs =>
      isConstI32Two l && isConstI32Neg1 r &&
        match pureValTy argTys rhs with
        | some .bool => true
        | _ => false
  | _ => false

private noncomputable def pureObsOk (argTys : List MirTy) : List SymObligationV2 → Bool
  | [] => true
  | .checkVal v ty :: rest =>
      match pureValTy argTys v with
      | some u => mirTyEq u ty && pureObsOk argTys rest
      | none => false
  | _ :: _ => false

private noncomputable def pureTreeOk (argTys : List MirTy) : SymTreeV2 → Bool
  | .ret retTy val obs .entry =>
      pureObsOk argTys obs &&
      isPureRetTy retTy &&
      match pureValTy argTys val with
      | some u => mirTyEq u retTy
      | none => false
  | .splitBool cond obs onF onT =>
      pureObsOk argTys obs &&
      (match pureValTy argTys cond with | some .bool => true | _ => false) &&
      pureTreeOk argTys onF &&
      pureTreeOk argTys onT
  | .assertGuard cond false obs next =>
      pureObsOk argTys obs &&
      isDiv2GuardFalse argTys cond &&
      pureTreeOk argTys next
  | _ => false

private theorem intWidth_eq_of_beq {w1 w2 : IntWidth} (h : IntWidth.beq w1 w2 = true) : w1 = w2 := by
  cases w1 <;> cases w2 <;> first | rfl | cases h

private theorem scalarTy_eq_of_eq {t1 t2 : MirTy} (h : scalarTyEq t1 t2 = true) : t1 = t2 := by
  cases t1 with
  | int w1 s1 =>
      cases t2 with
      | int w2 s2 =>
          dsimp only [scalarTyEq] at h
          rw [Bool.and_eq_true] at h
          have hw := intWidth_eq_of_beq h.1
          have hs := beq_iff_eq.mp h.2
          subst hw; subst hs; rfl
      | _ => cases h
  | bool =>
      cases t2 with
      | bool => rfl
      | _ => cases h
  | _ => cases h

private theorem mirTy_eq_of_mirTyEq {t1 t2 : MirTy} (h : mirTyEq t1 t2 = true) : t1 = t2 := by
  cases t1 with
  | int w1 s1 =>
      cases t2 with
      | int w2 s2 =>
          dsimp only [mirTyEq] at h
          rw [Bool.and_eq_true] at h
          have hw := intWidth_eq_of_beq h.1
          have hs := beq_iff_eq.mp h.2
          subst hw; subst hs; rfl
      | _ => cases h
  | bool =>
      cases t2 with
      | bool => rfl
      | _ => cases h
  | struct_ i1 fs1 =>
      cases t2 with
      | struct_ i2 fs2 =>
          cases fs1 with
          | nil => cases h
          | cons a1 r1 =>
              cases r1 with
              | nil => cases h
              | cons b1 r1' =>
                  cases r1' with
                  | cons _ _ => cases h
                  | nil =>
                      cases fs2 with
                      | nil => cases h
                      | cons a2 r2 =>
                          cases r2 with
                          | nil => cases h
                          | cons b2 r2' =>
                              cases r2' with
                              | cons _ _ => cases h
                              | nil =>
                                  dsimp only [mirTyEq] at h
                                  rw [Bool.and_eq_true, Bool.and_eq_true, Bool.and_eq_true,
                                    Bool.and_eq_true, Bool.and_eq_true] at h
                                  cases i1; cases i2
                                  have hid := beq_iff_eq.mp h.1.1.1.1.1
                                  have hsz := beq_iff_eq.mp h.1.1.1.1.2
                                  have hal := beq_iff_eq.mp h.1.1.1.2
                                  have hfo := beq_iff_eq.mp h.1.1.2
                                  have ha := scalarTy_eq_of_eq h.1.2
                                  have hb := scalarTy_eq_of_eq h.2
                                  subst hid; subst hsz; subst hal; subst hfo; subst ha; subst hb
                                  rfl
      | _ => cases h
  | _ => cases h

private theorem checkValV2_scalar_of_wf (sv : ScalarVal) (hwf : sv.wf = true) :
    checkValV2 (.scalar sv) (.int sv.width sv.signed) = true := by
  cases sv with
  | mk w s bits =>
      exact checkValV2_int_iff.mpr ⟨bits, rfl, of_decide_eq_true hwf⟩

private theorem checkArgsMatchV2_getElem? {args : List Val} {tys : List MirTy}
    (hMatch : checkArgsMatchV2 args tys = true) :
    ∀ {i : Nat} {t : MirTy}, Trusted.MirSemantics.getElem? tys i = some t →
      ∃ v, Trusted.MirSemantics.getElem? args i = some v ∧ checkValV2 v t = true := by
  induction args generalizing tys with
  | nil =>
      cases tys with
      | nil => intro i t ht; cases i <;> cases ht
      | cons _ _ => cases hMatch
  | cons v vs ih =>
      cases tys with
      | nil => cases hMatch
      | cons t ts =>
          change (checkValV2 v t && checkArgsMatchV2 vs ts) = true at hMatch
          rw [Bool.and_eq_true] at hMatch
          intro i ty hty
          cases i with
          | zero =>
              injection hty with heq; subst heq
              exact ⟨v, rfl, hMatch.1⟩
          | succ i' =>
              exact ih hMatch.2 hty

private theorem evalBinOp_div_i32_two (b : BitVec 128) :
    ∃ sv : ScalarVal,
      evalBinOp .div (.scalar ⟨.i32, true, b⟩) (.scalar ⟨.i32, true, BitVec.ofNat 128 2⟩) =
        .ok (.scalar sv) ∧ sv.width = .i32 ∧ sv.signed = true ∧ sv.wf = true := by
  have h128 : (2 : Nat) < Nat.pow 2 128 :=
    Nat.lt_of_lt_of_le (by decide : 2 < Nat.pow 2 2)
      (Anneal.BitVec.nat_pow_le_pow_right (by decide : 2 ≤ 128))
  have h31 : (2 : Nat) < Nat.pow 2 31 :=
    Nat.lt_of_lt_of_le (by decide : 2 < Nat.pow 2 2)
      (Anneal.BitVec.nat_pow_le_pow_right (by decide : 2 ≤ 31))
  have h2 : decodeScalar ⟨.i32, true, BitVec.ofNat 128 2⟩ = (2 : Int) := by
    have hlt : (BitVec.ofNat 128 2).toNat < intWidthHalfModulus .i32 := by
      change 2 % Nat.pow 2 128 < Nat.pow 2 31
      rw [Nat.mod_eq_of_lt h128]; exact h31
    rw [decodeScalar_signed_of_lt_half hlt]
    change Int.ofNat (2 % Nat.pow 2 128) = Int.ofNat 2
    rw [Nat.mod_eq_of_lt h128]
  refine ⟨⟨.i32, true, truncateBits .i32 (bvOfInt 128 (intTdiv (decodeScalar ⟨.i32, true, b⟩) 2))⟩,
    ?_, rfl, rfl, scalarWf_truncateBits .i32 true _⟩
  dsimp only [evalBinOp]
  rw [ite_bool_false (b := BinOp.div.isShift) rfl,
      ite_bool_false (b := !(IntWidth.beq .i32 .i32 && (true == true))) rfl]
  dsimp only [evalArithOp]
  rw [h2]
  have hDivZero : (true && ((2 : Int) == 0)) = false := rfl
  have hDivMin : (true && true &&
      ((decodeScalar ⟨.i32, true, b⟩ == signedMinInt .i32) && ((2 : Int) == Neg.neg 1))) = false := by
    change (true && true && ((decodeScalar ⟨.i32, true, b⟩ == signedMinInt .i32) && false)) = false
    rw [Bool.and_false, Bool.and_false]
  rw [ite_bool_false hDivZero, ite_bool_false hDivMin, truncateScalar_signed_eq]
  dsimp only
  rw [ite_bool_false (b := (_ && BinOp.div.isUnchecked)) (Bool.and_false _),
      ite_bool_false (b := BinOp.div.isOverflowing) rfl]

private theorem eval_isConstI32 {v : SymValV2} {k : Nat} (args : List Val) (base : MemoryState)
    (h : (match v with
          | .conc (.scalar sv) => IntWidth.beq sv.width .i32 && sv.signed && (sv.bits == BitVec.ofNat 128 k)
          | _ => false) = true) :
    v.evalFrom args base = some (.scalar ⟨.i32, true, BitVec.ofNat 128 k⟩) := by
  cases v with
  | conc val =>
      cases val with
      | scalar sv =>
          cases sv with
          | mk w s bits =>
              dsimp only at h
              rw [Bool.and_eq_true, Bool.and_eq_true] at h
              have hw := intWidth_eq_of_beq h.1.1
              have hs := h.1.2
              have hb := beq_iff_eq.mp h.2
              subst hw; subst hs; subst hb
              rfl
      | _ => cases h
  | _ => cases h

private theorem pureVal_eval (argTys : List MirTy) (args : List Val) (base : MemoryState)
    (hMatch : checkArgsMatchV2 args argTys = true) :
    (sv : SymValV2) → ∀ (ty : MirTy), pureValTy argTys sv = some ty →
      ∃ val, sv.evalFrom args base = some val ∧ checkValV2 val ty = true
  | .arg i, ty, hty => by
      let ⟨v, hv, hchk⟩ := checkArgsMatchV2_getElem? hMatch hty
      exact ⟨v, hv, hchk⟩
  | .conc val, ty, hty => by
      cases val with
      | scalar sc =>
          dsimp only [pureValTy] at hty
          cases hwf : sc.wf with
          | false => rw [hwf] at hty; cases hty
          | true =>
              rw [hwf] at hty; injection hty with ht; subst ht
              exact ⟨.scalar sc, rfl, checkValV2_scalar_of_wf sc hwf⟩
      | bool b =>
          dsimp only [pureValTy] at hty; injection hty with ht; subst ht
          exact ⟨.bool b, rfl, rfl⟩
      | _ => cases hty
  | .unOp op v, ty, hty => by
      cases op with
      | neg =>
          dsimp only [pureValTy] at hty
          cases hv : pureValTy argTys v with
          | none => rw [hv] at hty; cases hty
          | some tv =>
              rw [hv] at hty
              cases tv with
              | int w s =>
                  cases s with
                  | false => cases hty
                  | true =>
                      injection hty with ht; subst ht
                      let ⟨val, hval, hchk⟩ := pureVal_eval argTys args base hMatch v (.int w true) hv
                      let ⟨bits, hEq, _⟩ := checkValV2_int_iff.mp hchk
                      subst hEq
                      let ⟨res, lossy, hTr, hw, hs, hwf⟩ :=
                        truncateScalar_ok w true (Neg.neg (decodeScalar ⟨w, true, bits⟩))
                      refine ⟨.scalar res, ?_, ?_⟩
                      · change (match v.evalFrom args base with | some x => valUnOp? .neg x | none => none) = _
                        rw [hval]
                        dsimp only [valUnOp?, evalUnOp]
                        rw [ite_bool_true rfl, hTr]
                      · have hTy : MirTy.int w true = MirTy.int res.width res.signed := by rw [hw, hs]
                        rw [hTy]
                        exact checkValV2_scalar_of_wf res hwf
              | _ => cases hty
      | _ => cases hty
  | .binOp op l r, ty, hty => by
      cases op with
      | add =>
          dsimp only [pureValTy] at hty
          cases hl : pureValTy argTys l with
          | none => rw [hl] at hty; cases hty
          | some tl =>
              rw [hl] at hty
              cases tl with
              | int w1 s1 =>
                  cases hr : pureValTy argTys r with
                  | none => rw [hr] at hty; cases hty
                  | some tr =>
                      rw [hr] at hty
                      cases tr with
                      | int w2 s2 =>
                          dsimp only at hty
                          cases hEq : (IntWidth.beq w1 w2 && (s1 == s2)) with
                          | false => rw [hEq] at hty; cases hty
                          | true =>
                              rw [hEq] at hty; injection hty with ht; subst ht
                              rw [Bool.and_eq_true] at hEq
                              have hw := intWidth_eq_of_beq hEq.1
                              have hs := beq_iff_eq.mp hEq.2
                              subst hw; subst hs
                              let ⟨vl, hvl, hcl⟩ := pureVal_eval argTys args base hMatch l (.int w1 s1) hl
                              let ⟨vr, hvr, hcr⟩ := pureVal_eval argTys args base hMatch r (.int w1 s1) hr
                              let ⟨bl, hbl, _⟩ := checkValV2_int_iff.mp hcl
                              let ⟨br, hbr, _⟩ := checkValV2_int_iff.mp hcr
                              subst hbl; subst hbr
                              refine ⟨.scalar ⟨w1, s1, truncateBits w1 (bvOfInt 128 (decodeScalar ⟨w1, s1, bl⟩ + decodeScalar ⟨w1, s1, br⟩))⟩, ?_, ?_⟩
                              · change (match l.evalFrom args base with
                                  | none => none
                                  | some x => match r.evalFrom args base with
                                    | none => none | some y => valBinOp? .add x y) = _
                                rw [hvl, hvr]
                                dsimp only [valBinOp?]
                                rw [evalBinOp_add_eq w1 s1 bl br]
                              · exact checkValV2_scalar_of_wf _ (scalarWf_truncateBits w1 s1 _)
                      | _ => cases hty
              | _ => cases hty
      | sub =>
          dsimp only [pureValTy] at hty
          cases hl : pureValTy argTys l with
          | none => rw [hl] at hty; cases hty
          | some tl =>
              rw [hl] at hty
              cases tl with
              | int w1 s1 =>
                  cases hr : pureValTy argTys r with
                  | none => rw [hr] at hty; cases hty
                  | some tr =>
                      rw [hr] at hty
                      cases tr with
                      | int w2 s2 =>
                          dsimp only at hty
                          cases hEq : (IntWidth.beq w1 w2 && (s1 == s2)) with
                          | false => rw [hEq] at hty; cases hty
                          | true =>
                              rw [hEq] at hty; injection hty with ht; subst ht
                              rw [Bool.and_eq_true] at hEq
                              have hw := intWidth_eq_of_beq hEq.1
                              have hs := beq_iff_eq.mp hEq.2
                              subst hw; subst hs
                              let ⟨vl, hvl, hcl⟩ := pureVal_eval argTys args base hMatch l (.int w1 s1) hl
                              let ⟨vr, hvr, hcr⟩ := pureVal_eval argTys args base hMatch r (.int w1 s1) hr
                              let ⟨bl, hbl, _⟩ := checkValV2_int_iff.mp hcl
                              let ⟨br, hbr, _⟩ := checkValV2_int_iff.mp hcr
                              subst hbl; subst hbr
                              refine ⟨.scalar ⟨w1, s1, truncateBits w1 (bvOfInt 128 (decodeScalar ⟨w1, s1, bl⟩ - decodeScalar ⟨w1, s1, br⟩))⟩, ?_, ?_⟩
                              · change (match l.evalFrom args base with
                                  | none => none
                                  | some x => match r.evalFrom args base with
                                    | none => none | some y => valBinOp? .sub x y) = _
                                rw [hvl, hvr]
                                dsimp only [valBinOp?]
                                rw [evalBinOp_sub_eq w1 s1 bl br]
                              · exact checkValV2_scalar_of_wf _ (scalarWf_truncateBits w1 s1 _)
                      | _ => cases hty
              | _ => cases hty
      | div =>
          dsimp only [pureValTy] at hty
          cases h2 : isConstI32Two r with
          | false => rw [h2] at hty; cases hty
          | true =>
              rw [h2] at hty
              cases hl : pureValTy argTys l with
              | none => rw [hl] at hty; cases hty
              | some tl =>
                  rw [hl] at hty
                  cases tl with
                  | int w s =>
                      cases w with
                      | i32 =>
                          cases s with
                          | true =>
                              injection hty with ht; subst ht
                              let ⟨vl, hvl, hcl⟩ := pureVal_eval argTys args base hMatch l (.int .i32 true) hl
                              let ⟨bl, hbl, _⟩ := checkValV2_int_iff.mp hcl
                              subst hbl
                              have hvr := eval_isConstI32 (k := 2) args base h2
                              let ⟨res, hDiv, hw', hs', hwf⟩ := evalBinOp_div_i32_two bl
                              refine ⟨.scalar res, ?_, ?_⟩
                              · change (match l.evalFrom args base with
                                  | none => none
                                  | some x => match r.evalFrom args base with
                                    | none => none | some y => valBinOp? .div x y) = _
                                rw [hvl, hvr]
                                dsimp only [valBinOp?]
                                rw [hDiv]
                              · have hTy : MirTy.int .i32 true = MirTy.int res.width res.signed := by rw [hw', hs']
                                rw [hTy]
                                exact checkValV2_scalar_of_wf res hwf
                          | false => cases hty
                      | _ => cases hty
                  | _ => cases hty
      | bitAnd =>
          dsimp only [pureValTy] at hty
          cases hl : pureValTy argTys l with
          | none => rw [hl] at hty; cases hty
          | some tl =>
              rw [hl] at hty
              cases tl with
              | bool =>
                  cases hr : pureValTy argTys r with
                  | none => rw [hr] at hty; cases hty
                  | some tr =>
                      rw [hr] at hty
                      cases tr with
                      | bool =>
                          injection hty with ht; subst ht
                          let ⟨vl, hvl, hcl⟩ := pureVal_eval argTys args base hMatch l .bool hl
                          let ⟨vr, hvr, hcr⟩ := pureVal_eval argTys args base hMatch r .bool hr
                          let ⟨bl, hbl⟩ := checkValV2_bool_iff.mp hcl
                          let ⟨br, hbr⟩ := checkValV2_bool_iff.mp hcr
                          subst hbl; subst hbr
                          refine ⟨.bool (bl && br), ?_, rfl⟩
                          change (match l.evalFrom args base with
                            | none => none
                            | some x => match r.evalFrom args base with
                              | none => none | some y => valBinOp? .bitAnd x y) = _
                          rw [hvl, hvr]; rfl
                      | _ => cases hty
              | _ => cases hty
      | eq | ne | lt | le | gt | ge =>
          dsimp only [pureValTy] at hty
          cases hl : pureValTy argTys l with
          | none => rw [hl] at hty; cases hty
          | some tl =>
              rw [hl] at hty
              cases tl with
              | int w1 s1 =>
                  cases hr : pureValTy argTys r with
                  | none => rw [hr] at hty; cases hty
                  | some tr =>
                      rw [hr] at hty
                      cases tr with
                      | int w2 s2 =>
                          dsimp only at hty
                          cases hEq : (IntWidth.beq w1 w2 && (s1 == s2)) with
                          | false => rw [hEq] at hty; cases hty
                          | true =>
                              rw [hEq] at hty; injection hty with ht; subst ht
                              rw [Bool.and_eq_true] at hEq
                              have hw := intWidth_eq_of_beq hEq.1
                              have hs := beq_iff_eq.mp hEq.2
                              subst hw; subst hs
                              let ⟨vl, hvl, hcl⟩ := pureVal_eval argTys args base hMatch l (.int w1 s1) hl
                              let ⟨vr, hvr, hcr⟩ := pureVal_eval argTys args base hMatch r (.int w1 s1) hr
                              let ⟨bl, hbl, _⟩ := checkValV2_int_iff.mp hcl
                              let ⟨br, hbr, _⟩ := checkValV2_int_iff.mp hcr
                              subst hbl; subst hbr
                              have hCmp := evalBinOp_cmp_eq w1 s1 bl br
                              first
                              | (refine ⟨.bool (decodeScalar ⟨w1, s1, bl⟩ == decodeScalar ⟨w1, s1, br⟩), ?_, rfl⟩
                                 change (match l.evalFrom args base with
                                   | none => none | some x => match r.evalFrom args base with
                                     | none => none | some y => valBinOp? .eq x y) = _
                                 rw [hvl, hvr]; dsimp only [valBinOp?]; rw [hCmp.1])
                              | (refine ⟨.bool (decodeScalar ⟨w1, s1, bl⟩ != decodeScalar ⟨w1, s1, br⟩), ?_, rfl⟩
                                 change (match l.evalFrom args base with
                                   | none => none | some x => match r.evalFrom args base with
                                     | none => none | some y => valBinOp? .ne x y) = _
                                 rw [hvl, hvr]; dsimp only [valBinOp?]; rw [hCmp.2.1])
                              | (refine ⟨.bool (decide (decodeScalar ⟨w1, s1, bl⟩ < decodeScalar ⟨w1, s1, br⟩)), ?_, rfl⟩
                                 change (match l.evalFrom args base with
                                   | none => none | some x => match r.evalFrom args base with
                                     | none => none | some y => valBinOp? .lt x y) = _
                                 rw [hvl, hvr]; dsimp only [valBinOp?]; rw [hCmp.2.2.1])
                              | (refine ⟨.bool (decide (decodeScalar ⟨w1, s1, bl⟩ ≤ decodeScalar ⟨w1, s1, br⟩)), ?_, rfl⟩
                                 change (match l.evalFrom args base with
                                   | none => none | some x => match r.evalFrom args base with
                                     | none => none | some y => valBinOp? .le x y) = _
                                 rw [hvl, hvr]; dsimp only [valBinOp?]; rw [hCmp.2.2.2.1])
                              | (refine ⟨.bool (decide (decodeScalar ⟨w1, s1, bl⟩ > decodeScalar ⟨w1, s1, br⟩)), ?_, rfl⟩
                                 change (match l.evalFrom args base with
                                   | none => none | some x => match r.evalFrom args base with
                                     | none => none | some y => valBinOp? .gt x y) = _
                                 rw [hvl, hvr]; dsimp only [valBinOp?]; rw [hCmp.2.2.2.2.1])
                              | (refine ⟨.bool (decide (decodeScalar ⟨w1, s1, bl⟩ ≥ decodeScalar ⟨w1, s1, br⟩)), ?_, rfl⟩
                                 change (match l.evalFrom args base with
                                   | none => none | some x => match r.evalFrom args base with
                                     | none => none | some y => valBinOp? .ge x y) = _
                                 rw [hvl, hvr]; dsimp only [valBinOp?]; rw [hCmp.2.2.2.2.2])
                      | _ => cases hty
              | _ => cases hty
      | _ => cases hty
  | .intCast castTy v, ty, hty => by
      cases castTy with
      | int wDst sDst =>
          dsimp only [pureValTy] at hty
          cases hv : pureValTy argTys v with
          | none => rw [hv] at hty; cases hty
          | some tv =>
              rw [hv] at hty
              cases tv with
              | int wSrc sSrc =>
                  injection hty with ht; subst ht
                  let ⟨val, hval, hchk⟩ := pureVal_eval argTys args base hMatch v (.int wSrc sSrc) hv
                  let ⟨b, hb, _⟩ := checkValV2_int_iff.mp hchk
                  subst hb
                  have hCast : ∃ bits, evalIntToIntCast (.scalar ⟨wSrc, sSrc, b⟩) (.int wDst sDst) =
                      .ok (.scalar ⟨wDst, sDst, bits⟩) ∧ (ScalarVal.mk wDst sDst bits).wf = true := by
                    dsimp only [evalIntToIntCast, intLikeBits]
                    cases sSrc with
                    | false =>
                        exact ⟨_, rfl, scalarWf_truncateBits wDst sDst _⟩
                    | true =>
                        exact ⟨_, rfl, scalarWf_truncateBits wDst sDst _⟩
                  let ⟨bits, hc, hwf⟩ := hCast
                  refine ⟨.scalar ⟨wDst, sDst, bits⟩, ?_, checkValV2_scalar_of_wf _ hwf⟩
                  change (match v.evalFrom args base with
                    | some x => valIntCast? (.int wDst sDst) x | none => none) = _
                  rw [hval]; dsimp only [valIntCast?]; rw [hc]
              | _ => cases hty
      | _ => cases hty
  | .structVal stTy svs, ty, hty => by
      cases stTy with
      | struct_ info fs =>
          cases fs with
          | nil => cases hty
          | cons t0 r0 =>
              cases r0 with
              | nil => cases hty
              | cons t1 r1 =>
                  cases r1 with
                  | cons _ _ => cases hty
                  | nil =>
                      cases svs with
                      | nil => cases hty
                      | cons a0 s0 =>
                          cases s0 with
                          | nil => cases hty
                          | cons a1 s1 =>
                              cases s1 with
                              | cons _ _ => cases hty
                              | nil =>
                                  dsimp only [pureValTy] at hty
                                  cases hp : (isPureScalarIntTy t0 && isPureScalarIntTy t1) with
                                  | false => rw [hp] at hty; cases hty
                                  | true =>
                                      rw [hp] at hty
                                      cases h0 : pureValTy argTys a0 with
                                      | none => rw [h0] at hty; cases hty
                                      | some u0 =>
                                          rw [h0] at hty
                                          cases h1 : pureValTy argTys a1 with
                                          | none => rw [h1] at hty; cases hty
                                          | some u1 =>
                                              rw [h1] at hty
                                              dsimp only at hty
                                              cases heq : (scalarTyEq u0 t0 && scalarTyEq u1 t1) with
                                              | false => rw [heq] at hty; cases hty
                                              | true =>
                                                  rw [heq] at hty; injection hty with ht; subst ht
                                                  rw [Bool.and_eq_true] at heq
                                                  have hu0 := scalarTy_eq_of_eq heq.1
                                                  have hu1 := scalarTy_eq_of_eq heq.2
                                                  subst u0; subst u1
                                                  let ⟨v0, hv0, hc0⟩ := pureVal_eval argTys args base hMatch a0 t0 h0
                                                  let ⟨v1, hv1, hc1⟩ := pureVal_eval argTys args base hMatch a1 t1 h1
                                                  refine ⟨.tuple [v0, v1], ?_, ?_⟩
                                                  · rw [SymValV2.evalFrom_structVal]
                                                    dsimp only [evalSymValsV2From, List.foldr]
                                                    rw [hv0, hv1]
                                                  · apply checkValV2_struct_iff.mpr
                                                    refine ⟨[v0, v1], rfl, ?_⟩
                                                    change (checkValV2 v0 t0 && (checkValV2 v1 t1 && true)) = true
                                                    rw [hc0, hc1]; rfl
      | _ => cases hty
  | .boolNot _, _, hty => by cases hty
  | .projField _ _, _, hty => by cases hty
  | .projIndex _ _ _, _, hty => by cases hty
  | .intToBytes _ _ _ _, _, hty => by cases hty
  | .intFromBytes _ _ _ _, _, hty => by cases hty
  | .tuple _, _, hty => by cases hty
  | .array _, _, hty => by cases hty
  | .ptrAdd _ _ _ _, _, hty => by cases hty
  | .load _ _ _, _, hty => by cases hty
  | .ptrToPtr _ _ _, _, hty => by cases hty
  | .sliceLen _, _, hty => by cases hty
  | .sliceConstElemPtr _ _ _ _ _ _, _, hty => by cases hty
  | .sliceDynElemPtr _ _ _ _, _, hty => by cases hty
  | .discriminant _ _ _, _, hty => by cases hty

private theorem pureObs_hold (argTys : List MirTy) (args : List Val) (base : MemoryState)
    (hMatch : checkArgsMatchV2 args argTys = true) :
    ∀ obs, pureObsOk argTys obs = true → symObligationsHoldV2From args base obs
  | [], _ => trivial
  | o :: rest, h => by
      cases o with
      | checkVal v ty =>
          dsimp only [pureObsOk] at h
          cases hv : pureValTy argTys v with
          | none => rw [hv] at h; cases h
          | some u =>
              rw [hv] at h
              rw [Bool.and_eq_true] at h
              have hu := mirTy_eq_of_mirTyEq h.1
              subst hu
              exact ⟨pureVal_eval argTys args base hMatch v u hv, pureObs_hold argTys args base hMatch rest h.2⟩
      | _ => cases h

private theorem div2Guard_false_eval (argTys : List MirTy) (args : List Val) (base : MemoryState)
    (hMatch : checkArgsMatchV2 args argTys = true) {cond : SymValV2}
    (h : isDiv2GuardFalse argTys cond = true) :
    cond.evalFrom args base = some (.bool false) := by
  cases cond with
  | binOp op l r =>
      cases op with
      | eq =>
          dsimp only [isDiv2GuardFalse] at h
          rw [Bool.and_eq_true] at h
          have hl := eval_isConstI32 (k := 2) args base h.1
          have hr := eval_isConstI32 (k := 0) args base h.2
          change (match l.evalFrom args base with
            | none => none | some x => match r.evalFrom args base with
              | none => none | some y => valBinOp? .eq x y) = _
          rw [hl, hr]; rfl
      | bitAnd =>
          cases l with
          | binOp op2 l2 r2 =>
              cases op2 with
              | eq =>
                  dsimp only [isDiv2GuardFalse] at h
                  rw [Bool.and_eq_true, Bool.and_eq_true] at h
                  have hl2 := eval_isConstI32 (k := 2) args base h.1.1
                  have hr2 := eval_isConstI32 (k := 4294967295) args base h.1.2
                  cases hrt : pureValTy argTys r with
                  | none => rw [hrt] at h; cases h.2
                  | some tr =>
                      rw [hrt] at h
                      cases tr with
                      | bool =>
                          let ⟨vr, hvr, hcr⟩ := pureVal_eval argTys args base hMatch r .bool hrt
                          let ⟨br, hbr⟩ := checkValV2_bool_iff.mp hcr
                          subst hbr
                          have hEqFalse : (SymValV2.binOp .eq l2 r2).evalFrom args base = some (.bool false) := by
                            change (match l2.evalFrom args base with
                              | none => none | some x => match r2.evalFrom args base with
                                | none => none | some y => valBinOp? .eq x y) = _
                            rw [hl2, hr2]; rfl
                          change (match (SymValV2.binOp .eq l2 r2).evalFrom args base with
                            | none => none | some x => match r.evalFrom args base with
                              | none => none | some y => valBinOp? .bitAnd x y) = _
                          rw [hEqFalse, hvr]
                          cases br <;> rfl
                      | _ => cases h.2
              | _ => cases h
          | _ => cases h
      | _ => cases h
  | _ => cases h

private theorem pureRet_refs_and_spans (mem : MemoryState) {retTy : MirTy} {val : Val}
    (hPure : isPureRetTy retTy = true) (hChk : checkValV2 val retTy = true) :
    refsValidInMem mem retTy val = true ∧
    spansPairwiseDisjoint (valueAccessSpans mem retTy val) = true := by
  cases retTy with
  | int w s =>
      let ⟨_, hEq, _⟩ := checkValV2_int_iff.mp hChk
      subst hEq
      exact ⟨rfl, rfl⟩
  | bool =>
      let ⟨_, hEq⟩ := checkValV2_bool_iff.mp hChk
      subst hEq
      exact ⟨rfl, rfl⟩
  | struct_ info fs =>
      cases fs with
      | nil => cases hPure
      | cons t0 r0 =>
          cases r0 with
          | nil => cases hPure
          | cons t1 r1 =>
              cases r1 with
              | cons _ _ => cases hPure
              | nil =>
                  dsimp only [isPureRetTy] at hPure
                  rw [Bool.and_eq_true] at hPure
                  cases t0 with
                  | int w0 s0 =>
                      cases t1 with
                      | int w1 s1 =>
                          let ⟨vs, hEq, hL⟩ := checkValV2_struct_iff.mp hChk
                          subst hEq
                          cases vs with
                          | nil => cases hL
                          | cons v0 vr =>
                              cases vr with
                              | nil =>
                                  change (checkValV2 v0 (.int w0 s0) && false) = true at hL
                                  rw [Bool.and_false] at hL; cases hL
                              | cons v1 vr' =>
                                  cases vr' with
                                  | cons _ _ =>
                                      change (checkValV2 v0 (.int w0 s0) && (checkValV2 v1 (.int w1 s1) && false)) = true at hL
                                      rw [Bool.and_false, Bool.and_false] at hL; cases hL
                                  | nil =>
                                      change (checkValV2 v0 (.int w0 s0) && (checkValV2 v1 (.int w1 s1) && true)) = true at hL
                                      rw [Bool.and_eq_true, Bool.and_eq_true] at hL
                                      let ⟨_, hv0, _⟩ := checkValV2_int_iff.mp hL.1
                                      let ⟨_, hv1, _⟩ := checkValV2_int_iff.mp hL.2.1
                                      subst hv0; subst hv1
                                      exact ⟨rfl, rfl⟩
                      | _ => cases hPure.2
                  | _ => cases hPure.1
  | _ => cases hPure

private theorem pureTree_holds {p : Program} {q : Query} {argTys : List MirTy}
    (hMatch : checkArgsMatchV2 q.args argTys = true) :
    ∀ tree, pureTreeOk argTys tree = true →
      SymTreeHoldsV2 p q (fun _ => True)
        (fun _ _ _ => False) (fun _ _ _ _ _ _ => False) tree
  | .ret retTy val obs mem, h => by
      cases mem with
      | entry =>
          dsimp only [pureTreeOk] at h
          rw [Bool.and_eq_true, Bool.and_eq_true] at h
          cases hv : pureValTy argTys val with
          | none => rw [hv] at h; cases h.2
          | some u =>
              rw [hv] at h
              have hu := mirTy_eq_of_mirTyEq h.2
              subst hu
              let ⟨rv, hrv, hchk⟩ :=
                pureVal_eval argTys q.args (entryMemoryWithCaller q.callerMem) hMatch val u hv
              let ⟨hrvMem, hsp⟩ :=
                pureRet_refs_and_spans (entryMemoryWithCaller q.callerMem) h.1.2 hchk
              exact ⟨pureObs_hold argTys q.args (entryMemoryWithCaller q.callerMem) hMatch obs h.1.1,
                entryMemoryWithCaller q.callerMem, rv, rfl, hrv, hrvMem, hsp, trivial⟩
      | store _ _ _ _ => cases h
  | .splitBool cond obs onF onT, h => by
      dsimp only [pureTreeOk] at h
      rw [Bool.and_eq_true, Bool.and_eq_true, Bool.and_eq_true] at h
      cases hc : pureValTy argTys cond with
      | none => rw [hc] at h; cases h.1.1.2
      | some tc =>
          rw [hc] at h
          cases tc with
          | bool =>
              let ⟨cv, hcv, hcc⟩ :=
                pureVal_eval argTys q.args (entryMemoryWithCaller q.callerMem) hMatch cond .bool hc
              let ⟨b, hb⟩ := checkValV2_bool_iff.mp hcc
              subst hb
              exact ⟨pureObs_hold argTys q.args (entryMemoryWithCaller q.callerMem) hMatch obs h.1.1.1,
                b, hcv,
                fun _ => pureTree_holds (p := p) hMatch onF h.1.2,
                fun _ => pureTree_holds (p := p) hMatch onT h.2⟩
          | _ => cases h.1.1.2
  | .assertGuard cond expected obs next, h => by
      cases expected with
      | true => cases h
      | false =>
          dsimp only [pureTreeOk] at h
          rw [Bool.and_eq_true, Bool.and_eq_true] at h
          exact ⟨pureObs_hold argTys q.args (entryMemoryWithCaller q.callerMem) hMatch obs h.1.1,
            div2Guard_false_eval argTys q.args (entryMemoryWithCaller q.callerMem) hMatch h.1.2,
            pureTree_holds (p := p) hMatch next h.2⟩
  | .splitInt _ _ _ _ _, h => by cases h
  | .cutBlock _ _ _, h => by cases h
  | .cutCall _ _ _ _ _ _, h => by cases h

private theorem list_getElem?_of_lt {α : Type} :
    ∀ (xs : List α) (k : Nat), k < xs.length →
      ∃ x, Trusted.MirSemantics.getElem? xs k = some x
  | [], _, hk => False.elim (Nat.not_lt_zero _ hk)
  | x :: _, 0, _ => ⟨x, rfl⟩
  | _ :: xs, k + 1, hk => list_getElem?_of_lt xs k (Nat.lt_of_succ_lt_succ hk)

private theorem body_wf_of_pureTree {defId : DefId} {body : Body} {fuel : Nat}
    {tree : SymTreeV2}
    (hBody : Trusted.MirSemantics.getElem? Captured.program.bodies defId = some body)
    (hAdm : BodyStaticAdmittedV2 Captured.program body = true)
    (hNoRaw : tyListHasRawPtrV2 ((body.locals.drop 1).take body.argumentCount) = false)
    (hLen : ((body.locals.drop 1).take body.argumentCount).length = body.argumentCount)
    (hExec : symExecTreeV2 body {} fuel (initSymFrameV2 defId body) [] = .ok tree)
    (hPure : pureTreeOk ((body.locals.drop 1).take body.argumentCount) tree = true) :
    ∀ q : Query, ValidEntryArgsV2 body q →
      WellFormedV2 (entryProgForBody Captured.program defId) q := by
  intro q hValid
  have hMatch := hValid.2.1
  have hArgLen : ∀ k, k < body.argumentCount →
      ∃ v, Trusted.MirSemantics.getElem? q.args k = some v := by
    intro k hk
    rw [← hLen] at hk
    let ⟨t, ht⟩ := list_getElem?_of_lt _ k hk
    let ⟨v, hv, _⟩ := checkArgsMatchV2_getElem? hMatch ht
    exact ⟨v, hv⟩
  let ctx : BodyCtx := ⟨Captured.program, defId, body⟩
  have hInit := ctx.initStateV2_ok_frameV2 hBody hAdm hValid hNoRaw
  have hConc := initSymFrameV2_concretize (defId := defId) (cm := q.callerMem) hArgLen
  have hWf := initSymFrameV2_locals_wf defId body
  have hHolds := pureTree_holds (p := entryProgForBody Captured.program defId) (q := q) hMatch tree hPure
  have hRuns := symExecTreeV2_sound hValid.1
    (fun _ _ _ h => False.elim h) (fun _ _ _ _ _ _ h => False.elim h)
    hBody rfl hWf hConc hExec hHolds
  let ⟨_, hExecProg⟩ := execProgV2_of_runsV2 hInit hRuns
  exact (wellFormed_and_spec_of_execV2_base (entryProgForBody Captured.program defId) q _
    (fun _ => True) hExecProg).1.1

/-! ## Concrete Bug Witness Executions (All 4 Bugs Kernel-Checked) -/

private abbrev TotalResult (defId : DefId) (q : Query) (expected : TerminalOut) : Prop :=
  WellFormedV2 (entryProgForBody Captured.program defId) q ∧
  BehaviorV2 (entryProgForBody Captured.program defId) q expected ∧
  ¬ DivergesV2 (entryProgForBody Captured.program defId) q

private theorem exec_to_total {defId : DefId} {fuel : Nat} {q : Query} {expected : TerminalOut}
    (hExec : execProgV2 (entryProgForBody Captured.program defId) fuel q (fun out => out = expected)) :
    TotalResult defId q expected := by
  have ⟨post, terminates, _, returned, result⟩ :=
    wellFormed_and_spec_of_execV2_base (entryProgForBody Captured.program defId)
      q fuel (fun out => out = expected) hExec
  exact ⟨post.1, result ▸ returned, terminates⟩

private theorem bug1_total : TotalResult 0 Spec.qUrectInflateMin Spec.outUrectInflateMinBug :=
  exec_to_total (fuel := 120) rfl

private theorem bug2a_inflate_total : TotalResult 0 Spec.qUrectInflateCollapse Spec.outUrectInflateCollapseBug :=
  exec_to_total (fuel := 120) rfl

private theorem bug2a_union_bad_total : TotalResult 1 Spec.qUrectUnionWithCollapsed Spec.outUrectUnionCorrupted :=
  exec_to_total (fuel := 60) rfl

private theorem bug2a_union_empty_total : TotalResult 1 Spec.qUrectUnionWithRealEmpty Spec.outUrectUnionPreserved :=
  exec_to_total (fuel := 60) rfl

private theorem bug2b_inflate_total : TotalResult 2 Spec.qIrectInflateCollapse Spec.outIrectInflateCollapseBug :=
  exec_to_total (fuel := 60) rfl

private theorem bug3_neg1_total : TotalResult 3 Spec.qIrectFromCenterNeg1 (Spec.boolOut true) :=
  exec_to_total (fuel := 60) rfl

private theorem bug3_neg2_total : TotalResult 3 Spec.qIrectFromCenterNeg2 (Spec.boolOut false) :=
  exec_to_total (fuel := 60) rfl

private theorem bug4a_center_neg_total : TotalResult 4 Spec.qIrectCenterNegOdd Spec.outIrectCenterNegOddBug :=
  exec_to_total (fuel := 40) rfl

private theorem bug4b_center_overflow_total : TotalResult 4 Spec.qIrectCenterOverflow Spec.outIrectCenterOverflowBug :=
  exec_to_total (fuel := 40) rfl

private theorem property_holds : Spec.rectBugWitnesses Captured.program :=
  ⟨ ⟨bug1_total.2.1, bug1_total.2.2⟩,
    ⟨bug2a_inflate_total.2.1, bug2a_union_bad_total.2.1, bug2a_union_empty_total.2.1⟩,
    bug2b_inflate_total.2.1,
    ⟨bug3_neg1_total.2.1, bug3_neg2_total.2.1⟩,
    ⟨bug4a_center_neg_total.2.1, bug4b_center_overflow_total.2.1⟩ ⟩

private theorem body_wf_helper {defId : DefId} {body : Body} {fuel : Nat}
    (hBody : Trusted.MirSemantics.getElem? Captured.program.bodies defId = some body)
    (hAdm : BodyStaticAdmittedV2 Captured.program body = true)
    (hNoRaw : tyListHasRawPtrV2 ((body.locals.drop 1).take body.argumentCount) = false)
    (hLen : ((body.locals.drop 1).take body.argumentCount).length = body.argumentCount)
    (hOk : (match symExecTreeV2 body {} fuel (initSymFrameV2 defId body) [] with
            | .ok tree => pureTreeOk ((body.locals.drop 1).take body.argumentCount) tree
            | .error _ => false) = true) :
    ∀ q : Query, ValidEntryArgsV2 body q →
      WellFormedV2 (entryProgForBody Captured.program defId) q := by
  cases hExec : symExecTreeV2 body {} fuel (initSymFrameV2 defId body) [] with
  | error _ => rw [hExec] at hOk; cases hOk
  | ok tree =>
      rw [hExec] at hOk
      exact body_wf_of_pureTree hBody hAdm hNoRaw hLen hExec hOk

public theorem verify : Expected.claim := by
  refine ⟨rfl, rfl, rfl, rfl, rfl, rfl, ?_, property_holds⟩
  intro id body found
  match id with
  | 0 =>
      have same : Captured.program.bodies[0] = body := Option.some.inj found
      subst body
      refine ⟨found, rfl, fun q hValid _ => body_wf_helper (defId := 0) (fuel := 200) found rfl rfl rfl rfl q hValid⟩
  | 1 =>
      have same : Captured.program.bodies[1] = body := Option.some.inj found
      subst body
      refine ⟨found, rfl, fun q hValid _ => body_wf_helper (defId := 1) (fuel := 120) found rfl rfl rfl rfl q hValid⟩
  | 2 =>
      have same : Captured.program.bodies[2] = body := Option.some.inj found
      subst body
      refine ⟨found, rfl, fun q hValid _ => body_wf_helper (defId := 2) (fuel := 120) found rfl rfl rfl rfl q hValid⟩
  | 3 =>
      have same : Captured.program.bodies[3] = body := Option.some.inj found
      subst body
      refine ⟨found, rfl, fun q hValid _ => body_wf_helper (defId := 3) (fuel := 120) found rfl rfl rfl rfl q hValid⟩
  | 4 =>
      have same : Captured.program.bodies[4] = body := Option.some.inj found
      subst body
      refine ⟨found, rfl, fun q hValid _ => body_wf_helper (defId := 4) (fuel := 120) found rfl rfl rfl rfl q hValid⟩
  | _ + 5 => cases found

end Proof
