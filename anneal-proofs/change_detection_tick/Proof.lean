module
prelude
public import Expected
import Init.Data.BitVec.Lemmas
import Init.Data.Int.Order
import Init.Omega
import Anneal.BitVec
import Anneal.MirWp
import Anneal.MirTotal.Ops
import Anneal.MirSymExec
import Anneal.MirSymExecCall

namespace Proof

open Trusted.MirAst Trusted.MirSemantics Anneal.Framework.StepWp Anneal.MirWp Anneal.MirTotal Anneal.MirSymExec Anneal.MirSymExecCall

/-! ## Arithmetic & BitVec Helpers -/

private theorem pow2_8 : Nat.pow 2 8 = 256 := rfl
private theorem pow2_16 : Nat.pow 2 16 = 65536 := by
  change (2 : Nat) ^ (8 + 8) = 65536
  rw [Nat.pow_add]
private theorem pow2_32 : Nat.pow 2 32 = 4294967296 := by
  change (2 : Nat) ^ (16 + 16) = 4294967296
  rw [Nat.pow_add]
private theorem pow2_31 : Nat.pow 2 31 = 2147483648 := by
  rw [show Nat.pow 2 31 = Nat.pow 2 16 * Nat.pow 2 15 from Nat.pow_add 2 16 15, pow2_16]

private theorem bv_toNat_ofNat (w k : Nat) : (BitVec.ofNat w k).toNat = k % Nat.pow 2 w := rfl

private theorem pow32_le_pow128 : Nat.pow 2 32 ≤ Nat.pow 2 128 :=
  Anneal.BitVec.nat_pow_le_pow_right (by decide : 32 ≤ 128)

private theorem lt_pow128_of_lt_pow32 {n : Nat} (h : n < Nat.pow 2 32) : n < Nat.pow 2 128 :=
  Nat.lt_of_lt_of_le h pow32_le_pow128

private theorem maxChangeAge_lt_pow32 : Spec.maxChangeAge < Nat.pow 2 32 := by
  rw [Spec.maxChangeAge, pow2_32]; decide

private theorem maxSummaryAge_lt_pow32 : Spec.maxSummaryAge < Nat.pow 2 32 := by
  rw [Spec.maxSummaryAge, pow2_32]; decide

private theorem one_lt_pow32 : (1 : Nat) < Nat.pow 2 32 := by
  rw [pow2_32]; decide

private theorem zero_lt_pow32 : (0 : Nat) < Nat.pow 2 32 := by
  rw [pow2_32]; decide

private theorem zero_lt_half32 : (0 : Nat) < intWidthHalfModulus .i32 := by
  change 0 < Nat.pow 2 31; rw [pow2_31]; decide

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
  rw [u32Scalar_wf x]; rfl

private theorem u32Lit_toNat {k : Nat} (hk : k < Nat.pow 2 32) :
    (BitVec.ofNat 128 k).toNat = k := by
  rw [bv_toNat_ofNat, Nat.mod_eq_of_lt (lt_pow128_of_lt_pow32 hk)]

private theorem u32Lit_lt_mod {k : Nat} (hk : k < Nat.pow 2 32) :
    (BitVec.ofNat 128 k).toNat < intWidthModulus .i32 := by
  rw [u32Lit_toNat hk]; exact hk

/-! ## Self-Contained Profile v1 Branching Symbolic Tree (Zero `List.foldr`) -/

private inductive MySymTree where
  | ret (val : SymVal)
  | splitBool (bv0 : BitVec 128) (cond : SymBool) (onFalse onTrue : MySymTree)

private def treeZeroBranches : MySymTree → Prop
  | .ret _ => True
  | .splitBool bv0 _ onF onT =>
      bv0 = BitVec.ofNat 128 0 ∧ treeZeroBranches onF ∧ treeZeroBranches onT

private noncomputable def symStepBoolSwitch (p : Program) (s : SymProg) :
    Option (BitVec 128 × SymBool × SymProg × SymProg) :=
  match s.frames with
  | [f] =>
      match f.hdr.sysrootOp? with
      | some _ => none
      | none =>
          match Trusted.MirSemantics.getElem? p.bodies f.hdr.defId with
          | some body =>
              match Trusted.MirSemantics.getElem? body.basicBlocks f.core.block with
              | some bb =>
                  if Nat.beq f.core.stmt bb.statements.length then
                    match bb.terminator with
                    | .switchInt (.move ⟨lid, []⟩) (.mk [(bv0, onF)] onT) =>
                        match Trusted.MirSemantics.getElem? f.core.slots lid with
                        | some (.immediate (some (.bool c))) =>
                            match Trusted.MirSemantics.getElem? body.locals lid with
                            | some .bool =>
                                match Trusted.MirSemantics.setElem? f.core.slots lid (.immediate none) with
                                | some slots' =>
                                    some (bv0, c,
                                      { frames := [{ core := { block := onF, stmt := 0, slots := slots' }, hdr := f.hdr }], conds := s.conds },
                                      { frames := [{ core := { block := onT, stmt := 0, slots := slots' }, hdr := f.hdr }], conds := s.conds })
                                | none => none
                            | _ => none
                        | _ => none
                    | _ => none
                  else none
              | none => none
          | none => none
  | _ => none

private noncomputable def buildMySymTree (p : Program) : Nat → SymProg → Option MySymTree
  | 0, _ => none
  | fuel + 1, s =>
      match forceSymProg s some with
      | none => none
      | some s =>
          match symProgStep p s with
          | .ret v [] => some (.ret v)
          | .ret _ (_ :: _) => none
          | .step s' =>
              match s'.conds with
              | [] => buildMySymTree p fuel s'
              | _ :: _ => none
          | .stuck =>
              match symStepBoolSwitch p s with
              | some (bv0, c, sF, sT) =>
                  match buildMySymTree p fuel sF with
                  | some tF =>
                      match buildMySymTree p fuel sT with
                      | some tT => some (.splitBool bv0 c tF tT)
                      | none => none
                  | none => none
              | none => none

private noncomputable def evalMySymTree (env : SymEnv) : MySymTree → Val
  | .ret v => v.eval env
  | .splitBool _ c onF onT =>
      if c.eval env then evalMySymTree env onT else evalMySymTree env onF

private theorem getElem?_length_none {α : Type} :
    ∀ (xs : List α), Trusted.MirSemantics.getElem? xs xs.length = none
  | [] => rfl
  | _ :: xs => getElem?_length_none xs

private theorem getElem?_map {α β : Type} (f : α → β) :
    ∀ (xs : List α) (i : Nat),
      Trusted.MirSemantics.getElem? (xs.map f) i = (Trusted.MirSemantics.getElem? xs i).map f
  | [], 0 => rfl
  | [], _ + 1 => rfl
  | _ :: _, 0 => rfl
  | _ :: xs, i + 1 => getElem?_map f xs i

private theorem setElem?_map {α β : Type} (f : α → β) :
    ∀ (xs : List α) (i : Nat) (v : α),
      Trusted.MirSemantics.setElem? (xs.map f) i (f v) =
        (Trusted.MirSemantics.setElem? xs i v).map (List.map f)
  | [], 0, _ => rfl
  | [], _ + 1, _ => rfl
  | _ :: _, 0, _ => rfl
  | x :: xs, i + 1, v => by
      dsimp only [List.map, Trusted.MirSemantics.setElem?]
      rw [setElem?_map f xs i v]
      cases Trusted.MirSemantics.setElem? xs i v <;> rfl

private theorem symStepBoolSwitch_sound {p : Program} {s sF sT : SymProg} {bv0 : BitVec 128} {c : SymBool}
    (hSw : symStepBoolSwitch p s = some (bv0, c, sF, sT))
    (hBv0 : bv0 = BitVec.ofNat 128 0) (env : SymEnv) :
    sF.conds = s.conds ∧ sT.conds = s.conds ∧
    evalStep p 0 (s.toState env) =
      if c.eval env then StepResult.step (sT.toState env)
      else StepResult.step (sF.toState env) := by
  unfold symStepBoolSwitch at hSw
  cases hFr : s.frames with
  | nil => rw [hFr] at hSw; cases hSw
  | cons f rest =>
      cases rest with
      | cons _ _ => rw [hFr] at hSw; cases hSw
      | nil =>
          rw [hFr] at hSw; dsimp only at hSw
          cases hSys : f.hdr.sysrootOp? with
          | some _ => rw [hSys] at hSw; cases hSw
          | none =>
              rw [hSys] at hSw; dsimp only at hSw
              cases hBody : Trusted.MirSemantics.getElem? p.bodies f.hdr.defId with
              | none => rw [hBody] at hSw; cases hSw
              | some body =>
                  rw [hBody] at hSw; dsimp only at hSw
                  cases hBb : Trusted.MirSemantics.getElem? body.basicBlocks f.core.block with
                  | none => rw [hBb] at hSw; cases hSw
                  | some bb =>
                      rw [hBb] at hSw; dsimp only at hSw
                      cases hStmt : Nat.beq f.core.stmt bb.statements.length with
                      | false => rw [hStmt] at hSw; cases hSw
                      | true =>
                          rw [ite_bool_true hStmt] at hSw
                          have hStmtEq : f.core.stmt = bb.statements.length := Nat.eq_of_beq_eq_true hStmt
                          cases hTerm : bb.terminator with
                          | switchInt discr targets =>
                              rw [hTerm] at hSw
                              cases discr with
                              | move pl =>
                                  cases pl with
                                  | mk lid proj =>
                                      cases proj with
                                      | cons _ _ => cases hSw
                                      | nil =>
                                          cases targets with
                                          | mk branches onT =>
                                              cases branches with
                                              | nil => cases hSw
                                              | cons br restBr =>
                                                  cases restBr with
                                                  | cons _ _ => cases hSw
                                                  | nil =>
                                                      cases br with
                                                      | mk bv0' onF =>
                                                          dsimp only at hSw
                                                          cases hSlot : Trusted.MirSemantics.getElem? f.core.slots lid with
                                                          | none => rw [hSlot] at hSw; cases hSw
                                                          | some sl =>
                                                              rw [hSlot] at hSw
                                                              cases sl with
                                                              | immediate ov =>
                                                                  cases ov with
                                                                  | none => cases hSw
                                                                  | some sv =>
                                                                      cases sv with
                                                                      | bool c' =>
                                                                          cases hLoc : Trusted.MirSemantics.getElem? body.locals lid with
                                                                          | none => rw [hLoc] at hSw; cases hSw
                                                                          | some lty =>
                                                                              rw [hLoc] at hSw; dsimp only at hSw
                                                                              cases lty with
                                                                              | bool =>
                                                                                  cases hSet : Trusted.MirSemantics.setElem? f.core.slots lid (.immediate none) with
                                                                                  | none => rw [hSet] at hSw; cases hSw
                                                                                  | some slots' =>
                                                                                      rw [hSet] at hSw; dsimp only at hSw
                                                                                      injection hSw with hEq
                                                                                      injection hEq with hbvEq hRest1
                                                                                      injection hRest1 with hcEq hRest2
                                                                                      injection hRest2 with hFEq hTEq
                                                                                      subst hbvEq; subst hcEq; subst hFEq; subst hTEq; subst hBv0
                                                                                      refine ⟨rfl, rfl, ?_⟩
                                                                                      have hSetMap :
                                                                                          Trusted.MirSemantics.setElem? (f.core.slots.map (SymSlot.eval env)) lid (.immediate none) =
                                                                                            some (slots'.map (SymSlot.eval env)) := by
                                                                                        have := setElem?_map (SymSlot.eval env) f.core.slots lid (.immediate none)
                                                                                        rw [hSet] at this
                                                                                        exact this
                                                                                      have hGetMap :
                                                                                          Trusted.MirSemantics.getElem? (f.core.slots.map (SymSlot.eval env)) lid =
                                                                                            some (.immediate (some (.bool (c'.eval env)))) := by
                                                                                        rw [getElem?_map, hSlot]; rfl
                                                                                      dsimp only [SymProg.toState]
                                                                                      rw [hFr]
                                                                                      dsimp only [List.map, evalStep, activeFrameBody, SymFrame.toFrame, FrameMeta.apply, SymState.toFrame]
                                                                                      rw [hSys, hBody]
                                                                                      dsimp only
                                                                                      rw [hBb]
                                                                                      dsimp only
                                                                                      rw [hStmtEq, getElem?_length_none]
                                                                                      dsimp only
                                                                                      rw [Nat.beq_refl]
                                                                                      dsimp only [attachCallers, evalTerminator]
                                                                                      rw [hTerm]
                                                                                      dsimp only [evalPrimitiveOperand, evalOperandToSlot]
                                                                                      rw [hLoc, hGetMap]
                                                                                      dsimp only [liveUninitSlot, List.isEmpty, isPrimitiveReadableTy]
                                                                                      rw [hSetMap]
                                                                                      dsimp only [evalBoolSwitchBranches, jumpToBlock]
                                                                                      cases hc : c'.eval env <;> rfl
                                                                              | _ => cases hSw
                                                                      | _ => cases hSw
                                                              | _ => cases hSw
                              | _ => cases hSw
                          | _ => rw [hTerm] at hSw; cases hSw

private theorem buildMySymTree_sound {p : Program} :
    ∀ {fuel : Nat} {s : SymProg} {t : MySymTree},
      buildMySymTree p fuel s = some t →
      treeZeroBranches t →
      ∀ (env : SymEnv),
        s.conds = [] →
        ∃ k : Nat,
          execOutcomeState p (fun o => o = .returned ⟨evalMySymTree env t, ⟨[]⟩⟩)
            (fun _ => False) k (s.toState env)
  | 0, _, _, h, _, _, _ => by cases h
  | fuel + 1, s, t, h, hZero, env, hSConds => by
      unfold buildMySymTree at h
      rw [forceSymProg_eq] at h
      dsimp only at h
      cases hStep : symProgStep p s with
      | ret v cs =>
          rw [hStep] at h
          cases cs with
          | cons _ _ => cases h
          | nil =>
              injection h with ht; subst ht
              let ⟨_, hEv⟩ := symProgStep_ret hStep env
              refine ⟨1, ?_⟩
              dsimp only [execOutcomeState, execStepOutcome, evalMySymTree]
              rw [execStepPred_succ_iff, hEv]
      | step s' =>
          rw [hStep] at h; dsimp only at h
          cases hCs : s'.conds with
          | cons _ _ => rw [hCs] at h; cases h
          | nil =>
              rw [hCs] at h; dsimp only at h
              let ⟨_, hSound⟩ := symProgStep_sound hStep env
              have hHold : condsHold env s'.conds = true := by rw [hCs]; rfl
              let ⟨k, hk⟩ := buildMySymTree_sound h hZero env hCs
              refine ⟨k + 1, ?_⟩
              dsimp only [execOutcomeState, execStepOutcome]
              rw [execStepPred_succ_iff, hSound hHold]
              exact hk
      | stuck =>
          rw [hStep] at h; dsimp only at h
          cases hSw : symStepBoolSwitch p s with
          | none => rw [hSw] at h; cases h
          | some quad =>
              rcases quad with ⟨bv0, c, sF, sT⟩
              rw [hSw] at h; dsimp only at h
              cases hF : buildMySymTree p fuel sF with
              | none => rw [hF] at h; cases h
              | some tF =>
                  rw [hF] at h; dsimp only at h
                  cases hT : buildMySymTree p fuel sT with
                  | none => rw [hT] at h; cases h
                  | some tT =>
                      rw [hT] at h; dsimp only at h
                      injection h with ht; subst ht
                      let ⟨hBv0, hZF, hZT⟩ := hZero
                      let ⟨hFC, hTC, hEval⟩ := symStepBoolSwitch_sound hSw hBv0 env
                      rw [hSConds] at hFC hTC
                      cases hc : c.eval env with
                      | true =>
                          let ⟨k, hk⟩ := buildMySymTree_sound hT hZT env hTC
                          refine ⟨k + 1, ?_⟩
                          dsimp only [execOutcomeState, execStepOutcome, evalMySymTree]
                          rw [hc, if_pos rfl, execStepPred_succ_iff, hEval, hc, if_pos rfl]
                          exact hk
                      | false =>
                          let ⟨k, hk⟩ := buildMySymTree_sound hF hZF env hFC
                          refine ⟨k + 1, ?_⟩
                          dsimp only [execOutcomeState, execStepOutcome, evalMySymTree]
                          rw [hc, if_neg (by decide), execStepPred_succ_iff, hEval, hc, if_neg (by decide)]
                          exact hk

private theorem mySymTree_entry_behavior {p : Program} {defId : DefId} {body : Body}
    {fuel : Nat} {args : List SymVal} {t : MySymTree}
    (hBody : Trusted.MirSemantics.getElem? p.bodies defId = some body)
    (hAdm : BodyStaticAdmitted p body = true) (env : SymEnv)
    (hArgs : ValidEntryArgs body (args.map (SymVal.eval env)))
    (hTree : buildMySymTree (entryProgForBody p defId) fuel (symProgEntry defId body args) = some t)
    (hZero : treeZeroBranches t) :
    let ep := entryProgForBody p defId
    let q : Query := { args := args.map (SymVal.eval env) }
    WellFormed ep q ∧
    Behavior ep q (.returned ⟨evalMySymTree env t, ⟨[]⟩⟩) ∧
    ¬ Diverges ep q ∧
    ∀ out, Behavior ep q out → out = .returned ⟨evalMySymTree env t, ⟨[]⟩⟩ := by
  let ⟨k, hk⟩ := buildMySymTree_sound hTree hZero env rfl
  have hExec : execProg (entryProgForBody p defId) k { args := args.map (SymVal.eval env) }
      (fun o => o = .returned ⟨evalMySymTree env t, ⟨[]⟩⟩) := by
    unfold execProg
    rw [initState_entryProgForBody hBody hAdm hArgs, ← symProgEntry_toState defId body args env]
    exact hk
  have hAll := spec_and_behavior_of_wp_eq (wpProg_of_execProg hExec)
  exact ⟨hAll.1, hAll.2.1, hAll.2.2.1, (hAll.2.2.2 (fun o => o = .returned ⟨evalMySymTree env t, ⟨[]⟩⟩) rfl).2⟩

/-! ## Symbolic Expression Evaluation to `BitVec 32` -/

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

private theorem eval_u32_sub (env : SymEnv) (l r : SymScalar) (a b : BitVec 32)
    (hl : l.eval env = ⟨.i32, false, BitVec.ofNat 128 a.toNat⟩)
    (hr : r.eval env = ⟨.i32, false, BitVec.ofNat 128 b.toNat⟩) :
    (SymScalar.binOp .sub l r).eval env = ⟨.i32, false, BitVec.ofNat 128 (a - b).toNat⟩ := by
  apply eval_binOp_of_eq env .sub l r hl hr
  rw [evalBinOp_sub_unsigned_eq .i32 (u32Val_bits_lt a) (u32Val_bits_lt b)]
  apply congrArg Except.ok
  apply congrArg Val.scalar
  apply congrArg (ScalarVal.mk .i32 false)
  apply congrArg (BitVec.ofNat 128)
  rw [bv_toNat_ofNat, bv_toNat_ofNat,
    Nat.mod_eq_of_lt (lt_pow128_of_lt_pow32 a.isLt),
    Nat.mod_eq_of_lt (lt_pow128_of_lt_pow32 b.isLt),
    BitVec.toNat_sub]
  change (a.toNat + (Nat.pow 2 32 - b.toNat)) % Nat.pow 2 32 =
    (Nat.pow 2 32 - b.toNat + a.toNat) % Nat.pow 2 32
  rw [Nat.add_comm]

private theorem eval_u32_add (env : SymEnv) (l r : SymScalar) (a b : BitVec 32)
    (hl : l.eval env = ⟨.i32, false, BitVec.ofNat 128 a.toNat⟩)
    (hr : r.eval env = ⟨.i32, false, BitVec.ofNat 128 b.toNat⟩) :
    (SymScalar.binOp .add l r).eval env = ⟨.i32, false, BitVec.ofNat 128 (a + b).toNat⟩ := by
  apply eval_binOp_of_eq env .add l r hl hr
  rw [evalBinOp_add_unsigned_eq .i32 (u32Val_bits_lt a) (u32Val_bits_lt b)]
  apply congrArg Except.ok
  apply congrArg Val.scalar
  apply congrArg (ScalarVal.mk .i32 false)
  apply congrArg (BitVec.ofNat 128)
  rw [bv_toNat_ofNat, bv_toNat_ofNat,
    Nat.mod_eq_of_lt (lt_pow128_of_lt_pow32 a.isLt),
    Nat.mod_eq_of_lt (lt_pow128_of_lt_pow32 b.isLt),
    BitVec.toNat_add]
  rfl

private theorem eval_u32_lit (env : SymEnv) (k : Nat) (hk : k < Nat.pow 2 32) :
    (SymScalar.lit ⟨.i32, false, BitVec.ofNat 128 k⟩).eval env =
      ⟨.i32, false, BitVec.ofNat 128 (BitVec.ofNat 32 k).toNat⟩ := by
  dsimp only [SymScalar.eval]
  rw [truncateBitsComp_eq, truncateBits_of_toNat_lt (u32Lit_lt_mod hk),
    bv_toNat_ofNat, Nat.mod_eq_of_lt hk]

private theorem eval_cmp_lt_u32 (env : SymEnv) (l r : SymScalar) (a b : BitVec 32)
    (hl : l.eval env = ⟨.i32, false, BitVec.ofNat 128 a.toNat⟩)
    (hr : r.eval env = ⟨.i32, false, BitVec.ofNat 128 b.toNat⟩) :
    (SymBool.cmp .lt l r).eval env = decide (a.toNat < b.toNat) := by
  dsimp only [SymBool.eval]
  rw [hl, hr, evalBinOpComp_eq, (evalBinOp_cmp_eq .i32 false _ _).2.2.1,
    decodeScalar_unsigned_of_lt (u32Val_bits_lt a),
    decodeScalar_unsigned_of_lt (u32Val_bits_lt b),
    bv_toNat_ofNat, bv_toNat_ofNat,
    Nat.mod_eq_of_lt (lt_pow128_of_lt_pow32 a.isLt),
    Nat.mod_eq_of_lt (lt_pow128_of_lt_pow32 b.isLt)]
  dsimp only
  apply decide_eq_decide.mpr
  exact Int.ofNat_lt

private theorem eval_cmp_gt_u32 (env : SymEnv) (l r : SymScalar) (a b : BitVec 32)
    (hl : l.eval env = ⟨.i32, false, BitVec.ofNat 128 a.toNat⟩)
    (hr : r.eval env = ⟨.i32, false, BitVec.ofNat 128 b.toNat⟩) :
    (SymBool.cmp .gt l r).eval env = decide (a.toNat > b.toNat) := by
  dsimp only [SymBool.eval]
  rw [hl, hr, evalBinOpComp_eq, (evalBinOp_cmp_eq .i32 false _ _).2.2.2.2.1,
    decodeScalar_unsigned_of_lt (u32Val_bits_lt a),
    decodeScalar_unsigned_of_lt (u32Val_bits_lt b),
    bv_toNat_ofNat, bv_toNat_ofNat,
    Nat.mod_eq_of_lt (lt_pow128_of_lt_pow32 a.isLt),
    Nat.mod_eq_of_lt (lt_pow128_of_lt_pow32 b.isLt)]
  dsimp only
  apply decide_eq_decide.mpr
  exact Int.ofNat_lt

private theorem eval_cast_signed_lt_zero (env : SymEnv) (src : SymScalar) (a : BitVec 32)
    (hs : src.eval env = ⟨.i32, false, BitVec.ofNat 128 a.toNat⟩) :
    (SymBool.cmp .lt (.cast .i32 true src) (.lit ⟨.i32, true, BitVec.ofNat 128 0⟩)).eval env =
      decide (Spec.halfU32 ≤ a.toNat) := by
  have hCast : (SymScalar.cast .i32 true src).eval env = ⟨.i32, true, BitVec.ofNat 128 a.toNat⟩ := by
    apply eval_cast_of_eq env .i32 true src hs
    rw [evalIntToIntCast_unsigned .i32 .i32 true (BitVec.ofNat 128 a.toNat)]
    apply congrArg Except.ok
    apply congrArg Val.scalar
    apply congrArg (ScalarVal.mk .i32 true)
    apply congrArg (BitVec.ofNat 128)
    rw [bv_toNat_ofNat, Nat.mod_eq_of_lt (lt_pow128_of_lt_pow32 a.isLt)]
    change (a.toNat % Nat.pow 2 32) % Nat.pow 2 32 = a.toNat
    rw [Nat.mod_eq_of_lt a.isLt, Nat.mod_eq_of_lt a.isLt]
  have hZeroEval : (SymScalar.lit ⟨.i32, true, BitVec.ofNat 128 0⟩).eval env =
      ⟨.i32, true, BitVec.ofNat 128 0⟩ := by
    dsimp only [SymScalar.eval]
    rw [truncateBitsComp_eq, truncateBits_of_toNat_lt (u32Lit_lt_mod zero_lt_pow32)]
  dsimp only [SymBool.eval]
  rw [hCast, hZeroEval, evalBinOpComp_eq, (evalBinOp_cmp_eq .i32 true _ _).2.2.1]
  have hDec0 : decodeScalar ⟨.i32, true, BitVec.ofNat 128 0⟩ = (0 : Int) := by
    rw [decodeScalar_signed_of_lt_half (by rw [u32Lit_toNat zero_lt_pow32]; exact zero_lt_half32),
      u32Lit_toNat zero_lt_pow32]
    rfl
  rw [hDec0]
  have hMod : (BitVec.ofNat 128 a.toNat).toNat = a.toNat :=
    u32Lit_toNat a.isLt
  cases hGe : decide (Spec.halfU32 ≤ a.toNat) with
  | true =>
      have ha : Spec.halfU32 ≤ a.toNat := of_decide_eq_true hGe
      have hHalf : intWidthHalfModulus .i32 ≤ (BitVec.ofNat 128 a.toNat).toNat := by
        rw [hMod]; change Nat.pow 2 31 ≤ a.toNat; rw [pow2_31]; exact ha
      rw [decodeScalar_signed_of_ge_half hHalf (u32Val_bits_lt a), hMod]
      dsimp only
      exact decide_eq_true (Int.negSucc_lt_zero _)
  | false =>
      have ha : a.toNat < Spec.halfU32 := Nat.lt_of_not_le (of_decide_eq_false hGe)
      have hHalf : (BitVec.ofNat 128 a.toNat).toNat < intWidthHalfModulus .i32 := by
        rw [hMod]; change a.toNat < Nat.pow 2 31; rw [pow2_31]; exact ha
      rw [decodeScalar_signed_of_lt_half hHalf, hMod]
      dsimp only
      exact decide_eq_false (by intro hlt; exact Nat.not_lt_zero _ (Int.ofNat_lt.mp hlt))

/-! ## Pure Mathematical Models & Exact Agreement With Captured MIR -/

private def maxChangeBv : BitVec 32 := BitVec.ofNat 32 Spec.maxChangeAge
private def maxSummaryBv : BitVec 32 := BitVec.ofNat 32 Spec.maxSummaryAge
private def oneBv : BitVec 32 := BitVec.ofNat 32 1

private theorem maxChangeBv_toNat : maxChangeBv.toNat = Spec.maxChangeAge := by
  rw [maxChangeBv, bv_toNat_ofNat, Nat.mod_eq_of_lt maxChangeAge_lt_pow32]

private theorem maxSummaryBv_toNat : maxSummaryBv.toNat = Spec.maxSummaryAge := by
  rw [maxSummaryBv, bv_toNat_ofNat, Nat.mod_eq_of_lt maxSummaryAge_lt_pow32]

private theorem oneBv_toNat : oneBv.toNat = 1 := by
  rw [oneBv, bv_toNat_ofNat, Nat.mod_eq_of_lt one_lt_pow32]

private def modelNewer (c last_run this_run : BitVec 32) : Bool :=
  decide (min (this_run - last_run).toNat Spec.maxChangeAge >
    min (this_run - c).toNat Spec.maxChangeAge)

private def modelCons (this_run : BitVec 32) : BitVec 32 :=
  this_run + oneBv

private def modelMay (s last_run this_run : BitVec 32) : Bool :=
  decide (Spec.halfU32 ≤ (this_run - s).toNat) ||
    decide (min (this_run - last_run).toNat Spec.maxChangeAge > (this_run - s).toNat)

private def modelChkT (t present : BitVec 32) : BitVec 32 :=
  if (present - t).toNat > Spec.maxChangeAge then present - maxChangeBv else t

private def modelChkS (s present : BitVec 32) : BitVec 32 :=
  if (present - s).toNat > Spec.maxSummaryAge then present - maxSummaryBv else s

-- Symbolic trees for all 5 bodies, verified by `rfl`!
private def symV (i : Nat) : SymScalar := .var i .i32 false
private def symA (i : Nat) : SymVal := .scalar (symV i)
private def symMaxChange : SymScalar := .lit ⟨.i32, false, BitVec.ofNat 128 3258167296⟩
private def symMaxSummary : SymScalar := .lit ⟨.i32, false, BitVec.ofNat 128 1110683648⟩
private def symOne : SymScalar := .lit ⟨.i32, false, BitVec.ofNat 128 1⟩
private def symZeroSigned : SymScalar := .lit ⟨.i32, true, BitVec.ofNat 128 0⟩

private def bvZero128 : BitVec 128 := BitVec.ofNat 128 0

private def tree0 : MySymTree :=
  .splitBool bvZero128 (.cmp .lt (.binOp .sub (symV 2) (symV 0)) symMaxChange)
    (.splitBool bvZero128 (.cmp .lt (.binOp .sub (symV 2) (symV 1)) symMaxChange)
      (.ret (.conc (.bool false)))
      (.ret (.bool (.cmp .gt (.binOp .sub (symV 2) (symV 1)) symMaxChange))))
    (.splitBool bvZero128 (.cmp .lt (.binOp .sub (symV 2) (symV 1)) symMaxChange)
      (.ret (.bool (.cmp .gt symMaxChange (.binOp .sub (symV 2) (symV 0)))))
      (.ret (.bool (.cmp .gt (.binOp .sub (symV 2) (symV 1)) (.binOp .sub (symV 2) (symV 0))))))

private def tree1 : MySymTree :=
  .ret (.scalar (.binOp .add (symV 0) symOne))

private def tree2 : MySymTree :=
  .splitBool bvZero128 (.cmp .lt (.cast .i32 true (.binOp .sub (symV 2) (symV 0))) symZeroSigned)
    (.splitBool bvZero128 (.cmp .lt (.binOp .sub (symV 2) (symV 1)) symMaxChange)
      (.ret (.bool (.cmp .gt symMaxChange (.binOp .sub (symV 2) (symV 0)))))
      (.ret (.bool (.cmp .gt (.binOp .sub (symV 2) (symV 1)) (.binOp .sub (symV 2) (symV 0))))))
    (.ret (.conc (.bool true)))

private def tree3 : MySymTree :=
  .splitBool bvZero128 (.cmp .gt (.binOp .sub (symV 1) (symV 0)) symMaxChange)
    (.ret (.scalar (symV 0)))
    (.ret (.scalar (.binOp .sub (symV 1) symMaxChange)))

private def tree4 : MySymTree :=
  .splitBool bvZero128 (.cmp .gt (.binOp .sub (symV 1) (symV 0)) symMaxSummary)
    (.ret (.scalar (symV 0)))
    (.ret (.scalar (.binOp .sub (symV 1) symMaxSummary)))

private theorem build_tree0 :
    buildMySymTree (entryProgForBody Captured.program 0) 80
      (symProgEntry 0 Captured.body_0 [symA 0, symA 1, symA 2]) = some tree0 := rfl

private theorem build_tree1 :
    buildMySymTree (entryProgForBody Captured.program 1) 40
      (symProgEntry 1 Captured.body_1 [symA 0]) = some tree1 := rfl

private theorem build_tree2 :
    buildMySymTree (entryProgForBody Captured.program 2) 80
      (symProgEntry 2 Captured.body_2 [symA 0, symA 1, symA 2]) = some tree2 := rfl

private theorem build_tree3 :
    buildMySymTree (entryProgForBody Captured.program 3) 80
      (symProgEntry 3 Captured.body_3 [symA 0, symA 1]) = some tree3 := rfl

private theorem build_tree4 :
    buildMySymTree (entryProgForBody Captured.program 4) 80
      (symProgEntry 4 Captured.body_4 [symA 0, symA 1]) = some tree4 := rfl

private def env1 (a : BitVec 32) : SymEnv := fun _ => Spec.u32Val a
private def env2 (a b : BitVec 32) : SymEnv
  | 0 => Spec.u32Val a
  | _ => Spec.u32Val b
private def env3 (a b c : BitVec 32) : SymEnv
  | 0 => Spec.u32Val a
  | 1 => Spec.u32Val b
  | _ => Spec.u32Val c

private theorem eval_var_u32 (env : SymEnv) (i : Nat) (x : BitVec 32)
    (h : env i = Spec.u32Val x) :
    (symV i).eval env = ⟨.i32, false, BitVec.ofNat 128 x.toNat⟩ := by
  dsimp only [symV, SymScalar.eval]
  rw [h]; dsimp only [Spec.u32Val]
  rw [truncateBitsComp_eq, u32Val_truncate]

private theorem map_args1 (a : BitVec 32) :
    [symA 0].map (SymVal.eval (env1 a)) = [Spec.u32Val a] := by
  dsimp only [List.map, symA, SymVal.eval]
  rw [eval_var_u32 (env1 a) 0 a rfl]; rfl

private theorem map_args2 (a b : BitVec 32) :
    [symA 0, symA 1].map (SymVal.eval (env2 a b)) = [Spec.u32Val a, Spec.u32Val b] := by
  dsimp only [List.map, symA, SymVal.eval]
  rw [eval_var_u32 (env2 a b) 0 a rfl, eval_var_u32 (env2 a b) 1 b rfl]; rfl

private theorem map_args3 (a b c : BitVec 32) :
    [symA 0, symA 1, symA 2].map (SymVal.eval (env3 a b c)) =
      [Spec.u32Val a, Spec.u32Val b, Spec.u32Val c] := by
  dsimp only [List.map, symA, SymVal.eval]
  rw [eval_var_u32 (env3 a b c) 0 a rfl, eval_var_u32 (env3 a b c) 1 b rfl,
    eval_var_u32 (env3 a b c) 2 c rfl]; rfl

private theorem eval_tree0 (c l t : BitVec 32) :
    evalMySymTree (env3 c l t) tree0 = .bool (modelNewer c l t) := by
  have hv0 := eval_var_u32 (env3 c l t) 0 c rfl
  have hv1 := eval_var_u32 (env3 c l t) 1 l rfl
  have hv2 := eval_var_u32 (env3 c l t) 2 t rfl
  have hSubC := eval_u32_sub (env3 c l t) (symV 2) (symV 0) t c hv2 hv0
  have hSubL := eval_u32_sub (env3 c l t) (symV 2) (symV 1) t l hv2 hv1
  have hMax : symMaxChange.eval (env3 c l t) = ⟨.i32, false, BitVec.ofNat 128 maxChangeBv.toNat⟩ :=
    eval_u32_lit (env3 c l t) Spec.maxChangeAge maxChangeAge_lt_pow32
  dsimp only [tree0, evalMySymTree, SymVal.eval]
  rw [eval_cmp_lt_u32 _ _ _ _ _ hSubC hMax,
      eval_cmp_lt_u32 _ _ _ _ _ hSubL hMax,
      eval_cmp_gt_u32 _ _ _ _ _ hSubL hMax,
      eval_cmp_gt_u32 _ _ _ _ _ hMax hSubC,
      eval_cmp_gt_u32 _ _ _ _ _ hSubL hSubC,
      maxChangeBv_toNat]
  unfold modelNewer
  cases h1 : decide ((t - c).toNat < Spec.maxChangeAge) <;>
  cases h2 : decide ((t - l).toNat < Spec.maxChangeAge)
  · have hc : Spec.maxChangeAge ≤ (t - c).toNat := Nat.le_of_not_lt (of_decide_eq_false h1)
    have hl : Spec.maxChangeAge ≤ (t - l).toNat := Nat.le_of_not_lt (of_decide_eq_false h2)
    rw [if_neg (by decide), if_neg (by decide)]
    apply congrArg Val.bool
    exact (decide_eq_false (by omega)).symm
  · have hc : Spec.maxChangeAge ≤ (t - c).toNat := Nat.le_of_not_lt (of_decide_eq_false h1)
    have hl : (t - l).toNat < Spec.maxChangeAge := of_decide_eq_true h2
    rw [if_neg (by decide), if_pos rfl]
    apply congrArg Val.bool
    apply decide_eq_decide.mpr; omega
  · have hc : (t - c).toNat < Spec.maxChangeAge := of_decide_eq_true h1
    have hl : Spec.maxChangeAge ≤ (t - l).toNat := Nat.le_of_not_lt (of_decide_eq_false h2)
    rw [if_pos rfl, if_neg (by decide)]
    apply congrArg Val.bool
    exact (decide_eq_true (by omega)).symm
  · have hc : (t - c).toNat < Spec.maxChangeAge := of_decide_eq_true h1
    have hl : (t - l).toNat < Spec.maxChangeAge := of_decide_eq_true h2
    rw [if_pos rfl, if_pos rfl]
    apply congrArg Val.bool
    apply decide_eq_decide.mpr; omega

private theorem eval_tree1 (t : BitVec 32) :
    evalMySymTree (env1 t) tree1 = Spec.u32Val (modelCons t) := by
  have hv0 := eval_var_u32 (env1 t) 0 t rfl
  have h1 : symOne.eval (env1 t) = ⟨.i32, false, BitVec.ofNat 128 oneBv.toNat⟩ :=
    eval_u32_lit (env1 t) 1 one_lt_pow32
  dsimp only [tree1, evalMySymTree, SymVal.eval]
  rw [eval_u32_add _ _ _ _ _ hv0 h1]
  rfl

private theorem eval_tree2 (s l t : BitVec 32) :
    evalMySymTree (env3 s l t) tree2 = .bool (modelMay s l t) := by
  have hv0 := eval_var_u32 (env3 s l t) 0 s rfl
  have hv1 := eval_var_u32 (env3 s l t) 1 l rfl
  have hv2 := eval_var_u32 (env3 s l t) 2 t rfl
  have hSubS := eval_u32_sub (env3 s l t) (symV 2) (symV 0) t s hv2 hv0
  have hSubL := eval_u32_sub (env3 s l t) (symV 2) (symV 1) t l hv2 hv1
  have hMax : symMaxChange.eval (env3 s l t) = ⟨.i32, false, BitVec.ofNat 128 maxChangeBv.toNat⟩ :=
    eval_u32_lit (env3 s l t) Spec.maxChangeAge maxChangeAge_lt_pow32
  dsimp only [tree2, evalMySymTree, SymVal.eval, symZeroSigned]
  rw [eval_cast_signed_lt_zero _ _ _ hSubS,
      eval_cmp_lt_u32 _ _ _ _ _ hSubL hMax,
      eval_cmp_gt_u32 _ _ _ _ _ hMax hSubS,
      eval_cmp_gt_u32 _ _ _ _ _ hSubL hSubS,
      maxChangeBv_toNat]
  unfold modelMay
  cases h0 : decide (Spec.halfU32 ≤ (t - s).toNat)
  · rw [if_neg (by decide), Bool.false_or]
    cases h1 : decide ((t - l).toNat < Spec.maxChangeAge)
    · have hl : Spec.maxChangeAge ≤ (t - l).toNat := Nat.le_of_not_lt (of_decide_eq_false h1)
      rw [if_neg (by decide)]
      apply congrArg Val.bool
      apply decide_eq_decide.mpr; omega
    · have hl : (t - l).toNat < Spec.maxChangeAge := of_decide_eq_true h1
      rw [if_pos rfl]
      apply congrArg Val.bool
      apply decide_eq_decide.mpr; omega
  · rw [if_pos rfl, Bool.true_or]

private theorem eval_tree3 (t p : BitVec 32) :
    evalMySymTree (env2 t p) tree3 = Spec.u32Val (modelChkT t p) := by
  have hv0 := eval_var_u32 (env2 t p) 0 t rfl
  have hv1 := eval_var_u32 (env2 t p) 1 p rfl
  have hSub := eval_u32_sub (env2 t p) (symV 1) (symV 0) p t hv1 hv0
  have hMax : symMaxChange.eval (env2 t p) = ⟨.i32, false, BitVec.ofNat 128 maxChangeBv.toNat⟩ :=
    eval_u32_lit (env2 t p) Spec.maxChangeAge maxChangeAge_lt_pow32
  have hSubMax := eval_u32_sub (env2 t p) (symV 1) symMaxChange p maxChangeBv hv1 hMax
  dsimp only [tree3, evalMySymTree, SymVal.eval]
  rw [eval_cmp_gt_u32 _ _ _ _ _ hSub hMax, maxChangeBv_toNat, hv0, hSubMax]
  unfold modelChkT
  cases h : decide ((p - t).toNat > Spec.maxChangeAge)
  · rw [if_neg (by decide), if_neg (of_decide_eq_false h)]; rfl
  · rw [if_pos rfl, if_pos (of_decide_eq_true h)]; rfl

private theorem eval_tree4 (s p : BitVec 32) :
    evalMySymTree (env2 s p) tree4 = Spec.u32Val (modelChkS s p) := by
  have hv0 := eval_var_u32 (env2 s p) 0 s rfl
  have hv1 := eval_var_u32 (env2 s p) 1 p rfl
  have hSub := eval_u32_sub (env2 s p) (symV 1) (symV 0) p s hv1 hv0
  have hMax : symMaxSummary.eval (env2 s p) = ⟨.i32, false, BitVec.ofNat 128 maxSummaryBv.toNat⟩ :=
    eval_u32_lit (env2 s p) Spec.maxSummaryAge maxSummaryAge_lt_pow32
  have hSubMax := eval_u32_sub (env2 s p) (symV 1) symMaxSummary p maxSummaryBv hv1 hMax
  dsimp only [tree4, evalMySymTree, SymVal.eval]
  rw [eval_cmp_gt_u32 _ _ _ _ _ hSub hMax, maxSummaryBv_toNat, hv0, hSubMax]
  unfold modelChkS
  cases h : decide ((p - s).toNat > Spec.maxSummaryAge)
  · rw [if_neg (by decide), if_neg (of_decide_eq_false h)]; rfl
  · rw [if_pos rfl, if_pos (of_decide_eq_true h)]; rfl

/-! ## Body Adequacy Theorems -/

private theorem valid_args_u32_1 (body : Body)
    (h : (body.locals.drop 1).take body.argumentCount = [.int .i32 false]) (a : BitVec 32) :
    ValidEntryArgs body [Spec.u32Val a] := by
  unfold ValidEntryArgs; rw [h]
  change (checkVal (Spec.u32Val a) (.int .i32 false) && true) = true
  rw [checkVal_u32 a]; rfl

private theorem valid_args_u32_2 (body : Body)
    (h : (body.locals.drop 1).take body.argumentCount = [.int .i32 false, .int .i32 false])
    (a b : BitVec 32) :
    ValidEntryArgs body [Spec.u32Val a, Spec.u32Val b] := by
  unfold ValidEntryArgs; rw [h]
  change (checkVal (Spec.u32Val a) (.int .i32 false) &&
    (checkVal (Spec.u32Val b) (.int .i32 false) && true)) = true
  rw [checkVal_u32 a, checkVal_u32 b]; rfl

private theorem valid_args_u32_3 (body : Body)
    (h : (body.locals.drop 1).take body.argumentCount =
      [.int .i32 false, .int .i32 false, .int .i32 false])
    (a b c : BitVec 32) :
    ValidEntryArgs body [Spec.u32Val a, Spec.u32Val b, Spec.u32Val c] := by
  unfold ValidEntryArgs; rw [h]
  change (checkVal (Spec.u32Val a) (.int .i32 false) &&
    (checkVal (Spec.u32Val b) (.int .i32 false) &&
      (checkVal (Spec.u32Val c) (.int .i32 false) && true))) = true
  rw [checkVal_u32 a, checkVal_u32 b, checkVal_u32 c]; rfl

private theorem body0_spec (c l t : BitVec 32) :
    WellFormed (entryProgForBody Captured.program 0) (Spec.q3 c l t) ∧
    Behavior (entryProgForBody Captured.program 0) (Spec.q3 c l t) (Spec.boolOut (modelNewer c l t)) ∧
    ¬ Diverges (entryProgForBody Captured.program 0) (Spec.q3 c l t) ∧
    ∀ out, Behavior (entryProgForBody Captured.program 0) (Spec.q3 c l t) out →
      out = Spec.boolOut (modelNewer c l t) := by
  have h := mySymTree_entry_behavior (p := Captured.program) (defId := 0) (body := Captured.body_0)
    rfl (by decide) (env3 c l t)
    (by rw [map_args3]; exact valid_args_u32_3 Captured.body_0 rfl c l t)
    build_tree0 ⟨rfl, ⟨rfl, trivial, trivial⟩, ⟨rfl, trivial, trivial⟩⟩
  rw [map_args3, eval_tree0] at h
  exact h

private theorem body1_spec (t : BitVec 32) :
    WellFormed (entryProgForBody Captured.program 1) (Spec.q1 t) ∧
    Behavior (entryProgForBody Captured.program 1) (Spec.q1 t) (Spec.u32Out (modelCons t)) ∧
    ¬ Diverges (entryProgForBody Captured.program 1) (Spec.q1 t) := by
  have h := mySymTree_entry_behavior (p := Captured.program) (defId := 1) (body := Captured.body_1)
    rfl (by decide) (env1 t)
    (by rw [map_args1]; exact valid_args_u32_1 Captured.body_1 rfl t)
    build_tree1 trivial
  rw [map_args1, eval_tree1] at h
  exact ⟨h.1, h.2.1, h.2.2.1⟩

private theorem body2_spec (s l t : BitVec 32) :
    WellFormed (entryProgForBody Captured.program 2) (Spec.q3 s l t) ∧
    Behavior (entryProgForBody Captured.program 2) (Spec.q3 s l t) (Spec.boolOut (modelMay s l t)) ∧
    ¬ Diverges (entryProgForBody Captured.program 2) (Spec.q3 s l t) := by
  have h := mySymTree_entry_behavior (p := Captured.program) (defId := 2) (body := Captured.body_2)
    rfl (by decide) (env3 s l t)
    (by rw [map_args3]; exact valid_args_u32_3 Captured.body_2 rfl s l t)
    build_tree2 ⟨rfl, ⟨rfl, trivial, trivial⟩, trivial⟩
  rw [map_args3, eval_tree2] at h
  exact ⟨h.1, h.2.1, h.2.2.1⟩

private theorem body3_spec (t p : BitVec 32) :
    WellFormed (entryProgForBody Captured.program 3) (Spec.q2 t p) ∧
    Behavior (entryProgForBody Captured.program 3) (Spec.q2 t p) (Spec.u32Out (modelChkT t p)) ∧
    ¬ Diverges (entryProgForBody Captured.program 3) (Spec.q2 t p) := by
  have h := mySymTree_entry_behavior (p := Captured.program) (defId := 3) (body := Captured.body_3)
    rfl (by decide) (env2 t p)
    (by rw [map_args2]; exact valid_args_u32_2 Captured.body_3 rfl t p)
    build_tree3 ⟨rfl, trivial, trivial⟩
  rw [map_args2, eval_tree3] at h
  exact ⟨h.1, h.2.1, h.2.2.1⟩

private theorem body4_spec (s p : BitVec 32) :
    WellFormed (entryProgForBody Captured.program 4) (Spec.q2 s p) ∧
    Behavior (entryProgForBody Captured.program 4) (Spec.q2 s p) (Spec.u32Out (modelChkS s p)) ∧
    ¬ Diverges (entryProgForBody Captured.program 4) (Spec.q2 s p) := by
  have h := mySymTree_entry_behavior (p := Captured.program) (defId := 4) (body := Captured.body_4)
    rfl (by decide) (env2 s p)
    (by rw [map_args2]; exact valid_args_u32_2 Captured.body_4 rfl s p)
    build_tree4 ⟨rfl, trivial, trivial⟩
  rw [map_args2, eval_tree4] at h
  exact ⟨h.1, h.2.1, h.2.2.1⟩

/-! ## High-Level Behavioral Invariant Proofs -/

private theorem bv32_sub_add_cancel (a b d : BitVec 32) :
    (a + d) - (b + d) = a - b := by
  apply Anneal.BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_sub, BitVec.toNat_sub, BitVec.toNat_add, BitVec.toNat_add]
  have ha : a.toNat < Nat.pow 2 32 := a.isLt
  have hb : b.toNat < Nat.pow 2 32 := b.isLt
  have hd : d.toNat < Nat.pow 2 32 := d.isLt
  change (Nat.pow 2 32 - (b.toNat + d.toNat) % Nat.pow 2 32 + (a.toNat + d.toNat) % Nat.pow 2 32) % Nat.pow 2 32 =
    (Nat.pow 2 32 - b.toNat + a.toNat) % Nat.pow 2 32
  rw [pow2_32] at ha hb hd ⊢
  omega

private theorem bv32_sub_add_one (t : BitVec 32) :
    (t - (t + oneBv)).toNat = 4294967295 := by
  rw [BitVec.toNat_sub, BitVec.toNat_add, oneBv_toNat]
  have ht : t.toNat < Nat.pow 2 32 := t.isLt
  change (Nat.pow 2 32 - (t.toNat + 1) % Nat.pow 2 32 + t.toNat) % Nat.pow 2 32 = 4294967295
  rw [pow2_32] at ht ⊢
  omega

private theorem bv32_sub_sub_cancel (p k : BitVec 32) :
    p - (p - k) = k := by
  apply Anneal.BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_sub, BitVec.toNat_sub]
  have hp : p.toNat < Nat.pow 2 32 := p.isLt
  have hk : k.toNat < Nat.pow 2 32 := k.isLt
  change (Nat.pow 2 32 - (Nat.pow 2 32 - k.toNat + p.toNat) % Nat.pow 2 32 + p.toNat) % Nat.pow 2 32 = k.toNat
  rw [pow2_32] at hp hk ⊢
  omega

private theorem boolOut_inj {a b : Bool} (h : Spec.boolOut a = Spec.boolOut b) : a = b := by
  injection h with h1
  injection h1 with h2 _
  injection h2

private theorem property_holds : Spec.changeDetectionInvariants Captured.program := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · -- 1. Wraparound / translation invariance of `Tick::is_newer_than`
    intro c l t d
    have h1 := body0_spec c l t
    have h2 := body0_spec (c + d) (l + d) (t + d)
    have hEq : modelNewer (c + d) (l + d) (t + d) = modelNewer c l t := by
      unfold modelNewer
      rw [bv32_sub_add_cancel t l d, bv32_sub_add_cancel t c d]
    rw [hEq] at h2
    exact ⟨modelNewer c l t, h1.2.1, h1.2.2.1, h2.2.1⟩
  · -- 2. Wraparound / translation invariance of `SummaryTick::may_have_changed`
    intro s l t d
    have h1 := body2_spec s l t
    have h2 := body2_spec (s + d) (l + d) (t + d)
    have hEq : modelMay (s + d) (l + d) (t + d) = modelMay s l t := by
      unfold modelMay
      rw [bv32_sub_add_cancel t s d, bv32_sub_add_cancel t l d]
    rw [hEq] at h2
    exact ⟨modelMay s l t, h1.2.1, h1.2.2, h2.2.1⟩
  · -- 3. Unconditional conservatism of `SummaryTick::conservative`
    intro l t
    have h1 := body1_spec t
    have h2 := body2_spec (modelCons t) l t
    have hTrue : modelMay (modelCons t) l t = true := by
      unfold modelMay modelCons
      rw [bv32_sub_add_one t]
      have hGe : Spec.halfU32 ≤ 4294967295 := by unfold Spec.halfU32; decide
      rw [decide_eq_true hGe]; rfl
    rw [hTrue] at h2
    exact ⟨modelCons t, h1.2.1, h1.2.2, h2.2.1⟩
  · -- 4. Zero-false-negative soundness across all 2^128 quadruples
    intro c s l t hDom hNewer
    have hEq : modelNewer c l t = true :=
      (boolOut_inj ((body0_spec c l t).2.2.2 _ hNewer)).symm
    have hLt : min (t - c).toNat Spec.maxChangeAge < min (t - l).toNat Spec.maxChangeAge :=
      of_decide_eq_true hEq
    have hMayTrue : modelMay s l t = true := by
      unfold modelMay
      cases hDom with
      | inl hFut =>
          rw [decide_eq_true hFut]; rfl
      | inr hLe =>
          have hCLt : (t - c).toNat < Spec.maxChangeAge := by omega
          have hSLt : (t - s).toNat < min (t - l).toNat Spec.maxChangeAge := by omega
          rw [decide_eq_true hSLt, Bool.or_true]
    have h2 := (body2_spec s l t).2.1
    rwa [hMayTrue] at h2
  · -- 5. `Tick::check_tick` bounds age ≤ MAX_CHANGE_AGE and is idempotent
    intro t p
    have h1 := body3_spec t p
    have h2 := body3_spec (modelChkT t p) p
    have hBound : (p - modelChkT t p).toNat ≤ Spec.maxChangeAge := by
      unfold modelChkT
      cases h : decide ((p - t).toNat > Spec.maxChangeAge)
      · rw [if_neg (of_decide_eq_false h)]; have := of_decide_eq_false h; omega
      · rw [if_pos (of_decide_eq_true h), bv32_sub_sub_cancel, maxChangeBv_toNat]; exact Nat.le_refl _
    have hIdem : modelChkT (modelChkT t p) p = modelChkT t p := by
      change (if (p - modelChkT t p).toNat > Spec.maxChangeAge then p - maxChangeBv else modelChkT t p) = modelChkT t p
      rw [if_neg (Nat.not_lt.mpr hBound)]
    rw [hIdem] at h2
    exact ⟨modelChkT t p, h1.2.1, h1.2.2, hBound, h2.2.1⟩
  · -- 6. `AtomicSummaryTick::check_tick` bounds age ≤ MAX_SUMMARY_AGE, is idempotent, and never ages
    intro s p
    have h1 := body4_spec s p
    have h2 := body4_spec (modelChkS s p) p
    have hBound : (p - modelChkS s p).toNat ≤ Spec.maxSummaryAge := by
      unfold modelChkS
      cases h : decide ((p - s).toNat > Spec.maxSummaryAge)
      · rw [if_neg (of_decide_eq_false h)]; have := of_decide_eq_false h; omega
      · rw [if_pos (of_decide_eq_true h), bv32_sub_sub_cancel, maxSummaryBv_toNat]; exact Nat.le_refl _
    have hIdem : modelChkS (modelChkS s p) p = modelChkS s p := by
      change (if (p - modelChkS s p).toNat > Spec.maxSummaryAge then p - maxSummaryBv else modelChkS s p) = modelChkS s p
      rw [if_neg (Nat.not_lt.mpr hBound)]
    have hNoAge : (p - s).toNat < Spec.halfU32 → (p - modelChkS s p).toNat ≤ (p - s).toNat := by
      intro _
      unfold modelChkS
      cases h : decide ((p - s).toNat > Spec.maxSummaryAge)
      · rw [if_neg (of_decide_eq_false h)]; exact Nat.le_refl _
      · rw [if_pos (of_decide_eq_true h), bv32_sub_sub_cancel, maxSummaryBv_toNat]
        have := of_decide_eq_true h; omega
    rw [hIdem] at h2
    exact ⟨modelChkS s p, h1.2.1, h1.2.2, hBound, h2.2.1, hNoAge⟩

/-! ## Entry Argument Inversion & Top-Level `verify` Theorem -/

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

private theorem args_u32_1 (args : List Val)
    (h : checkArgsMatch args [.int .i32 false] = true) :
    ∃ a : BitVec 32, args = [Spec.u32Val a] := by
  cases args with
  | nil => cases h
  | cons v1 rest =>
      cases rest with
      | nil =>
          change (checkVal v1 (.int .i32 false) && true) = true at h
          rw [Bool.and_true] at h
          rcases val_of_checkVal_u32 v1 h with ⟨a, rfl⟩
          exact ⟨a, rfl⟩
      | cons _ _ =>
          change (checkVal v1 (.int .i32 false) && false) = true at h
          rw [Bool.and_false] at h; cases h

private theorem args_u32_2 (args : List Val)
    (h : checkArgsMatch args [.int .i32 false, .int .i32 false] = true) :
    ∃ a b : BitVec 32, args = [Spec.u32Val a, Spec.u32Val b] := by
  cases args with
  | nil => cases h
  | cons v1 rest =>
      cases rest with
      | nil =>
          change (checkVal v1 (.int .i32 false) && false) = true at h
          rw [Bool.and_false] at h; cases h
      | cons v2 rest2 =>
          cases rest2 with
          | nil =>
              change (checkVal v1 (.int .i32 false) && (checkVal v2 (.int .i32 false) && true)) = true at h
              rw [Bool.and_true, Bool.and_eq_true] at h
              rcases val_of_checkVal_u32 v1 h.1 with ⟨a, rfl⟩
              rcases val_of_checkVal_u32 v2 h.2 with ⟨b, rfl⟩
              exact ⟨a, b, rfl⟩
          | cons _ _ =>
              change (checkVal v1 (.int .i32 false) && (checkVal v2 (.int .i32 false) && false)) = true at h
              rw [Bool.and_false, Bool.and_false] at h; cases h

private theorem args_u32_3 (args : List Val)
    (h : checkArgsMatch args [.int .i32 false, .int .i32 false, .int .i32 false] = true) :
    ∃ a b c : BitVec 32, args = [Spec.u32Val a, Spec.u32Val b, Spec.u32Val c] := by
  cases args with
  | nil => cases h
  | cons v1 r1 =>
      cases r1 with
      | nil =>
          change (checkVal v1 (.int .i32 false) && false) = true at h
          rw [Bool.and_false] at h; cases h
      | cons v2 r2 =>
          cases r2 with
          | nil =>
              change (checkVal v1 (.int .i32 false) && (checkVal v2 (.int .i32 false) && false)) = true at h
              rw [Bool.and_false, Bool.and_false] at h; cases h
          | cons v3 r3 =>
              cases r3 with
              | nil =>
                  change (checkVal v1 (.int .i32 false) &&
                    (checkVal v2 (.int .i32 false) && (checkVal v3 (.int .i32 false) && true))) = true at h
                  rw [Bool.and_true, Bool.and_eq_true, Bool.and_eq_true] at h
                  rcases val_of_checkVal_u32 v1 h.1 with ⟨a, rfl⟩
                  rcases val_of_checkVal_u32 v2 h.2.1 with ⟨b, rfl⟩
                  rcases val_of_checkVal_u32 v3 h.2.2 with ⟨c, rfl⟩
                  exact ⟨a, b, c, rfl⟩
              | cons _ _ =>
                  change (checkVal v1 (.int .i32 false) &&
                    (checkVal v2 (.int .i32 false) && (checkVal v3 (.int .i32 false) && false))) = true at h
                  rw [Bool.and_false, Bool.and_false, Bool.and_false] at h; cases h

public theorem verify : Expected.claim := by
  refine ⟨rfl, rfl, rfl, rfl, rfl, rfl, ?_, property_holds⟩
  intro id body found
  match id with
  | 0 =>
      have same : Captured.program.bodies[0] = body := Option.some.inj found
      subst body
      refine ⟨found, rfl, fun args valid _ => ?_⟩
      rcases args_u32_3 args valid with ⟨a, b, c, rfl⟩
      exact (body0_spec a b c).1
  | 1 =>
      have same : Captured.program.bodies[1] = body := Option.some.inj found
      subst body
      refine ⟨found, rfl, fun args valid _ => ?_⟩
      rcases args_u32_1 args valid with ⟨a, rfl⟩
      exact (body1_spec a).1
  | 2 =>
      have same : Captured.program.bodies[2] = body := Option.some.inj found
      subst body
      refine ⟨found, rfl, fun args valid _ => ?_⟩
      rcases args_u32_3 args valid with ⟨a, b, c, rfl⟩
      exact (body2_spec a b c).1
  | 3 =>
      have same : Captured.program.bodies[3] = body := Option.some.inj found
      subst body
      refine ⟨found, rfl, fun args valid _ => ?_⟩
      rcases args_u32_2 args valid with ⟨a, b, rfl⟩
      exact (body3_spec a b).1
  | 4 =>
      have same : Captured.program.bodies[4] = body := Option.some.inj found
      subst body
      refine ⟨found, rfl, fun args valid _ => ?_⟩
      rcases args_u32_2 args valid with ⟨a, b, rfl⟩
      exact (body4_spec a b).1
  | _ + 5 => cases found

end Proof
