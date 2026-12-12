module
prelude
public import Expected
import Init.Omega
import Init.Data.BitVec.Lemmas
import Anneal.BitVec
import Anneal.NatBitwise
import Anneal.MirWp.Core
import Anneal.MirWp.Scalars
import Anneal.MirWp.V2StepShield
import Anneal.MirTotal.Ops

namespace Proof

open Trusted.MirAst Trusted.MirSemantics Anneal.MirWp Anneal.MirTotal

/-! ## Arithmetic & Scalar Helpers -/

private theorem pow2_32 : Nat.pow 2 32 = 4294967296 := rfl

private theorem nat_pow_succ (n : Nat) : Nat.pow 2 (n + 1) = Nat.pow 2 n * 2 := rfl

private theorem nat_pow_add (m n : Nat) : Nat.pow 2 (m + n) = Nat.pow 2 m * Nat.pow 2 n :=
  Nat.pow_add 2 m n

private theorem nat_pow_lt {a b : Nat} (h : a < b) : Nat.pow 2 a < Nat.pow 2 b :=
  Nat.pow_lt_pow_right (by decide : 1 < 2) h

private theorem nat_pow_le {a b : Nat} (h : a ≤ b) : Nat.pow 2 a ≤ Nat.pow 2 b :=
  Anneal.BitVec.nat_pow_le_pow_right h

private theorem nat_pow_pos (n : Nat) : 0 < Nat.pow 2 n :=
  Nat.pow_pos (by decide : 0 < 2)

private theorem nat_shiftLeft_one (k : Nat) : Nat.shiftLeft 1 k = Nat.pow 2 k := by
  change (1 <<< k) = 2 ^ k
  rw [Nat.shiftLeft_eq, Nat.one_mul]

private theorem pow32_le_pow128 : Nat.pow 2 32 ≤ Nat.pow 2 128 :=
  nat_pow_le (by decide : 32 ≤ 128)

private theorem lt_pow128_of_lt_pow32 {n : Nat} (h : n < Nat.pow 2 32) : n < Nat.pow 2 128 :=
  Nat.lt_of_lt_of_le h pow32_le_pow128

private theorem bv_toNat_ofNat (w k : Nat) : (BitVec.ofNat w k).toNat = k % Nat.pow 2 w := rfl

private theorem u32Lit_toNat {n : Nat} (hn : n < Nat.pow 2 32) :
    (BitVec.ofNat 128 n).toNat = n := by
  rw [bv_toNat_ofNat, Nat.mod_eq_of_lt (lt_pow128_of_lt_pow32 hn)]

private theorem truncateBits_u32 {n : Nat} (hn : n < Nat.pow 2 32) :
    truncateBits .i32 (BitVec.ofNat 128 n) = BitVec.ofNat 128 n :=
  truncateBits_of_toNat_lt (by rw [u32Lit_toNat hn]; exact hn)

private theorem bv128_bne_self (x : BitVec 128) : (x != x) = false := by
  change (!(x == x)) = false
  have h : (x == x) = true := beq_self_eq_true x
  rw [h]; rfl

private theorem int_ofNat_sub_of_le {a b : Nat} (h : b ≤ a) :
    Int.ofNat a - Int.ofNat b = Int.ofNat (a - b) := by
  have h1 : Int.ofNat a = (a : Int) := rfl
  have h2 : Int.ofNat b = (b : Int) := rfl
  have h3 : Int.ofNat (a - b) = ((a - b : Nat) : Int) := rfl
  rw [h1, h2, h3]; omega

private theorem int_ofNat_not_lt_zero (n : Nat) : ¬ (Int.ofNat n < 0) := by
  change ¬ ((n : Int) < 0); omega

private theorem int_ofNat_lt_pow128 {n : Nat} (h : n < Nat.pow 2 128) :
    ¬ (HPow.hPow (2 : Int) 128 ≤ Int.ofNat n) := by
  have hEq : HPow.hPow (2 : Int) 128 = Int.ofNat (Nat.pow 2 128) := by decide
  rw [hEq]
  intro hle
  exact Nat.not_le_of_lt h (Int.ofNat_le.mp hle)

private theorem u32_val_of_check {v : Val}
    (h : checkValV2 v (.int .i32 false) = true) :
    ∃ n : Nat, n < Nat.pow 2 32 ∧ v = Spec.u32Val n := by
  rcases checkValV2_int_iff.mp h with ⟨bits, rfl, hTr⟩
  have hLt : bits.toNat < Nat.pow 2 32 := by
    rw [← hTr, toNat_truncateBits]
    exact Nat.mod_lt _ (intWidth_modulus_pos .i32)
  refine ⟨bits.toNat, hLt, ?_⟩
  unfold Spec.u32Val
  congr 1; congr 1
  apply bitVec_eq_of_toNat_eq
  rw [u32Lit_toNat hLt]

private theorem checkValV2_u32 {n : Nat} (hn : n < Nat.pow 2 32) :
    checkValV2 (Spec.u32Val n) (.int .i32 false) = true :=
  checkValV2_int_iff.mpr ⟨BitVec.ofNat 128 n, rfl, truncateBits_u32 hn⟩

private theorem checkValV2_bool (b : Bool) : checkValV2 (.bool b) .bool = true := rfl

private theorem checkValV2_ty0 {a b c : Nat}
    (ha : a < Nat.pow 2 32) (hb : b < Nat.pow 2 32) (hc : c < Nat.pow 2 32) :
    checkValV2 (.tuple [Spec.u32Val a, Spec.u32Val b, Spec.u32Val c]) Captured.ty_0 = true := by
  dsimp only [checkValV2, Captured.ty_0, checkValV2List]
  rw [checkValV2_u32 ha, checkValV2_u32 hb, checkValV2_u32 hc]
  rfl

private theorem checkArgs1_elim {v : Val} {rest : List Val} {t : MirTy}
    (h : checkArgsMatchV2 (v :: rest) [t] = true) :
    rest = [] ∧ checkValV2 v t = true := by
  cases rest with
  | nil =>
      have h1 : (checkValV2 v t && true) = true := h
      cases hc : checkValV2 v t with
      | true => exact ⟨rfl, rfl⟩
      | false => rw [hc] at h1; cases h1
  | cons _ _ =>
      have h1 : (checkValV2 v t && false) = true := h
      cases hc : checkValV2 v t <;> rw [hc] at h1 <;> cases h1

private theorem scalar_no_refs_u32 (cm : CallerMemory) (n : Nat) :
    refsStayInCallerMem cm (.int .i32 false) (Spec.u32Val n) = true ∧
    refsValidInMem (entryMemoryWithCaller cm) (.int .i32 false) (Spec.u32Val n) = true ∧
    spansPairwiseDisjoint (valueAccessSpans (entryMemoryWithCaller cm) (.int .i32 false) (Spec.u32Val n)) = true :=
  ⟨rfl, rfl, rfl⟩

private theorem tuple3_u32_no_refs (cm : CallerMemory) (a b c : Nat) :
    refsStayInCallerMem cm Captured.ty_0
      (.tuple [Spec.u32Val a, Spec.u32Val b, Spec.u32Val c]) = true ∧
    refsValidInMem (entryMemoryWithCaller cm) Captured.ty_0
      (.tuple [Spec.u32Val a, Spec.u32Val b, Spec.u32Val c]) = true ∧
    spansPairwiseDisjoint (valueAccessSpans (entryMemoryWithCaller cm) Captured.ty_0
      (.tuple [Spec.u32Val a, Spec.u32Val b, Spec.u32Val c])) = true :=
  ⟨rfl, rfl, rfl⟩

private theorem evalConstLit_u32 {n : Nat} (hn : n < Nat.pow 2 32) :
    evalConstLit (.int .i32 false) (.scalar (BitVec.ofNat 128 n)) = .ok (Spec.u32Val n) := by
  dsimp only [evalConstLit, Spec.u32Val]
  rw [truncateBits_u32 hn, bv128_bne_self]
  rfl

private theorem writePlaceDestV2_local_imm {l l' : List LocalSlot} {m : MemoryState}
    {lid : LocalId} {ty : MirTy} {v : Val} {old : Option Val}
    (hChk : checkValV2 v ty = true)
    (hSlot : Trusted.MirSemantics.getElem? l lid = some (.immediate old))
    (hSet : setElem? l lid (.immediate (some v)) = some l') :
    writePlaceDestV2 l m (.local lid) ty v = .ok (l', m) := by
  dsimp only [writePlaceDestV2]
  rw [ite_bool_false (b := !checkValV2 v ty) (by rw [hChk]; rfl), hSlot]
  dsimp only
  rw [hSet]

private theorem writePlaceV2_local_imm {bodyLocals : List MirTy} {l l' : List LocalSlot}
    {m : MemoryState} {lid : LocalId} {ty : MirTy} {v : Val} {old : Option Val}
    (hChk : checkValV2 v ty = true)
    (hSlot : Trusted.MirSemantics.getElem? l lid = some (.immediate old))
    (hSet : setElem? l lid (.immediate (some v)) = some l') :
    writePlaceV2 bodyLocals l m ⟨lid, []⟩ ty v = .ok (l', m) := by
  dsimp only [writePlaceV2, resolvePlaceDestV2]
  exact writePlaceDestV2_local_imm hChk hSlot hSet

private theorem evalStepV2_storageLive_callers {p : Program} {body : Body} {bb : BasicBlock}
    {f : FrameState} {callers : List FrameState} {l1 : List LocalSlot}
    {cm : CallerMemory} {m m1 : MemoryState} {lid : LocalId} {ty : MirTy} {old : LocalSlot}
    (hBody : activeFrameBody p f = some body)
    (hBB : Trusted.MirSemantics.getElem? body.basicBlocks f.blockIdx = some bb)
    (hStmt : Trusted.MirSemantics.getElem? bb.statements f.stmtIdx = some (.storageLive lid))
    (hTy : Trusted.MirSemantics.getElem? body.locals lid = some ty)
    (hOld : Trusted.MirSemantics.getElem? f.locals lid = some old)
    (hSet : setElem? f.locals lid (liveUninitSlot ty) = some l1)
    (hFree : deallocateLocal m old = .ok m1) :
    evalStepV2 p (stackStateV2 (f :: callers) cm m) =
      .step (stackStateV2 ({ f with stmtIdx := f.stmtIdx + 1, locals := l1 } :: callers) cm m1) :=
  evalStepV2_stmt_callers hBody hBB hStmt (by
    dsimp only [evalStatementV2]
    rw [hTy, hOld]; dsimp only; rw [hSet]; dsimp only; rw [hFree])

private theorem evalStepV2_storageDead_callers {p : Program} {body : Body} {bb : BasicBlock}
    {f : FrameState} {callers : List FrameState} {l1 : List LocalSlot}
    {cm : CallerMemory} {m m1 : MemoryState} {lid : LocalId} {old : LocalSlot}
    (hBody : activeFrameBody p f = some body)
    (hBB : Trusted.MirSemantics.getElem? body.basicBlocks f.blockIdx = some bb)
    (hStmt : Trusted.MirSemantics.getElem? bb.statements f.stmtIdx = some (.storageDead lid))
    (hNotRet : Nat.beq lid 0 = false)
    (hOld : Trusted.MirSemantics.getElem? f.locals lid = some old)
    (hSet : setElem? f.locals lid .dead = some l1)
    (hFree : deallocateLocal m old = .ok m1) :
    evalStepV2 p (stackStateV2 (f :: callers) cm m) =
      .step (stackStateV2 ({ f with stmtIdx := f.stmtIdx + 1, locals := l1 } :: callers) cm m1) :=
  evalStepV2_stmt_callers hBody hBB hStmt (by
    dsimp only [evalStatementV2]
    rw [ite_bool_false (b := Nat.beq lid 0) hNotRet, hOld]; dsimp only; rw [hSet]; dsimp only; rw [hFree])

private theorem evalStepV2_goto_callers {p : Program} {body : Body} {bb : BasicBlock}
    {f : FrameState} {callers : List FrameState} {cm : CallerMemory} {m : MemoryState}
    {target : BasicBlockId}
    (hBody : activeFrameBody p f = some body)
    (hBB : Trusted.MirSemantics.getElem? body.basicBlocks f.blockIdx = some bb)
    (hStmt : Trusted.MirSemantics.getElem? bb.statements f.stmtIdx = none)
    (hEnd : Nat.beq f.stmtIdx bb.statements.length = true)
    (hTerm : bb.terminator = .goto target) :
    evalStepV2 p (stackStateV2 (f :: callers) cm m) =
      .step (stackStateV2 ({ f with blockIdx := target, stmtIdx := 0 } :: callers) cm m) :=
  evalStepV2_term_callers hBody hBB hStmt hEnd (.inl ⟨target, hTerm⟩) (by
    unfold evalTerminatorV2; rw [hTerm]; rfl)

private theorem evalRvalueV2_binOp_move_const {bodyLocals : List MirTy} {l l1 : List LocalSlot}
    {m : MemoryState} {ty srcTy : MirTy} {w : IntWidth} {s : Bool} {op : BinOp} {lid : LocalId}
    {bits : BitVec 128} {v1 v2 res : Val}
    (hNotOff : op ≠ .offset)
    (hLocTy : Trusted.MirSemantics.getElem? bodyLocals lid = some srcTy)
    (hSup : isSupportedV2LocalTy srcTy = true)
    (hSlot : Trusted.MirSemantics.getElem? l lid = some (.immediate (some v1)))
    (hSet : setElem? l lid (liveUninitSlot srcTy) = some l1)
    (hPrim1 : isPrimitiveReadableTy srcTy = true)
    (hLit : evalConstLit (.int w s) (.scalar bits) = .ok v2)
    (hOp : evalBinOp op v1 v2 = .ok res) :
    evalRvalueV2 bodyLocals l m ty
      (.binaryOp op (.move ⟨lid, []⟩) (.constant ⟨.int w s, .scalar bits⟩)) [] = .ok (res, l1, m) := by
  have hLhs : evalPrimitiveOperandV2 bodyLocals l m (.move ⟨lid, []⟩) = .ok (v1, l1, m) := by
    dsimp only [evalPrimitiveOperandV2, evalOperandToSlotV2, readPlaceV2]
    rw [hLocTy, hSlot]; dsimp only
    rw [ite_bool_false (b := !isSupportedV2LocalTy srcTy) (by rw [hSup]; rfl)]
    simp only [↓reduceIte]; rw [hSet]; dsimp only
    rw [ite_bool_false (b := !isPrimitiveReadableTy srcTy) (by rw [hPrim1]; rfl)]
  have hRhs : evalPrimitiveOperandV2 bodyLocals l1 m (.constant ⟨.int w s, .scalar bits⟩) = .ok (v2, l1, m) := by
    dsimp only [evalPrimitiveOperandV2, evalOperandToSlotV2]; rw [hLit]; rfl
  cases op
  all_goals first
    | exact absurd rfl hNotOff
    | (dsimp only [evalRvalueV2]; rw [hLhs]; dsimp only; rw [hRhs]; dsimp only; rw [hOp])

private theorem evalRvalueV2_binOp_const_move {bodyLocals : List MirTy} {l l1 : List LocalSlot}
    {m : MemoryState} {ty srcTy : MirTy} {w : IntWidth} {s : Bool} {op : BinOp} {lid : LocalId}
    {bits : BitVec 128} {v1 v2 res : Val}
    (hNotOff : op ≠ .offset)
    (hLit : evalConstLit (.int w s) (.scalar bits) = .ok v1)
    (hLocTy : Trusted.MirSemantics.getElem? bodyLocals lid = some srcTy)
    (hSup : isSupportedV2LocalTy srcTy = true)
    (hSlot : Trusted.MirSemantics.getElem? l lid = some (.immediate (some v2)))
    (hSet : setElem? l lid (liveUninitSlot srcTy) = some l1)
    (hPrim2 : isPrimitiveReadableTy srcTy = true)
    (hOp : evalBinOp op v1 v2 = .ok res) :
    evalRvalueV2 bodyLocals l m ty
      (.binaryOp op (.constant ⟨.int w s, .scalar bits⟩) (.move ⟨lid, []⟩)) [] = .ok (res, l1, m) := by
  have hLhs : evalPrimitiveOperandV2 bodyLocals l m (.constant ⟨.int w s, .scalar bits⟩) = .ok (v1, l, m) := by
    dsimp only [evalPrimitiveOperandV2, evalOperandToSlotV2]; rw [hLit]; rfl
  have hRhs : evalPrimitiveOperandV2 bodyLocals l m (.move ⟨lid, []⟩) = .ok (v2, l1, m) := by
    dsimp only [evalPrimitiveOperandV2, evalOperandToSlotV2, readPlaceV2]
    rw [hLocTy, hSlot]; dsimp only
    rw [ite_bool_false (b := !isSupportedV2LocalTy srcTy) (by rw [hSup]; rfl)]
    simp only [↓reduceIte]; rw [hSet]; dsimp only
    rw [ite_bool_false (b := !isPrimitiveReadableTy srcTy) (by rw [hPrim2]; rfl)]
  cases op
  all_goals first
    | exact absurd rfl hNotOff
    | (dsimp only [evalRvalueV2]; rw [hLhs]; dsimp only; rw [hRhs]; dsimp only; rw [hOp])

private theorem evalRvalueV2_binOp_move_move {bodyLocals : List MirTy} {l l1 l2 : List LocalSlot}
    {m : MemoryState} {ty t1 t2 : MirTy} {op : BinOp} {id1 id2 : LocalId} {v1 v2 res : Val}
    (hNotOff : op ≠ .offset)
    (hTy1 : Trusted.MirSemantics.getElem? bodyLocals id1 = some t1)
    (hSup1 : isSupportedV2LocalTy t1 = true)
    (hSlot1 : Trusted.MirSemantics.getElem? l id1 = some (.immediate (some v1)))
    (hSet1 : setElem? l id1 (liveUninitSlot t1) = some l1)
    (hPrim1 : isPrimitiveReadableTy t1 = true)
    (hTy2 : Trusted.MirSemantics.getElem? bodyLocals id2 = some t2)
    (hSup2 : isSupportedV2LocalTy t2 = true)
    (hSlot2 : Trusted.MirSemantics.getElem? l1 id2 = some (.immediate (some v2)))
    (hSet2 : setElem? l1 id2 (liveUninitSlot t2) = some l2)
    (hPrim2 : isPrimitiveReadableTy t2 = true)
    (hOp : evalBinOp op v1 v2 = .ok res) :
    evalRvalueV2 bodyLocals l m ty
      (.binaryOp op (.move ⟨id1, []⟩) (.move ⟨id2, []⟩)) [] = .ok (res, l2, m) := by
  have hLhs : evalPrimitiveOperandV2 bodyLocals l m (.move ⟨id1, []⟩) = .ok (v1, l1, m) := by
    dsimp only [evalPrimitiveOperandV2, evalOperandToSlotV2, readPlaceV2]
    rw [hTy1, hSlot1]; dsimp only
    rw [ite_bool_false (b := !isSupportedV2LocalTy t1) (by rw [hSup1]; rfl)]
    simp only [↓reduceIte]; rw [hSet1]; dsimp only
    rw [ite_bool_false (b := !isPrimitiveReadableTy t1) (by rw [hPrim1]; rfl)]
  have hRhs : evalPrimitiveOperandV2 bodyLocals l1 m (.move ⟨id2, []⟩) = .ok (v2, l2, m) := by
    dsimp only [evalPrimitiveOperandV2, evalOperandToSlotV2, readPlaceV2]
    rw [hTy2, hSlot2]; dsimp only
    rw [ite_bool_false (b := !isSupportedV2LocalTy t2) (by rw [hSup2]; rfl)]
    simp only [↓reduceIte]; rw [hSet2]; dsimp only
    rw [ite_bool_false (b := !isPrimitiveReadableTy t2) (by rw [hPrim2]; rfl)]
  cases op
  all_goals first
    | exact absurd rfl hNotOff
    | (dsimp only [evalRvalueV2]; rw [hLhs]; dsimp only; rw [hRhs]; dsimp only; rw [hOp])

private theorem evalRvalueV2_not_move {bodyLocals : List MirTy} {l l1 : List LocalSlot}
    {m : MemoryState} {ty srcTy : MirTy} {lid : LocalId} {v1 res : Val}
    (hLocTy : Trusted.MirSemantics.getElem? bodyLocals lid = some srcTy)
    (hSup : isSupportedV2LocalTy srcTy = true)
    (hSlot : Trusted.MirSemantics.getElem? l lid = some (.immediate (some v1)))
    (hSet : setElem? l lid (liveUninitSlot srcTy) = some l1)
    (hPrim : isPrimitiveReadableTy srcTy = true)
    (hOp : evalUnOp .not v1 = .ok res) :
    evalRvalueV2 bodyLocals l m ty (.unaryOp .not (.move ⟨lid, []⟩)) [] = .ok (res, l1, m) := by
  have hLhs : evalPrimitiveOperandV2 bodyLocals l m (.move ⟨lid, []⟩) = .ok (v1, l1, m) := by
    dsimp only [evalPrimitiveOperandV2, evalOperandToSlotV2, readPlaceV2]
    rw [hLocTy, hSlot]; dsimp only
    rw [ite_bool_false (b := !isSupportedV2LocalTy srcTy) (by rw [hSup]; rfl)]
    simp only [↓reduceIte]; rw [hSet]; dsimp only
    rw [ite_bool_false (b := !isPrimitiveReadableTy srcTy) (by rw [hPrim]; rfl)]
  dsimp only [evalRvalueV2]
  rw [hLhs]; dsimp only; rw [hOp]

private theorem evalRvalueV2_agg_ty0 {bodyLocals : List MirTy} {l l1 l2 l3 : List LocalSlot}
    {m : MemoryState} {id1 id2 id3 : LocalId} {a b c : Nat}
    (ha : a < Nat.pow 2 32) (hb : b < Nat.pow 2 32) (hc : c < Nat.pow 2 32)
    (hTy1 : Trusted.MirSemantics.getElem? bodyLocals id1 = some (.int .i32 false))
    (hSlot1 : Trusted.MirSemantics.getElem? l id1 = some (.immediate (some (Spec.u32Val a))))
    (hSet1 : setElem? l id1 (.immediate none) = some l1)
    (hTy2 : Trusted.MirSemantics.getElem? bodyLocals id2 = some (.int .i32 false))
    (hSlot2 : Trusted.MirSemantics.getElem? l1 id2 = some (.immediate (some (Spec.u32Val b))))
    (hSet2 : setElem? l1 id2 (.immediate none) = some l2)
    (hTy3 : Trusted.MirSemantics.getElem? bodyLocals id3 = some (.int .i32 false))
    (hSlot3 : Trusted.MirSemantics.getElem? l2 id3 = some (.immediate (some (Spec.u32Val c))))
    (hSet3 : setElem? l2 id3 (.immediate none) = some l3) :
    evalRvalueV2 bodyLocals l m Captured.ty_0
      (.aggregateStruct Captured.ty_0 [.move ⟨id1, []⟩, .move ⟨id2, []⟩, .move ⟨id3, []⟩]) [] =
      .ok (.tuple [Spec.u32Val a, Spec.u32Val b, Spec.u32Val c], l3, m) := by
  have hArgs : evalArgOperandsV2 bodyLocals l m [.move ⟨id1, []⟩, .move ⟨id2, []⟩, .move ⟨id3, []⟩] =
      .ok ([(.int .i32 false, Spec.u32Val a), (.int .i32 false, Spec.u32Val b),
            (.int .i32 false, Spec.u32Val c)], l3, m) := by
    dsimp only [evalArgOperandsV2, evalOperandToSlotV2, readPlaceV2]
    rw [hTy1, hSlot1]
    dsimp only [isSupportedV2LocalTy, liveUninitSlot]
    simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    rw [hSet1]; dsimp only
    rw [hTy2, hSlot2]
    dsimp only [isSupportedV2LocalTy, liveUninitSlot]
    simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    rw [hSet2]; dsimp only
    rw [hTy3, hSlot3]
    dsimp only [isSupportedV2LocalTy, liveUninitSlot]
    simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    rw [hSet3]
  dsimp only [evalRvalueV2]
  rw [hArgs]
  dsimp only [Captured.ty_0]
  have hCond1 : (!(MirTy.struct_ { id := 670528884, size := 12, alignLog2 := 2, fieldOffsets := [0, 4, 8] }
      [MirTy.int IntWidth.i32 false, MirTy.int IntWidth.i32 false, MirTy.int IntWidth.i32 false]).beq
      (MirTy.struct_ { id := 670528884, size := 12, alignLog2 := 2, fieldOffsets := [0, 4, 8] }
      [MirTy.int IntWidth.i32 false, MirTy.int IntWidth.i32 false, MirTy.int IntWidth.i32 false])) = false := rfl
  have hCond2 : (!typedArgsMatchV2
      [(MirTy.int IntWidth.i32 false, Spec.u32Val a),
       (MirTy.int IntWidth.i32 false, Spec.u32Val b),
       (MirTy.int IntWidth.i32 false, Spec.u32Val c)]
      [MirTy.int IntWidth.i32 false, MirTy.int IntWidth.i32 false, MirTy.int IntWidth.i32 false] ||
      !checkValV2List
        (argValues
          [(MirTy.int IntWidth.i32 false, Spec.u32Val a),
           (MirTy.int IntWidth.i32 false, Spec.u32Val b),
           (MirTy.int IntWidth.i32 false, Spec.u32Val c)])
        [MirTy.int IntWidth.i32 false, MirTy.int IntWidth.i32 false, MirTy.int IntWidth.i32 false]) = false := by
    dsimp only [argValues, typedArgsMatchV2, checkValV2List]
    rw [checkValV2_u32 ha, checkValV2_u32 hb, checkValV2_u32 hc]; rfl
  rw [ite_bool_false hCond1, ite_bool_false hCond2]
  rfl

/-! ## Scalar Operation Lemmas -/

private theorem land_u32_lt {a b : Nat} (ha : a < Nat.pow 2 32) (hb : b < Nat.pow 2 32) :
    Nat.land a b < Nat.pow 2 32 := by
  have h1 : (BitVec.ofNat 32 a &&& BitVec.ofNat 32 b).toNat =
      Nat.land (a % Nat.pow 2 32) (b % Nat.pow 2 32) := rfl
  rw [Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb] at h1
  rw [← h1]
  exact (BitVec.ofNat 32 a &&& BitVec.ofNat 32 b).isLt

private theorem lor_u32_lt {a b : Nat} (ha : a < Nat.pow 2 32) (hb : b < Nat.pow 2 32) :
    Nat.lor a b < Nat.pow 2 32 := by
  have h1 : (BitVec.ofNat 32 a ||| BitVec.ofNat 32 b).toNat =
      Nat.lor (a % Nat.pow 2 32) (b % Nat.pow 2 32) := rfl
  rw [Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb] at h1
  rw [← h1]
  exact (BitVec.ofNat 32 a ||| BitVec.ofNat 32 b).isLt

private theorem evalBinOp_u32_eq {a b : Nat} (ha : a < Nat.pow 2 32) (hb : b < Nat.pow 2 32) :
    evalBinOp .eq (Spec.u32Val a) (Spec.u32Val b) = .ok (.bool (decide (a = b))) := by
  unfold Spec.u32Val
  rw [(evalBinOp_cmp_eq .i32 false _ _).1,
    decodeScalar_unsigned_of_lt (by rw [u32Lit_toNat ha]; exact ha),
    decodeScalar_unsigned_of_lt (by rw [u32Lit_toNat hb]; exact hb),
    u32Lit_toNat ha, u32Lit_toNat hb]
  congr 1; congr 1
  cases h : decide (a = b) with
  | true =>
      have hab : a = b := of_decide_eq_true h
      subst hab; exact decide_eq_true rfl
  | false =>
      have hne : a ≠ b := of_decide_eq_false h
      exact decide_eq_false (fun heq => hne (Int.ofNat.inj heq))

private theorem evalBinOp_u32_add {a b : Nat} (ha : a < Nat.pow 2 32) (hb : b < Nat.pow 2 32) :
    evalBinOp .add (Spec.u32Val a) (Spec.u32Val b) =
      .ok (Spec.u32Val ((a + b) % Nat.pow 2 32)) := by
  unfold Spec.u32Val
  rw [evalBinOp_add_unsigned_eq .i32 (by rw [u32Lit_toNat ha]; exact ha)
    (by rw [u32Lit_toNat hb]; exact hb),
    u32Lit_toNat ha, u32Lit_toNat hb]
  rfl

private theorem evalBinOp_u32_shl_one {sh : Nat} (hsh : sh < Nat.pow 2 32) :
    evalBinOp .shl (Spec.u32Val 1) (Spec.u32Val sh) = .ok (Spec.u32Val (Nat.pow 2 (sh % 32))) := by
  have h1 : (1 : Nat) < Nat.pow 2 32 := by rw [pow2_32]; decide
  unfold Spec.u32Val
  rw [evalBinOp_shl_unsigned_eq .i32 .i32
    (by rw [u32Lit_toNat h1]; exact h1) (by rw [u32Lit_toNat hsh]; exact hsh),
    u32Lit_toNat h1, u32Lit_toNat hsh]
  change Except.ok (Spec.u32Val ((Nat.shiftLeft 1 (sh % 32)) % (Nat.pow 2 32))) =
    Except.ok (Spec.u32Val (Nat.pow 2 (sh % 32)))
  rw [nat_shiftLeft_one, Nat.mod_eq_of_lt (nat_pow_lt (Nat.mod_lt sh (by decide : 0 < 32)))]

private theorem evalBinOp_u32_bitAnd {a b : Nat} (ha : a < Nat.pow 2 32) (hb : b < Nat.pow 2 32) :
    evalBinOp .bitAnd (Spec.u32Val a) (Spec.u32Val b) = .ok (Spec.u32Val (Nat.land a b)) := by
  unfold Spec.u32Val
  rw [evalBinOp_bitAnd_eq .i32 false _ _ (by rw [u32Lit_toNat ha]; exact ha)
    (by rw [u32Lit_toNat hb]; exact hb),
    u32Lit_toNat ha, u32Lit_toNat hb, truncateBits_u32 (land_u32_lt ha hb)]

private theorem bvOfInt_negSucc_mod32 (k a : Nat) (hk : 0 < k) (ha : a < Nat.pow 2 32) :
    (bvOfInt (k + 32) (Int.negSucc a)).toNat % Nat.pow 2 32 = 4294967295 - a := by
  have hResLt : 4294967295 - a < Nat.pow 2 32 := by rw [pow2_32] at ha ⊢; omega
  have hGt : Nat.pow 2 32 < Nat.pow 2 (k + 32) := nat_pow_lt (by omega)
  have haLt : a < Nat.pow 2 (k + 32) := Nat.lt_trans ha hGt
  have ha1Lt : a + 1 < Nat.pow 2 (k + 32) := by omega
  dsimp only [bvOfInt, intEmod, Int.natAbs]
  rw [bv_toNat_ofNat]
  have hModA : Nat.mod a (Nat.pow 2 (k + 32)) = a := Nat.mod_eq_of_lt haLt
  rw [hModA]
  have hSubNat : (Int.subNatNat (Nat.pow 2 (k + 32)) (Nat.succ a)).toNat = Nat.pow 2 (k + 32) - (a + 1) := by
    dsimp only [Int.subNatNat]
    rw [Nat.sub_eq_zero_of_le (Nat.le_of_lt ha1Lt)]
    rfl
  rw [hSubNat, Nat.mod_eq_of_lt (Nat.sub_lt (nat_pow_pos (k + 32)) (Nat.succ_pos a))]
  have hSplit : Nat.pow 2 (k + 32) = Nat.pow 2 k * Nat.pow 2 32 := nat_pow_add k 32
  have hPk : 1 ≤ Nat.pow 2 k := nat_pow_pos k
  have hMulGe : Nat.pow 2 32 ≤ Nat.pow 2 k * Nat.pow 2 32 := Nat.le_mul_of_pos_left _ hPk
  have hMod : Nat.pow 2 (k + 32) - (a + 1) = (4294967295 - a) + (Nat.pow 2 k - 1) * Nat.pow 2 32 := by
    rw [hSplit, Nat.sub_mul, Nat.one_mul]
    rw [pow2_32] at ha hMulGe ⊢
    omega
  rw [hMod, Nat.add_mul_mod_self_right]
  exact Nat.mod_eq_of_lt hResLt

private theorem evalUnOp_not_u32 {a : Nat} (ha : a < Nat.pow 2 32) :
    evalUnOp .not (Spec.u32Val a) = .ok (Spec.u32Val (4294967295 - a)) := by
  dsimp only [evalUnOp, Spec.u32Val]
  rw [decodeScalar_unsigned_of_lt (by rw [u32Lit_toNat ha]; exact ha), u32Lit_toNat ha]
  dsimp only [intNot, truncateScalar]
  simp only [Bool.false_eq_true, ↓reduceIte]
  have hResLt : 4294967295 - a < Nat.pow 2 32 := by rw [pow2_32] at ha ⊢; omega
  have hBvEq : truncateBits .i32 (bvOfInt 128 (Int.negSucc a)) = BitVec.ofNat 128 (4294967295 - a) := by
    apply bitVec_eq_of_toNat_eq
    rw [toNat_truncateBits, u32Lit_toNat hResLt]
    exact bvOfInt_negSucc_mod32 96 a (by decide) ha
  rw [hBvEq]

private theorem leadingZerosFrom_le (x n : Nat) : leadingZerosFrom x n ≤ n := by
  induction n with
  | zero => exact Nat.le_refl 0
  | succ k ih =>
      dsimp only [leadingZerosFrom]
      cases Nat.beq (Nat.land (Nat.shiftRight x k) 1) 1 with
      | true => simp only [↓reduceIte]; exact Nat.zero_le _
      | false => simp only [Bool.false_eq_true, ↓reduceIte]; omega

private theorem execCoreCall_leadingZeros_u32 (m : MemoryState) {a : Nat} (ha : a < Nat.pow 2 32) :
    execCoreCallWithMemOutcome m (.numLeadingZeros .i32 false)
      [(.int .i32 false, Spec.u32Val a)] (.int .i32 false) =
      .ok (Spec.u32Val (leadingZerosFrom a 32)) m := by
  dsimp only [execCoreCallWithMemOutcome, execCoreContractOpOutcome,
    execCoreContractOpInfallible, CoreCallOutcome.ofExcept, IntWidth.bitWidth,
    IntWidth.byteSize, Spec.u32Val]
  rw [ite_bool_false (b := (!IntWidth.beq .i32 .i32 || !(false == false) ||
      !MirTy.beq (.int .i32 false) (.int .i32 false))) rfl]
  rw [truncateBits_u32 ha, u32Lit_toNat ha]
  have hLzLe : leadingZerosFrom a 32 ≤ 32 := leadingZerosFrom_le a 32
  have hLzLt : leadingZerosFrom a 32 < Nat.pow 2 32 := by rw [pow2_32]; omega
  rw [truncateBits_u32 hLzLt]

private theorem saturateScalar_u32_sub {a b : Nat} (ha : a < Nat.pow 2 32) :
    saturateScalar .i32 false (Int.ofNat a - Int.ofNat b) =
      .ok ⟨.i32, false, BitVec.ofNat 128 (a - b)⟩ := by
  dsimp only [saturateScalar, truncateScalarWithHostOverflow]
  rw [truncateScalar_unsigned_eq]
  dsimp only [intHostOverflow]
  cases hle : decide (b ≤ a) with
  | true =>
      have hB : b ≤ a := of_decide_eq_true hle
      rw [int_ofNat_sub_of_le hB]
      have hLt32 : a - b < Nat.pow 2 32 := by omega
      have hLt128 : a - b < Nat.pow 2 128 := lt_pow128_of_lt_pow32 hLt32
      have hBv : bvOfInt 128 (Int.ofNat (a - b)) = BitVec.ofNat 128 (a - b) := by
        apply bitVec_eq_of_toNat_eq
        rw [bvOfInt_ofNat_toNat, u32Lit_toNat hLt32]
        change (a - b) % Nat.pow 2 128 = a - b
        exact Nat.mod_eq_of_lt hLt128
      rw [hBv, truncateBits_u32 hLt32, bv128_bne_self]
      rw [decide_eq_false (int_ofNat_not_lt_zero (a - b)),
          decide_eq_false (int_ofNat_lt_pow128 hLt128)]
      rfl
  | false =>
      have hLt : a < b := Nat.lt_of_not_le (of_decide_eq_false hle)
      have hZero : a - b = 0 := Nat.sub_eq_zero_of_le (Nat.le_of_lt hLt)
      rw [hZero]
      have hNeg : decide (Int.ofNat a - Int.ofNat b < 0) = true := by
        apply decide_eq_true
        change (a : Int) - (b : Int) < 0
        omega
      rw [hNeg]
      rfl

private theorem execCoreCall_satSub_u32 (m : MemoryState) {a b : Nat}
    (ha : a < Nat.pow 2 32) (hb : b < Nat.pow 2 32) :
    execCoreCallWithMemOutcome m (.numSaturatingSub .i32 false)
      [(.int .i32 false, Spec.u32Val a), (.int .i32 false, Spec.u32Val b)]
      (.int .i32 false) =
      .ok (Spec.u32Val (a - b)) m := by
  dsimp only [execCoreCallWithMemOutcome, execCoreContractOpOutcome,
    execCoreContractOpInfallible, CoreCallOutcome.ofExcept, Spec.u32Val]
  rw [ite_bool_false (b := (!IntWidth.beq .i32 .i32 || !IntWidth.beq .i32 .i32 ||
      !(false == false) || !(false == false) ||
      !MirTy.beq (.int .i32 false) (.int .i32 false))) rfl]
  rw [decodeScalar_unsigned_of_lt (by rw [u32Lit_toNat ha]; exact ha),
      decodeScalar_unsigned_of_lt (by rw [u32Lit_toNat hb]; exact hb),
      u32Lit_toNat ha, u32Lit_toNat hb, saturateScalar_u32_sub ha]

/-! ## Mathematical Theory of `leadingZerosFrom`, `chunkCap`, and Bit-Clearing -/

private theorem land_one_eq_mod_two (m : Nat) : Nat.land m 1 = m % 2 :=
  Anneal.NatBitwise.land_two_pow_sub_one_eq_mod m 1

private theorem land_shiftRight_one_eq {x k : Nat} :
    Nat.land (Nat.shiftRight x k) 1 = (x / Nat.pow 2 k) % 2 := by
  have hSr : Nat.shiftRight x k = x / Nat.pow 2 k := by
    change x >>> k = x / (2 ^ k)
    exact Nat.shiftRight_eq_div_pow x k
  rw [hSr]
  exact land_one_eq_mod_two (x / Nat.pow 2 k)

private theorem leadingZerosFrom_zero (n : Nat) : leadingZerosFrom 0 n = n := by
  induction n with
  | zero => rfl
  | succ k ih =>
      dsimp only [leadingZerosFrom]
      rw [land_shiftRight_one_eq, Nat.zero_div, Nat.zero_mod]
      dsimp only [Nat.beq]
      simp only [Bool.false_eq_true, ↓reduceIte]
      omega

private theorem leadingZerosFrom_pos_bounds {x n : Nat} (hPos : 0 < x) (hLt : x < Nat.pow 2 n) :
    leadingZerosFrom x n < n ∧
    Nat.pow 2 (n - 1 - leadingZerosFrom x n) ≤ x ∧
    x < Nat.pow 2 (n - leadingZerosFrom x n) := by
  induction n with
  | zero =>
      change x < 1 at hLt
      omega
  | succ k ih =>
      dsimp only [leadingZerosFrom]
      rw [land_shiftRight_one_eq]
      have hPowSucc : Nat.pow 2 (k + 1) = 2 * Nat.pow 2 k := by
        rw [nat_pow_succ, Nat.mul_comm]
      cases hGe : decide (Nat.pow 2 k ≤ x) with
      | true =>
          have h1 : Nat.pow 2 k ≤ x := of_decide_eq_true hGe
          have hDiv : x / Nat.pow 2 k = 1 := by
            apply Nat.div_eq_of_lt_le <;> omega
          rw [hDiv, Nat.mod_eq_of_lt (by decide : 1 < 2)]
          simp only [Nat.beq_refl, ↓reduceIte]
          refine ⟨Nat.zero_lt_succ k, ?_, hLt⟩
          simp only [Nat.add_sub_cancel, Nat.sub_zero]
          exact h1
      | false =>
          have hSmall : x < Nat.pow 2 k := Nat.lt_of_not_le (of_decide_eq_false hGe)
          have hDiv : x / Nat.pow 2 k = 0 := Nat.div_eq_of_lt hSmall
          rw [hDiv, Nat.zero_mod]
          dsimp only [Nat.beq]
          simp only [Bool.false_eq_true, ↓reduceIte]
          rcases ih hSmall with ⟨hLzLt, hLo, hHi⟩
          refine ⟨by omega, ?_, ?_⟩
          · have hE1 : k + 1 - 1 - (1 + leadingZerosFrom x k) = k - 1 - leadingZerosFrom x k := by omega
            rw [hE1]; exact hLo
          · have hE2 : k + 1 - (1 + leadingZerosFrom x k) = k - leadingZerosFrom x k := by omega
            rw [hE2]; exact hHi

private theorem leadingZerosFrom_eq_of_bounds {x n k : Nat}
    (hk : k < n) (hLo : Nat.pow 2 (n - 1 - k) ≤ x) (hHi : x < Nat.pow 2 (n - k)) :
    leadingZerosFrom x n = k := by
  have hPos : 0 < x := Nat.lt_of_lt_of_le (nat_pow_pos _) hLo
  have hLtN : x < Nat.pow 2 n :=
    Nat.lt_of_lt_of_le hHi (nat_pow_le (by omega))
  rcases leadingZerosFrom_pos_bounds hPos hLtN with ⟨hLzLt, hLzLo, hLzHi⟩
  cases hEq : decide (leadingZerosFrom x n = k) with
  | true => exact of_decide_eq_true hEq
  | false =>
      have hNe : leadingZerosFrom x n ≠ k := of_decide_eq_false hEq
      cases hLt : decide (leadingZerosFrom x n < k) with
      | true =>
          have hL : leadingZerosFrom x n < k := of_decide_eq_true hLt
          have hPow : Nat.pow 2 (n - k) ≤ Nat.pow 2 (n - 1 - leadingZerosFrom x n) :=
            nat_pow_le (by omega)
          omega
      | false =>
          have hG : k < leadingZerosFrom x n := by
            have := Nat.le_of_not_lt (of_decide_eq_false hLt); omega
          have hPow : Nat.pow 2 (n - leadingZerosFrom x n) ≤ Nat.pow 2 (n - 1 - k) :=
            nat_pow_le (by omega)
          omega

private theorem land_clear_bit_of_lt {i k : Nat} (hi : i < Nat.pow 2 k) (hk : k < 32) :
    Nat.land i (4294967295 - Nat.pow 2 k) = i := by
  have hi32 : i < Nat.pow 2 32 := Nat.lt_trans hi (nat_pow_lt hk)
  have hMask32 : 4294967295 - Nat.pow 2 k < Nat.pow 2 32 := by rw [pow2_32]; omega
  have hLand32 : Nat.land i (4294967295 - Nat.pow 2 k) < Nat.pow 2 32 := land_u32_lt hi32 hMask32
  have hEq : BitVec.ofNat 32 (Nat.land i (4294967295 - Nat.pow 2 k)) = BitVec.ofNat 32 i := by
    apply Anneal.BitVec.eq_of_testBit_eq
    intro j hj
    rw [bv_toNat_ofNat, Nat.mod_eq_of_lt hLand32, bv_toNat_ofNat, Nat.mod_eq_of_lt hi32,
      Anneal.NatBitwise.testBit_land]
    cases hjk : decide (j < k) with
    | true =>
        have hJltK : j < k := of_decide_eq_true hjk
        have hMaskBit : (4294967295 - Nat.pow 2 k).testBit j = true := by
          rw [Anneal.NatBitwise.testBit_eq]
          have hPowDiv : Nat.pow 2 k = Nat.pow 2 (k - j) * Nat.pow 2 j := by
            rw [← nat_pow_add, Nat.sub_add_cancel (by omega)]
          have hEven : (Nat.pow 2 (k - j)) % 2 = 0 := by
            have hSub : k - j = (k - j - 1) + 1 := by omega
            rw [hSub, nat_pow_succ, Nat.mul_mod_left]
          have hP32 : Nat.pow 2 32 = Nat.pow 2 (32 - j) * Nat.pow 2 j := by
            rw [← nat_pow_add, Nat.sub_add_cancel (by omega)]
          have hPos1 : 1 ≤ Nat.pow 2 (32 - j) := nat_pow_pos _
          have hPos2 : 1 ≤ Nat.pow 2 j := nat_pow_pos _
          have hFull : 4294967295 = (Nat.pow 2 (32 - j) - 1) * Nat.pow 2 j + (Nat.pow 2 j - 1) := by
            have hMulGe : Nat.pow 2 j ≤ Nat.pow 2 (32 - j) * Nat.pow 2 j :=
              Nat.le_mul_of_pos_left _ hPos1
            rw [pow2_32] at hP32
            rw [Nat.sub_mul, Nat.one_mul]; omega
          have hLe : Nat.pow 2 (k - j) ≤ Nat.pow 2 (32 - j) - 1 := by
            have := nat_pow_lt (show k - j < 32 - j by omega); omega
          have hDiv : (4294967295 - Nat.pow 2 k) / Nat.pow 2 j =
              (Nat.pow 2 (32 - j) - 1) - Nat.pow 2 (k - j) := by
            have hMulLe : Nat.pow 2 (k - j) * Nat.pow 2 j ≤ (Nat.pow 2 (32 - j) - 1) * Nat.pow 2 j :=
              Nat.mul_le_mul_right _ hLe
            have hStep : 4294967295 - Nat.pow 2 k =
                (Nat.pow 2 j - 1) + ((Nat.pow 2 (32 - j) - 1) - Nat.pow 2 (k - j)) * Nat.pow 2 j := by
              rw [Nat.sub_mul, ← hPowDiv]; omega
            rw [hStep, Nat.add_mul_div_right _ _ (nat_pow_pos j),
              Nat.div_eq_of_lt (by omega), Nat.zero_add]
          change decide (((4294967295 - Nat.pow 2 k) / Nat.pow 2 j) % 2 = 1) = true
          rw [hDiv]
          have hOddFull : (Nat.pow 2 (32 - j) - 1) % 2 = 1 := by
            have hEq2 : Nat.pow 2 (32 - j) = 2 * Nat.pow 2 (32 - j - 1) := by
              have hSub : 32 - j = (32 - j - 1) + 1 := by omega
              conv => lhs; rw [hSub, nat_pow_succ, Nat.mul_comm]
            have hPos : 1 ≤ Nat.pow 2 (32 - j - 1) := nat_pow_pos _
            omega
          exact decide_eq_true (by omega)
        rw [hMaskBit, Bool.and_true]
    | false =>
        have hKleJ : k ≤ j := Nat.le_of_not_lt (of_decide_eq_false hjk)
        have hiBit : i.testBit j = false :=
          Anneal.NatBitwise.testBit_eq_false_of_lt (Nat.lt_of_lt_of_le hi (nat_pow_le hKleJ))
        rw [hiBit, Bool.false_and]
  have hTo := congrArg BitVec.toNat hEq
  rw [bv_toNat_ofNat, Nat.mod_eq_of_lt hLand32, bv_toNat_ofNat, Nat.mod_eq_of_lt hi32] at hTo
  exact hTo

private theorem land_clear_bit_of_ge {i k : Nat} (hk : k < 32)
    (hLo : Nat.pow 2 k ≤ i) (hHi : i < Nat.pow 2 (k + 1)) :
    Nat.land i (4294967295 - Nat.pow 2 k) = i - Nat.pow 2 k := by
  have hSubLt : i - Nat.pow 2 k < Nat.pow 2 k := by
    rw [nat_pow_succ, Nat.mul_comm] at hHi; omega
  have hSum : i = (i - Nat.pow 2 k) + Nat.pow 2 k := by omega
  have hi32 : i < Nat.pow 2 32 := Nat.lt_of_lt_of_le hHi (nat_pow_le (by omega))
  have hPow32 : Nat.pow 2 k < Nat.pow 2 32 := nat_pow_lt hk
  have hSub32 : i - Nat.pow 2 k < Nat.pow 2 32 := Nat.lt_trans hSubLt hPow32
  have hLor : Nat.lor (i - Nat.pow 2 k) (Nat.pow 2 k) = i := by
    have hLor32 : Nat.lor (i - Nat.pow 2 k) (Nat.pow 2 k) < Nat.pow 2 32 := lor_u32_lt hSub32 hPow32
    have hEq : BitVec.ofNat 32 (Nat.lor (i - Nat.pow 2 k) (Nat.pow 2 k)) = BitVec.ofNat 32 i := by
      apply Anneal.BitVec.eq_of_testBit_eq
      intro j hj
      rw [bv_toNat_ofNat, Nat.mod_eq_of_lt hLor32, bv_toNat_ofNat, Nat.mod_eq_of_lt hi32,
        Anneal.NatBitwise.testBit_lor, Anneal.NatBitwise.testBit_two_pow]
      cases hjk : decide (j < k) with
      | true =>
          have hJltK : j < k := of_decide_eq_true hjk
          have hPowDiv : Nat.pow 2 k = Nat.pow 2 (k - j) * Nat.pow 2 j := by
            rw [← nat_pow_add, Nat.sub_add_cancel (by omega)]
          have hEven : Nat.pow 2 (k - j) % 2 = 0 := by
            have hSub : k - j = (k - j - 1) + 1 := by omega
            rw [hSub, nat_pow_succ, Nat.mul_mod_left]
          rw [decide_eq_false (by omega), Bool.or_false, Anneal.NatBitwise.testBit_eq,
            Anneal.NatBitwise.testBit_eq]
          have hDivAdd : i / Nat.pow 2 j = (i - Nat.pow 2 k) / Nat.pow 2 j + Nat.pow 2 (k - j) := by
            have hStep : i = (i - Nat.pow 2 k) + Nat.pow 2 (k - j) * Nat.pow 2 j := by
              rw [← hPowDiv]; exact hSum
            have hAdd := Nat.add_mul_div_right (i - Nat.pow 2 k) (Nat.pow 2 (k - j)) (nat_pow_pos j)
            rw [← hStep] at hAdd
            exact hAdd
          change decide (((i - Nat.pow 2 k) / Nat.pow 2 j) % 2 = 1) = decide ((i / Nat.pow 2 j) % 2 = 1)
          rw [hDivAdd, Nat.add_mod, hEven, Nat.add_zero, Nat.mod_mod]
      | false =>
          have hKleJ : k ≤ j := Nat.le_of_not_lt (of_decide_eq_false hjk)
          have hSubZero : (i - Nat.pow 2 k).testBit j = false :=
            Anneal.NatBitwise.testBit_eq_false_of_lt (Nat.lt_of_lt_of_le hSubLt (nat_pow_le hKleJ))
          rw [hSubZero, Bool.false_or]
          cases hEqK : decide (k = j) with
          | true =>
              have hkj : k = j := of_decide_eq_true hEqK
              subst hkj
              rw [Anneal.NatBitwise.testBit_eq]
              have hDiv1 : i / Nat.pow 2 k = 1 := by
                apply Nat.div_eq_of_lt_le
                · rw [Nat.one_mul]; exact hLo
                · rw [nat_pow_succ, Nat.mul_comm] at hHi; exact hHi
              change true = decide ((i / Nat.pow 2 k) % 2 = 1)
              rw [hDiv1]; rfl
          | false =>
              have hNeK : k ≠ j := of_decide_eq_false hEqK
              exact (Anneal.NatBitwise.testBit_eq_false_of_lt
                (Nat.lt_of_lt_of_le hHi (nat_pow_le (by omega)))).symm
    have hTo := congrArg BitVec.toNat hEq
    rw [bv_toNat_ofNat, Nat.mod_eq_of_lt hLor32, bv_toNat_ofNat, Nat.mod_eq_of_lt hi32] at hTo
    exact hTo
  have hMask32 : 4294967295 - Nat.pow 2 k < Nat.pow 2 32 := by rw [pow2_32]; omega
  have hLand32 : Nat.land i (4294967295 - Nat.pow 2 k) < Nat.pow 2 32 := land_u32_lt hi32 hMask32
  have hEq : BitVec.ofNat 32 (Nat.land i (4294967295 - Nat.pow 2 k)) =
      BitVec.ofNat 32 (i - Nat.pow 2 k) := by
    apply Anneal.BitVec.eq_of_testBit_eq
    intro j hj
    rw [bv_toNat_ofNat, Nat.mod_eq_of_lt hLand32, bv_toNat_ofNat, Nat.mod_eq_of_lt hSub32,
      Anneal.NatBitwise.testBit_land]
    conv => lhs; rw [← hLor]
    rw [Anneal.NatBitwise.testBit_lor, Anneal.NatBitwise.testBit_two_pow]
    cases hEqK : decide (k = j) with
    | true =>
        have hkj : k = j := of_decide_eq_true hEqK
        subst hkj
        have hMaskK : (4294967295 - Nat.pow 2 k).testBit k = false := by
          rw [Anneal.NatBitwise.testBit_eq]
          have hP32 : Nat.pow 2 32 = Nat.pow 2 (32 - k) * Nat.pow 2 k := by
            rw [← nat_pow_add, Nat.sub_add_cancel (by omega)]
          have hP2 : 2 ≤ Nat.pow 2 (32 - k) := nat_pow_le (show 1 ≤ 32 - k by omega)
          have hPos : 1 ≤ Nat.pow 2 k := nat_pow_pos _
          have hFull : 4294967295 - Nat.pow 2 k =
              (Nat.pow 2 k - 1) + (Nat.pow 2 (32 - k) - 2) * Nat.pow 2 k := by
            have hMulGe : 2 * Nat.pow 2 k ≤ Nat.pow 2 (32 - k) * Nat.pow 2 k :=
              Nat.mul_le_mul_right _ hP2
            rw [pow2_32] at hP32
            rw [Nat.sub_mul]; omega
          change decide (((4294967295 - Nat.pow 2 k) / Nat.pow 2 k) % 2 = 1) = false
          rw [hFull, Nat.add_mul_div_right _ _ (nat_pow_pos k),
            Nat.div_eq_of_lt (by omega), Nat.zero_add]
          have hEven : (Nat.pow 2 (32 - k) - 2) % 2 = 0 := by
            have hSub : 32 - k = (32 - k - 1) + 1 := by omega
            rw [hSub, nat_pow_succ, Nat.mul_comm]
            have hPos2 : 1 ≤ Nat.pow 2 (32 - k - 1) := nat_pow_pos _
            omega
          rw [hEven]; rfl
        rw [hMaskK, Bool.and_false]
        exact (Anneal.NatBitwise.testBit_eq_false_of_lt hSubLt).symm
    | false =>
        rw [Bool.or_false]
        have hSubEq := land_clear_bit_of_lt hSubLt hk
        have hBit := congrArg (fun x => x.testBit j) hSubEq
        rw [Anneal.NatBitwise.testBit_land] at hBit
        exact hBit
  have hTo := congrArg BitVec.toNat hEq
  rw [bv_toNat_ofNat, Nat.mod_eq_of_lt hLand32, bv_toNat_ofNat, Nat.mod_eq_of_lt hSub32] at hTo
  exact hTo

/-! ## Body 0: `capacity_of_chunk(chunk_index: u32) -> u32` -/

private def ctx0 : BodyCtx := { program := Captured.program, defId := 0, body := Captured.body_0 }
private def ctx1 : BodyCtx := { program := Captured.program, defId := 1, body := Captured.body_1 }

private theorem body0_adm : BodyStaticAdmittedV2 Captured.program Captured.body_0 = true := rfl
private theorem body1_adm : BodyStaticAdmittedV2 Captured.program Captured.body_1 = true := rfl

private def capResult (c : Nat) : Nat :=
  Nat.pow 2 (((if c == 0 then 1 else c) + 8) % 32)

private theorem capResult_lt (c : Nat) : capResult c < Nat.pow 2 32 :=
  Nat.pow_lt_pow_right (by decide : 1 < 2) (Nat.mod_lt _ (by decide : 0 < 32))

private theorem capResult_eq_chunkCap {c : Nat} (hc : c < 24) :
    capResult c = Spec.chunkCap c := by
  dsimp only [capResult, Spec.chunkCap]
  congr 1
  cases c with
  | zero => rfl
  | succ k =>
      change (k + 1 + 8) % 32 = k + 1 + 8
      exact Nat.mod_eq_of_lt (by omega)

private theorem exec_body0_to_return (p : Program)
    (hBody0 : Trusted.MirSemantics.getElem? p.bodies 0 = some Captured.body_0)
    (cm : CallerMemory) (callers : List FrameState)
    (retDst : Option Place) (retTgt : Option BasicBlockId)
    {c : Nat} (hc : c < Nat.pow 2 32) :
    RunsToV2 p
      (stackStateV2 ({
        defId := 0, blockIdx := 0, stmtIdx := 0,
        locals := [.immediate none, .immediate (some (Spec.u32Val c)),
                   .dead, .dead, .dead, .dead, .dead, .dead],
        retDst? := retDst, retTarget? := retTgt
      } :: callers) cm (entryMemoryWithCaller cm))
      (stackStateV2 ({
        defId := 0, blockIdx := 3, stmtIdx := 12,
        locals := [.immediate (some (Spec.u32Val (capResult c))),
                   .immediate (some (Spec.u32Val c)),
                   .dead, .dead, .dead, .dead, .dead, .dead],
        retDst? := retDst, retTarget? := retTgt
      } :: callers) cm (entryMemoryWithCaller cm)) := by
  have hZeroLt : (0 : Nat) < Nat.pow 2 32 := by rw [pow2_32]; decide
  have hOneLt : (1 : Nat) < Nat.pow 2 32 := by rw [pow2_32]; decide
  have hEightLt : (8 : Nat) < Nat.pow 2 32 := by rw [pow2_32]; decide
  -- BB 0
  apply RunsToV2.step; exact evalStepV2_storageLive_callers hBody0 rfl rfl rfl rfl rfl rfl
  apply RunsToV2.step; exact evalStepV2_storageLive_callers hBody0 rfl rfl rfl rfl rfl rfl
  apply RunsToV2.step; exact evalStepV2_storageLive_callers hBody0 rfl rfl rfl rfl rfl rfl
  apply RunsToV2.step
  · exact evalStepV2_assign_local_callers hBody0 rfl rfl rfl rfl
      (writePlaceDestV2_local_imm (checkValV2_u32 hc) rfl rfl) rfl
  apply RunsToV2.step
  · exact evalStepV2_assign_local_callers hBody0 rfl rfl rfl
      (evalRvalueV2_binOp_move_const (by intro h; cases h) rfl rfl rfl rfl rfl
        (evalConstLit_u32 hZeroLt) (evalBinOp_u32_eq hc hZeroLt))
      (writePlaceDestV2_local_imm (checkValV2_bool _) rfl rfl) rfl
  have hTail : ∀ (corr : Nat) (hCorr : corr < Nat.pow 2 32)
      (hEqRes : Nat.pow 2 (((corr + 8) % Nat.pow 2 32) % 32) = capResult c),
      RunsToV2 p
        (stackStateV2 ({
          defId := 0, blockIdx := 3, stmtIdx := 0,
          locals := [.immediate none, .immediate (some (Spec.u32Val c)),
                     .immediate (some (Spec.u32Val corr)), .immediate none,
                     .dead, .dead, .dead, .dead],
          retDst? := retDst, retTarget? := retTgt
        } :: callers) cm (entryMemoryWithCaller cm))
        (stackStateV2 ({
          defId := 0, blockIdx := 3, stmtIdx := 12,
          locals := [.immediate (some (Spec.u32Val (capResult c))),
                     .immediate (some (Spec.u32Val c)),
                     .dead, .dead, .dead, .dead, .dead, .dead],
          retDst? := retDst, retTarget? := retTgt
        } :: callers) cm (entryMemoryWithCaller cm)) := by
    intro corr hCorr hEqRes
    have hAddLt : (corr + 8) % Nat.pow 2 32 < Nat.pow 2 32 := Nat.mod_lt _ (by rw [pow2_32]; decide)
    apply RunsToV2.step; exact evalStepV2_storageDead_callers hBody0 rfl rfl rfl rfl rfl rfl
    apply RunsToV2.step; exact evalStepV2_storageLive_callers hBody0 rfl rfl rfl rfl rfl rfl
    apply RunsToV2.step; exact evalStepV2_storageLive_callers hBody0 rfl rfl rfl rfl rfl rfl
    apply RunsToV2.step
    · exact evalStepV2_assign_local_callers hBody0 rfl rfl rfl rfl
        (writePlaceDestV2_local_imm (checkValV2_u32 hCorr) rfl rfl) rfl
    apply RunsToV2.step
    · exact evalStepV2_assign_local_callers hBody0 rfl rfl rfl
        (evalRvalueV2_binOp_move_const (by intro h; cases h) rfl rfl rfl rfl rfl
          (evalConstLit_u32 hEightLt) (evalBinOp_u32_add hCorr hEightLt))
        (writePlaceDestV2_local_imm (checkValV2_u32 hAddLt) rfl rfl) rfl
    apply RunsToV2.step; exact evalStepV2_storageDead_callers hBody0 rfl rfl rfl rfl rfl rfl
    apply RunsToV2.step; exact evalStepV2_storageLive_callers hBody0 rfl rfl rfl rfl rfl rfl
    apply RunsToV2.step
    · exact evalStepV2_assign_local_callers hBody0 rfl rfl rfl rfl
        (writePlaceDestV2_local_imm (checkValV2_u32 hAddLt) rfl rfl) rfl
    have hShl := evalBinOp_u32_shl_one hAddLt
    rw [hEqRes] at hShl
    apply RunsToV2.step
    · exact evalStepV2_assign_local_callers hBody0 rfl rfl rfl
        (evalRvalueV2_binOp_const_move (by intro h; cases h) (evalConstLit_u32 hOneLt)
          rfl rfl rfl rfl rfl hShl)
        (writePlaceDestV2_local_imm (checkValV2_u32 (capResult_lt c)) rfl rfl) rfl
    apply RunsToV2.step; exact evalStepV2_storageDead_callers hBody0 rfl rfl rfl rfl rfl rfl
    apply RunsToV2.step; exact evalStepV2_storageDead_callers hBody0 rfl rfl rfl rfl rfl rfl
    apply RunsToV2.step; exact evalStepV2_storageDead_callers hBody0 rfl rfl rfl rfl rfl rfl
    exact .refl _
  cases hC0 : decide (c = 0) with
  | true =>
      have hc0 : c = 0 := of_decide_eq_true hC0
      apply RunsToV2.step; exact evalStepV2_term_callers hBody0 rfl rfl rfl (.inr ⟨_, _, rfl⟩) rfl
      apply RunsToV2.step; exact evalStepV2_storageDead_callers hBody0 rfl rfl rfl rfl rfl rfl
      apply RunsToV2.step
      · exact evalStepV2_assign_local_callers hBody0 rfl rfl rfl
          (by dsimp only [evalRvalueV2, evalOperandToSlotV2]; rw [evalConstLit_u32 hOneLt]; rfl)
          (writePlaceDestV2_local_imm (checkValV2_u32 hOneLt) rfl rfl) rfl
      apply RunsToV2.step; exact evalStepV2_goto_callers hBody0 rfl rfl rfl rfl
      exact hTail 1 hOneLt (by subst hc0; rfl)
  | false =>
      have hcNe : c ≠ 0 := of_decide_eq_false hC0
      apply RunsToV2.step; exact evalStepV2_term_callers hBody0 rfl rfl rfl (.inr ⟨_, _, rfl⟩) rfl
      apply RunsToV2.step; exact evalStepV2_storageDead_callers hBody0 rfl rfl rfl rfl rfl rfl
      apply RunsToV2.step
      · exact evalStepV2_assign_local_callers hBody0 rfl rfl rfl rfl
          (writePlaceDestV2_local_imm (checkValV2_u32 hc) rfl rfl) rfl
      apply RunsToV2.step; exact evalStepV2_goto_callers hBody0 rfl rfl rfl rfl
      have hEqRes : Nat.pow 2 (((c + 8) % Nat.pow 2 32) % 32) = capResult c := by
        dsimp only [capResult]
        have hBeqF : (c == 0) = false := by
          cases h : (c == 0) with
          | false => rfl
          | true => exact absurd (eq_of_beq h) hcNe
        rw [hBeqF]
        simp only [Bool.false_eq_true, ↓reduceIte]
        congr 1
        rw [pow2_32]
        omega
      exact hTail c hc hEqRes

private theorem exec_body0 (cm : CallerMemory) (hCM : validCallerMemory cm = true)
    {c : Nat} (hc : c < Nat.pow 2 32) :
    RunsV2 (entryProgForBody Captured.program 0)
      (fun out => out = .returned ⟨Spec.u32Val (capResult c), cm⟩)
      (stateV2 (frameV2 0 0 0 [.immediate none, .immediate (some (Spec.u32Val c)),
        .dead, .dead, .dead, .dead, .dead, .dead]) cm (entryMemoryWithCaller cm)) := by
  refine runsToV2_runsV2 (exec_body0_to_return (entryProgForBody Captured.program 0) rfl cm [] none none hc) ?_
  apply runsV2_done
  · exact evalStepV2_return_entry_ok hCM rfl rfl rfl rfl rfl rfl rfl rfl
      (scalar_no_refs_u32 cm (capResult c)).1
      (scalar_no_refs_u32 cm (capResult c)).2.1
      (scalar_no_refs_u32 cm (capResult c)).2.2
  · rfl

private theorem body0_wf (q : Query) (hValid : ValidEntryArgsV2 Captured.body_0 q) :
    WellFormedV2 (entryProgForBody Captured.program 0) q := by
  have hInit := ctx0.initStateV2_ok_frameV2 rfl body0_adm hValid
  have hCM : validCallerMemory q.callerMem = true := hValid.1
  have hArgs : checkArgsMatchV2 q.args [.int .i32 false] = true := hValid.2.1
  cases hA : q.args with
  | nil => rw [hA] at hArgs; cases hArgs
  | cons v rest =>
      rw [hA] at hArgs hInit
      rcases checkArgs1_elim hArgs with ⟨rfl, hChk⟩
      rcases u32_val_of_check hChk with ⟨c, hc, rfl⟩
      exact wellFormedV2_of_runsV2 hInit (exec_body0 q.callerMem hCM hc)

private theorem body0_behavior {c : Nat} (hc : c < 24) :
    BehaviorV2 (entryProgForBody Captured.program 0) (Spec.mkQuery [Spec.u32Val c])
      (Spec.u32Out (Spec.chunkCap c)) := by
  have hc32 : c < Nat.pow 2 32 := by rw [pow2_32]; omega
  have hValid : ValidEntryArgsV2 Captured.body_0 (Spec.mkQuery [Spec.u32Val c]) := by
    refine ⟨rfl, ?_, rfl, rfl, rfl⟩
    change (checkValV2 (Spec.u32Val c) (.int .i32 false) && true) = true
    rw [checkValV2_u32 hc32]; rfl
  have hInit := ctx0.initStateV2_ok_frameV2 rfl body0_adm hValid
  have hRun := exec_body0 ⟨[]⟩ rfl hc32
  rw [capResult_eq_chunkCap hc] at hRun
  exact (wellFormed_and_behaviorV2_of_runsV2 hInit hRun).2

/-! ## Body 1: `index_info(full_index: u32) -> (u32, u32, u32)` -/

private noncomputable def infoChunk (i : Nat) : Nat :=
  23 - leadingZerosFrom i 32

private noncomputable def infoCap (i : Nat) : Nat :=
  Spec.chunkCap (infoChunk i)

private noncomputable def infoOff (i : Nat) : Nat :=
  Nat.land i (4294967295 - infoCap i)

private theorem infoChunk_lt (i : Nat) : infoChunk i < 24 := by
  dsimp only [infoChunk]; omega

private theorem infoCap_lt (i : Nat) : infoCap i < Nat.pow 2 32 := by
  dsimp only [infoCap]
  have hc := infoChunk_lt i
  rw [← capResult_eq_chunkCap hc]
  exact capResult_lt (infoChunk i)

private theorem exec_body1 (cm : CallerMemory) (hCM : validCallerMemory cm = true)
    {i : Nat} (hi : i < Nat.pow 2 32) :
    RunsV2 (entryProgForBody Captured.program 1)
      (fun out => out = .returned ⟨.tuple [Spec.u32Val (infoChunk i),
        Spec.u32Val (infoOff i), Spec.u32Val (infoCap i)], cm⟩)
      (stateV2 (frameV2 1 0 0 [.immediate none, .immediate (some (Spec.u32Val i)),
        .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead,
        .dead, .dead, .dead, .dead]) cm (entryMemoryWithCaller cm)) := by
  have h23Lt : (23 : Nat) < Nat.pow 2 32 := by rw [pow2_32]; decide
  have hLzLt : leadingZerosFrom i 32 < Nat.pow 2 32 := by
    have := leadingZerosFrom_le i 32; rw [pow2_32]; omega
  have hCLt24 : infoChunk i < 24 := infoChunk_lt i
  have hCLt : infoChunk i < Nat.pow 2 32 := by rw [pow2_32]; omega
  have hCapLt : infoCap i < Nat.pow 2 32 := infoCap_lt i
  have hNotCapLt : 4294967295 - infoCap i < Nat.pow 2 32 := by rw [pow2_32]; omega
  have hOffLt : infoOff i < Nat.pow 2 32 := land_u32_lt hi hNotCapLt
  -- BB 0
  apply runsV2_step; exact evalStepV2_storageLive rfl rfl rfl rfl rfl rfl rfl
  apply runsV2_step; exact evalStepV2_storageLive rfl rfl rfl rfl rfl rfl rfl
  apply runsV2_step
  · exact evalStepV2_assign_local rfl rfl rfl rfl
      (by rfl : evalRvalueV2 _ _ _ _ _ _ = .ok (Spec.u32Val 23, _, _))
      (writePlaceDestV2_local_imm (checkValV2_u32 h23Lt) rfl rfl) rfl
  apply runsV2_step; exact evalStepV2_storageLive rfl rfl rfl rfl rfl rfl rfl
  apply runsV2_step; exact evalStepV2_storageLive rfl rfl rfl rfl rfl rfl rfl
  apply runsV2_step
  · exact evalStepV2_assign_local rfl rfl rfl rfl rfl
      (writePlaceDestV2_local_imm (checkValV2_u32 hi) rfl rfl) rfl
  apply runsV2_step
  · exact evalStepV2_coreCall_contract_ok (hBody := rfl) (hBB := rfl) (hStmt := rfl)
      (hLen := rfl) (hTerm := rfl) (hEmp := rfl) (hDstTy := rfl) (hArgs := rfl)
      (hCall := execCoreCall_leadingZeros_u32 _ hi)
      (hWr := writePlaceV2_local_imm (checkValV2_u32 hLzLt) rfl rfl)
  -- BB 1
  apply runsV2_step; exact evalStepV2_storageDead rfl rfl rfl rfl rfl rfl rfl
  apply runsV2_step
  · exact evalStepV2_coreCall_contract_ok (hBody := rfl) (hBB := rfl) (hStmt := rfl)
      (hLen := rfl) (hTerm := rfl) (hEmp := rfl) (hDstTy := rfl) (hArgs := rfl)
      (hCall := execCoreCall_satSub_u32 _ h23Lt hLzLt)
      (hWr := writePlaceV2_local_imm (checkValV2_u32 hCLt) rfl rfl)
  -- BB 2
  apply runsV2_step; exact evalStepV2_storageDead rfl rfl rfl rfl rfl rfl rfl
  apply runsV2_step; exact evalStepV2_storageDead rfl rfl rfl rfl rfl rfl rfl
  apply runsV2_step; exact evalStepV2_storageLive rfl rfl rfl rfl rfl rfl rfl
  apply runsV2_step; exact evalStepV2_storageLive rfl rfl rfl rfl rfl rfl rfl
  apply runsV2_step
  · exact evalStepV2_assign_local rfl rfl rfl rfl rfl
      (writePlaceDestV2_local_imm (checkValV2_u32 hCLt) rfl rfl) rfl
  -- Call body_0 (capacity_of_chunk)
  apply runsV2_step
  · exact evalStepV2_call_ok_imm
      (hBody := rfl) (hBB := rfl) (hStmt := rfl) (hLen := rfl) (hT := rfl)
      (hDst := rfl) (hCallee := rfl) (hAdm := rfl) (hRet := rfl) (hBeq := rfl)
      (hEval := rfl) (hVals := rfl) (hTyped := rfl)
      (hChk := by change (checkValV2 (Spec.u32Val (infoChunk i)) (.int .i32 false) && true) = true
                  rw [checkValV2_u32 hCLt]; rfl)
      (hRefs := rfl) (hDisj := rfl) (hLocs := rfl) (hU := rfl) (hMv := rfl) (hLive := rfl)
  -- Execute body_0 to its return_ terminator
  refine runsToV2_runsV2
    (exec_body0_to_return (entryProgForBody Captured.program 1) rfl cm _ (some ⟨6, []⟩) (some 3) hCLt) ?_
  have hCapEq : capResult (23 - leadingZerosFrom i 32) = infoCap i := capResult_eq_chunkCap hCLt24
  rw [hCapEq]
  -- Return from body_0 into BB 3 of body_1
  apply runsV2_step
  · exact evalStepV2_return_call_ok
      (hBody := rfl) (hBB := rfl) (hStmt := rfl) (hEnd := rfl) (hT := rfl) (hClean := rfl)
      (hRetTy := rfl) (hRetSlot := rfl) (hDealloc := rfl)
      (hRefs := (scalar_no_refs_u32 cm (infoCap i)).2.1)
      (hDisj := (scalar_no_refs_u32 cm (infoCap i)).2.2)
      (hRetDst := rfl) (hRetTgt := rfl) (hCB := rfl) (hCBB := rfl) (hTerm := rfl)
      (hDstTy := rfl) (hCallerLen := rfl) (hDstEmp := rfl)
      (hWr := writePlaceV2_local_imm (checkValV2_u32 hCapLt) rfl rfl)
  -- BB 3
  apply runsV2_step; exact evalStepV2_storageDead rfl rfl rfl rfl rfl rfl rfl
  apply runsV2_step; exact evalStepV2_storageLive rfl rfl rfl rfl rfl rfl rfl
  apply runsV2_step; exact evalStepV2_storageLive rfl rfl rfl rfl rfl rfl rfl
  apply runsV2_step
  · exact evalStepV2_assign_local rfl rfl rfl rfl rfl
      (writePlaceDestV2_local_imm (checkValV2_u32 hi) rfl rfl) rfl
  apply runsV2_step; exact evalStepV2_storageLive rfl rfl rfl rfl rfl rfl rfl
  apply runsV2_step; exact evalStepV2_storageLive rfl rfl rfl rfl rfl rfl rfl
  apply runsV2_step
  · exact evalStepV2_assign_local rfl rfl rfl rfl rfl
      (writePlaceDestV2_local_imm (checkValV2_u32 hCapLt) rfl rfl) rfl
  apply runsV2_step
  · exact evalStepV2_assign_local rfl rfl rfl rfl
      (evalRvalueV2_not_move rfl rfl rfl rfl rfl (evalUnOp_not_u32 hCapLt))
      (writePlaceDestV2_local_imm (checkValV2_u32 hNotCapLt) rfl rfl) rfl
  apply runsV2_step; exact evalStepV2_storageDead rfl rfl rfl rfl rfl rfl rfl
  apply runsV2_step
  · exact evalStepV2_assign_local rfl rfl rfl rfl
      (evalRvalueV2_binOp_move_move (by intro h; cases h) rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
        (evalBinOp_u32_bitAnd hi hNotCapLt))
      (writePlaceDestV2_local_imm (checkValV2_u32 hOffLt) rfl rfl) rfl
  apply runsV2_step; exact evalStepV2_storageDead rfl rfl rfl rfl rfl rfl rfl
  apply runsV2_step; exact evalStepV2_storageDead rfl rfl rfl rfl rfl rfl rfl
  apply runsV2_step; exact evalStepV2_storageLive rfl rfl rfl rfl rfl rfl rfl
  apply runsV2_step
  · exact evalStepV2_assign_local rfl rfl rfl rfl rfl
      (writePlaceDestV2_local_imm (checkValV2_u32 hCLt) rfl rfl) rfl
  apply runsV2_step; exact evalStepV2_storageLive rfl rfl rfl rfl rfl rfl rfl
  apply runsV2_step
  · exact evalStepV2_assign_local rfl rfl rfl rfl rfl
      (writePlaceDestV2_local_imm (checkValV2_u32 hOffLt) rfl rfl) rfl
  apply runsV2_step; exact evalStepV2_storageLive rfl rfl rfl rfl rfl rfl rfl
  apply runsV2_step
  · exact evalStepV2_assign_local rfl rfl rfl rfl rfl
      (writePlaceDestV2_local_imm (checkValV2_u32 hCapLt) rfl rfl) rfl
  apply runsV2_step
  · exact evalStepV2_assign_local rfl rfl rfl rfl
      (evalRvalueV2_agg_ty0 hCLt hOffLt hCapLt rfl rfl rfl rfl rfl rfl rfl rfl rfl)
      (writePlaceDestV2_local_imm (checkValV2_ty0 hCLt hOffLt hCapLt) rfl rfl) rfl
  apply runsV2_step; exact evalStepV2_storageDead rfl rfl rfl rfl rfl rfl rfl
  apply runsV2_step; exact evalStepV2_storageDead rfl rfl rfl rfl rfl rfl rfl
  apply runsV2_step; exact evalStepV2_storageDead rfl rfl rfl rfl rfl rfl rfl
  apply runsV2_step; exact evalStepV2_storageDead rfl rfl rfl rfl rfl rfl rfl
  apply runsV2_step; exact evalStepV2_storageDead rfl rfl rfl rfl rfl rfl rfl
  apply runsV2_step; exact evalStepV2_storageDead rfl rfl rfl rfl rfl rfl rfl
  apply runsV2_done
  · exact evalStepV2_return_entry_ok hCM rfl rfl rfl rfl rfl rfl rfl rfl
      (tuple3_u32_no_refs cm (infoChunk i) (infoOff i) (infoCap i)).1
      (tuple3_u32_no_refs cm (infoChunk i) (infoOff i) (infoCap i)).2.1
      (tuple3_u32_no_refs cm (infoChunk i) (infoOff i) (infoCap i)).2.2
  · rfl

private theorem body1_wf (q : Query) (hValid : ValidEntryArgsV2 Captured.body_1 q) :
    WellFormedV2 (entryProgForBody Captured.program 1) q := by
  have hInit := ctx1.initStateV2_ok_frameV2 rfl body1_adm hValid
  have hCM : validCallerMemory q.callerMem = true := hValid.1
  have hArgs : checkArgsMatchV2 q.args [.int .i32 false] = true := hValid.2.1
  cases hA : q.args with
  | nil => rw [hA] at hArgs; cases hArgs
  | cons v rest =>
      rw [hA] at hArgs hInit
      rcases checkArgs1_elim hArgs with ⟨rfl, hChk⟩
      rcases u32_val_of_check hChk with ⟨i, hi, rfl⟩
      exact wellFormedV2_of_runsV2 hInit (exec_body1 q.callerMem hCM hi)

private theorem body1_behavior_and_unique {i : Nat} (hi : i < Nat.pow 2 32) :
    BehaviorV2 (entryProgForBody Captured.program 1) (Spec.mkQuery [Spec.u32Val i])
      (Spec.tuple3U32Out (infoChunk i) (infoOff i) (infoCap i)) ∧
    ∀ out : TerminalOut,
      BehaviorV2 (entryProgForBody Captured.program 1) (Spec.mkQuery [Spec.u32Val i]) out →
      out = Spec.tuple3U32Out (infoChunk i) (infoOff i) (infoCap i) := by
  have hValid : ValidEntryArgsV2 Captured.body_1 (Spec.mkQuery [Spec.u32Val i]) := by
    refine ⟨rfl, ?_, rfl, rfl, rfl⟩
    change (checkValV2 (Spec.u32Val i) (.int .i32 false) && true) = true
    rw [checkValV2_u32 hi]; rfl
  have hInit := ctx1.initStateV2_ok_frameV2 rfl body1_adm hValid
  have hRun := exec_body1 ⟨[]⟩ rfl hi
  exact ⟨(wellFormed_and_behaviorV2_of_runsV2 hInit hRun).2,
         fun out hBeh => behaviorV2_eq_of_runsV2 hInit hRun hBeh⟩

/-! ## Correctness, Bounds Safety, Injectivity, and Surjectivity Theorems -/

private theorem infoChunk_zero_of_lt512 {i : Nat} (hSmall : i < 512) : infoChunk i = 0 := by
  have hi : i < Nat.pow 2 32 := by rw [pow2_32]; omega
  dsimp only [infoChunk]
  cases hi0 : decide (i = 0) with
  | true =>
      have h0 : i = 0 := of_decide_eq_true hi0
      subst h0; rw [leadingZerosFrom_zero]
  | false =>
      have hPos : 0 < i := by have := of_decide_eq_false hi0; omega
      rcases leadingZerosFrom_pos_bounds hPos hi with ⟨_, hLo, _⟩
      have hExp : 32 - 1 - leadingZerosFrom i 32 < 9 := by
        cases hGe : decide (9 ≤ 32 - 1 - leadingZerosFrom i 32) with
        | false => exact Nat.lt_of_not_le (of_decide_eq_false hGe)
        | true =>
            have hPow : Nat.pow 2 9 ≤ Nat.pow 2 (32 - 1 - leadingZerosFrom i 32) :=
              nat_pow_le (of_decide_eq_true hGe)
            have : Nat.pow 2 9 = 512 := rfl
            omega
      omega

private theorem info_props {i : Nat} (hi : i < Nat.pow 2 32) :
    infoChunk i < 24 ∧
    infoOff i < infoCap i ∧
    infoCap i = Spec.chunkCap (infoChunk i) ∧
    0 < infoCap i ∧
    Spec.chunkBase (infoChunk i) + infoOff i = i := by
  refine ⟨infoChunk_lt i, ?_, rfl, nat_pow_pos _, ?_⟩
  · cases hSmall : decide (i < 512) with
    | true =>
        have hLt512 : i < 512 := of_decide_eq_true hSmall
        have hChunk0 := infoChunk_zero_of_lt512 hLt512
        have hCap512 : infoCap i = Nat.pow 2 9 := by
          dsimp only [infoCap, Spec.chunkCap]; rw [hChunk0]; rfl
        have hOffEq : infoOff i = i := by
          dsimp only [infoOff]; rw [hCap512]
          exact land_clear_bit_of_lt (show i < Nat.pow 2 9 from hLt512) (by decide : 9 < 32)
        rw [hCap512, hOffEq]; exact hLt512
    | false =>
        have hGe512 : 512 ≤ i := Nat.le_of_not_lt (of_decide_eq_false hSmall)
        rcases leadingZerosFrom_pos_bounds (by omega) hi with ⟨_, hLo, hHi⟩
        have hLzLe22 : leadingZerosFrom i 32 ≤ 22 := by
          cases hGt : decide (23 ≤ leadingZerosFrom i 32) with
          | false => have := Nat.lt_of_not_le (of_decide_eq_false hGt); omega
          | true =>
              have hGe23 : 23 ≤ leadingZerosFrom i 32 := of_decide_eq_true hGt
              have hPow : Nat.pow 2 (32 - leadingZerosFrom i 32) ≤ Nat.pow 2 9 :=
                nat_pow_le (by omega)
              have : Nat.pow 2 9 = 512 := rfl
              omega
        let k := 31 - leadingZerosFrom i 32
        have hkLt : k < 32 := by dsimp only [k]; omega
        have hNe0 : (infoChunk i == 0) = false := by
          cases h : (infoChunk i == 0) with
          | false => rfl
          | true =>
              have hEq0 : infoChunk i = 0 := eq_of_beq h
              dsimp only [infoChunk] at hEq0; omega
        have hCapEq : infoCap i = Nat.pow 2 k := by
          dsimp only [infoCap, Spec.chunkCap, k]
          rw [hNe0]; simp only [Bool.false_eq_true, ↓reduceIte]
          congr 1; dsimp only [infoChunk]; omega
        have hHiK : i < Nat.pow 2 (k + 1) := by
          have hE : 32 - leadingZerosFrom i 32 = k + 1 := by dsimp only [k]; omega
          rw [← hE]; exact hHi
        have hOffEq : infoOff i = i - Nat.pow 2 k := by
          dsimp only [infoOff]; rw [hCapEq]
          exact land_clear_bit_of_ge hkLt hLo hHiK
        rw [hCapEq, hOffEq]
        rw [nat_pow_succ, Nat.mul_comm] at hHiK
        omega
  · cases hSmall : decide (i < 512) with
    | true =>
        have hLt512 : i < 512 := of_decide_eq_true hSmall
        have hChunk0 := infoChunk_zero_of_lt512 hLt512
        have hCap512 : infoCap i = Nat.pow 2 9 := by
          dsimp only [infoCap, Spec.chunkCap]; rw [hChunk0]; rfl
        have hOffEq : infoOff i = i := by
          dsimp only [infoOff]; rw [hCap512]
          exact land_clear_bit_of_lt (show i < Nat.pow 2 9 from hLt512) (by decide : 9 < 32)
        rw [hChunk0, hOffEq]; dsimp only [Spec.chunkBase]; exact Nat.zero_add i
    | false =>
        have hGe512 : 512 ≤ i := Nat.le_of_not_lt (of_decide_eq_false hSmall)
        rcases leadingZerosFrom_pos_bounds (by omega) hi with ⟨_, hLo, hHi⟩
        have hLzLe22 : leadingZerosFrom i 32 ≤ 22 := by
          cases hGt : decide (23 ≤ leadingZerosFrom i 32) with
          | false => have := Nat.lt_of_not_le (of_decide_eq_false hGt); omega
          | true =>
              have hGe23 : 23 ≤ leadingZerosFrom i 32 := of_decide_eq_true hGt
              have hPow : Nat.pow 2 (32 - leadingZerosFrom i 32) ≤ Nat.pow 2 9 :=
                nat_pow_le (by omega)
              have : Nat.pow 2 9 = 512 := rfl
              omega
        let k := 31 - leadingZerosFrom i 32
        have hkLt : k < 32 := by dsimp only [k]; omega
        have hNe0 : (infoChunk i == 0) = false := by
          cases h : (infoChunk i == 0) with
          | false => rfl
          | true =>
              have hEq0 : infoChunk i = 0 := eq_of_beq h
              dsimp only [infoChunk] at hEq0; omega
        have hCapEq : infoCap i = Nat.pow 2 k := by
          dsimp only [infoCap, Spec.chunkCap, k]
          rw [hNe0]; simp only [Bool.false_eq_true, ↓reduceIte]
          congr 1; dsimp only [infoChunk]; omega
        have hBaseEq : Spec.chunkBase (infoChunk i) = Nat.pow 2 k := by
          dsimp only [Spec.chunkBase]
          rw [hNe0]; simp only [Bool.false_eq_true, ↓reduceIte]
          exact hCapEq
        have hHiK : i < Nat.pow 2 (k + 1) := by
          have hE : 32 - leadingZerosFrom i 32 = k + 1 := by dsimp only [k]; omega
          rw [← hE]; exact hHi
        have hLoK : Nat.pow 2 k ≤ i := hLo
        have hOffEq : infoOff i = i - Nat.pow 2 k := by
          dsimp only [infoOff]; rw [hCapEq]
          exact land_clear_bit_of_ge hkLt hLoK hHiK
        rw [hBaseEq, hOffEq]; omega

private theorem property_holds : Spec.remoteAllocatorChunksCorrect Captured.program := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro c hc
    exact body0_behavior hc
  · intro i
    rcases info_props i.isLt with ⟨hC, hOff, hCap, hPos, hRecon⟩
    exact ⟨infoChunk i.toNat, infoOff i.toNat, infoCap i.toNat,
      (body1_behavior_and_unique i.isLt).1, hC, hOff, hCap, hPos, hRecon⟩
  · intro i j out hBi hBj
    have hEi := (body1_behavior_and_unique i.isLt).2 out hBi
    have hEj := (body1_behavior_and_unique j.isLt).2 out hBj
    have hEq := hEi.symm.trans hEj
    dsimp only [Spec.tuple3U32Out, Spec.u32Val] at hEq
    injection hEq with hRet
    injection hRet with hVal _
    injection hVal with hList
    injection hList with hCVal hRest1
    injection hRest1 with hOffVal _
    injection hCVal with hCSc
    injection hCSc with _ _ hCBv
    injection hOffVal with hOffSc
    injection hOffSc with _ _ hOffBv
    have hCEq : infoChunk i.toNat = infoChunk j.toNat := by
      have hTo := congrArg BitVec.toNat hCBv
      rw [u32Lit_toNat (by have := infoChunk_lt i.toNat; rw [pow2_32]; omega),
          u32Lit_toNat (by have := infoChunk_lt j.toNat; rw [pow2_32]; omega)] at hTo
      exact hTo
    have hOffEq : infoOff i.toNat = infoOff j.toNat := by
      have hTo := congrArg BitVec.toNat hOffBv
      have hOi : infoOff i.toNat < Nat.pow 2 32 :=
        Nat.lt_trans (info_props i.isLt).2.1 (infoCap_lt i.toNat)
      have hOj : infoOff j.toNat < Nat.pow 2 32 :=
        Nat.lt_trans (info_props j.isLt).2.1 (infoCap_lt j.toNat)
      rw [u32Lit_toNat hOi, u32Lit_toNat hOj] at hTo
      exact hTo
    have hRi := (info_props i.isLt).2.2.2.2
    have hRj := (info_props j.isLt).2.2.2.2
    apply bitVec_eq_of_toNat_eq
    rw [← hRi, ← hRj, hCEq, hOffEq]
  · intro c hc off hOff
    cases c with
    | zero =>
        have hOffLt : off < 512 := hOff
        have hOff32 : off < Nat.pow 2 32 := by rw [pow2_32]; omega
        refine ⟨BitVec.ofNat 32 off, ?_⟩
        have hTo : (BitVec.ofNat 32 off).toNat = off := by
          rw [bv_toNat_ofNat]; exact Nat.mod_eq_of_lt hOff32
        rw [hTo]
        have hChunk0 := infoChunk_zero_of_lt512 hOffLt
        have hCap0 : infoCap off = Spec.chunkCap 0 := by
          dsimp only [infoCap]; rw [hChunk0]
        have hOff0 : infoOff off = off := by
          dsimp only [infoOff]; rw [hCap0]
          exact land_clear_bit_of_lt hOff (by decide : 9 < 32)
        have hBeh := (body1_behavior_and_unique hOff32).1
        rw [hChunk0, hCap0, hOff0] at hBeh
        exact hBeh
    | succ m =>
        let c' := m + 1
        have hCapDef : Spec.chunkCap c' = Nat.pow 2 (c' + 8) := rfl
        have hOffPow : off < Nat.pow 2 (c' + 8) := hOff
        have hIdxLt : Spec.chunkCap c' + off < Nat.pow 2 32 := by
          have hP : Nat.pow 2 (c' + 9) ≤ Nat.pow 2 32 := nat_pow_le (by dsimp only [c']; omega)
          have hS : Nat.pow 2 (c' + 9) = 2 * Nat.pow 2 (c' + 8) := by
            rw [nat_pow_succ (c' + 8), Nat.mul_comm]
          rw [hCapDef]; omega
        refine ⟨BitVec.ofNat 32 (Spec.chunkCap c' + off), ?_⟩
        have hTo : (BitVec.ofNat 32 (Spec.chunkCap c' + off)).toNat = Spec.chunkCap c' + off := by
          rw [bv_toNat_ofNat]; exact Nat.mod_eq_of_lt hIdxLt
        rw [hTo]
        have hLz : leadingZerosFrom (Spec.chunkCap c' + off) 32 = 23 - c' := by
          apply leadingZerosFrom_eq_of_bounds (by dsimp only [c']; omega)
          · have hE : 32 - 1 - (23 - c') = c' + 8 := by dsimp only [c']; omega
            rw [hE, hCapDef]; omega
          · have hE : 32 - (23 - c') = (c' + 8) + 1 := by dsimp only [c']; omega
            rw [hE, nat_pow_succ, Nat.mul_comm, hCapDef]
            omega
        have hChunkEq : infoChunk (Spec.chunkCap c' + off) = c' := by
          dsimp only [infoChunk]; rw [hLz]; dsimp only [c']; omega
        have hCapEq : infoCap (Spec.chunkCap c' + off) = Spec.chunkCap c' := by
          dsimp only [infoCap]; rw [hChunkEq]
        have hOffEq : infoOff (Spec.chunkCap c' + off) = off := by
          dsimp only [infoOff]; rw [hCapEq, hCapDef]
          have hHi : Nat.pow 2 (c' + 8) + off < Nat.pow 2 ((c' + 8) + 1) := by
            rw [nat_pow_succ (c' + 8), Nat.mul_comm]; omega
          have hClear := land_clear_bit_of_ge (i := Nat.pow 2 (c' + 8) + off) (k := c' + 8)
            (by dsimp only [c']; omega) (Nat.le_add_right _ _) hHi
          rw [hClear]
          exact Nat.add_sub_cancel_left _ _
        have hBeh := (body1_behavior_and_unique hIdxLt).1
        rw [hChunkEq, hCapEq, hOffEq] at hBeh
        exact hBeh

/-! ## Final Verification Theorem -/

public theorem verify : Expected.claim := by
  refine ⟨rfl, rfl, rfl, rfl, rfl, rfl, ?_, property_holds⟩
  intro id body found
  match id with
  | 0 =>
      have same : Captured.program.bodies[0] = body := Option.some.inj found
      subst body
      exact ⟨found, rfl, fun q hValid _ => body0_wf q hValid⟩
  | 1 =>
      have same : Captured.program.bodies[1] = body := Option.some.inj found
      subst body
      exact ⟨found, rfl, fun q hValid _ => body1_wf q hValid⟩
  | _ + 2 => cases found

end Proof
