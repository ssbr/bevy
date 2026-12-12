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
private theorem pow2_64 : Nat.pow 2 64 = 18446744073709551616 := rfl

private theorem pow32_le_pow64 : Nat.pow 2 32 ≤ Nat.pow 2 64 :=
  Anneal.BitVec.nat_pow_le_pow_right (by decide : 32 ≤ 64)

private theorem pow64_le_pow128 : Nat.pow 2 64 ≤ Nat.pow 2 128 :=
  Anneal.BitVec.nat_pow_le_pow_right (by decide : 64 ≤ 128)

private theorem lt_pow128_of_lt_pow64 {n : Nat} (h : n < Nat.pow 2 64) : n < Nat.pow 2 128 :=
  Nat.lt_of_lt_of_le h pow64_le_pow128

private theorem lt_pow64_of_lt_pow32 {n : Nat} (h : n < Nat.pow 2 32) : n < Nat.pow 2 64 :=
  Nat.lt_of_lt_of_le h pow32_le_pow64

private theorem bv_toNat_ofNat (w k : Nat) : (BitVec.ofNat w k).toNat = k % Nat.pow 2 w := rfl

private theorem u64Lit_toNat {n : Nat} (hn : n < Nat.pow 2 64) :
    (BitVec.ofNat 128 n).toNat = n := by
  rw [bv_toNat_ofNat, Nat.mod_eq_of_lt (lt_pow128_of_lt_pow64 hn)]

private theorem u32Lit_toNat {n : Nat} (hn : n < Nat.pow 2 32) :
    (BitVec.ofNat 128 n).toNat = n :=
  u64Lit_toNat (lt_pow64_of_lt_pow32 hn)

private theorem truncateBits_u64 {n : Nat} (hn : n < Nat.pow 2 64) :
    truncateBits .i64 (BitVec.ofNat 128 n) = BitVec.ofNat 128 n :=
  truncateBits_of_toNat_lt (by rw [u64Lit_toNat hn]; exact hn)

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

private theorem u64_val_of_check {v : Val}
    (h : checkValV2 v (.int .i64 false) = true) :
    ∃ n : Nat, n < Nat.pow 2 64 ∧ v = Spec.u64Val n := by
  rcases checkValV2_int_iff.mp h with ⟨bits, rfl, hTr⟩
  have hLt : bits.toNat < Nat.pow 2 64 := by
    rw [← hTr, toNat_truncateBits]
    exact Nat.mod_lt _ (intWidth_modulus_pos .i64)
  refine ⟨bits.toNat, hLt, ?_⟩
  unfold Spec.u64Val
  congr 1; congr 1
  apply bitVec_eq_of_toNat_eq
  rw [u64Lit_toNat hLt]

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

private theorem checkValV2_u64 {n : Nat} (hn : n < Nat.pow 2 64) :
    checkValV2 (Spec.u64Val n) (.int .i64 false) = true :=
  checkValV2_int_iff.mpr ⟨BitVec.ofNat 128 n, rfl, truncateBits_u64 hn⟩

private theorem checkValV2_u32 {n : Nat} (hn : n < Nat.pow 2 32) :
    checkValV2 (Spec.u32Val n) (.int .i32 false) = true :=
  checkValV2_int_iff.mpr ⟨BitVec.ofNat 128 n, rfl, truncateBits_u32 hn⟩

private theorem checkValV2_bool (b : Bool) : checkValV2 (.bool b) .bool = true := rfl

private theorem checkValV2_option_u32 (v : Option Val)
    (hv : match v with | none => True | some x => checkValV2 x (.int .i32 false) = true) :
    checkValV2 (.optionVal v) (.option (.int .i32 false)) = true := by
  cases v with
  | none => rfl
  | some x => exact hv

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
    rw [hLocTy, hSlot]
    dsimp only
    rw [ite_bool_false (b := !isSupportedV2LocalTy srcTy) (by rw [hSup]; rfl)]
    simp only [↓reduceIte]
    rw [hSet]
    dsimp only
    rw [ite_bool_false (b := !isPrimitiveReadableTy srcTy) (by rw [hPrim1]; rfl)]
  have hRhs : evalPrimitiveOperandV2 bodyLocals l1 m (.constant ⟨.int w s, .scalar bits⟩) = .ok (v2, l1, m) := by
    dsimp only [evalPrimitiveOperandV2, evalOperandToSlotV2]
    rw [hLit]
    rfl
  cases op
  all_goals first
    | exact absurd rfl hNotOff
    | (dsimp only [evalRvalueV2]; rw [hLhs]; dsimp only; rw [hRhs]; dsimp only; rw [hOp])

private theorem evalRvalueV2_cast_move {bodyLocals : List MirTy} {l l1 : List LocalSlot}
    {m : MemoryState} {ty srcTy : MirTy} {lid : LocalId} {v1 res : Val}
    (hLocTy : Trusted.MirSemantics.getElem? bodyLocals lid = some srcTy)
    (hSup : isSupportedV2LocalTy srcTy = true)
    (hSlot : Trusted.MirSemantics.getElem? l lid = some (.immediate (some v1)))
    (hSet : setElem? l lid (liveUninitSlot srcTy) = some l1)
    (hInt : isIntLikeTy srcTy = true)
    (_hTyInt : isIntLikeTy ty = true)
    (hBeq : MirTy.beq ty ty = true)
    (hCast : evalIntToIntCast v1 ty = .ok res) :
    evalRvalueV2 bodyLocals l m ty (.cast .intToInt (.move ⟨lid, []⟩) ty) [] = .ok (res, l1, m) := by
  dsimp only [evalRvalueV2, evalOperandToSlotV2, readPlaceV2]
  rw [hLocTy, hSlot]
  dsimp only
  rw [ite_bool_false (b := !isSupportedV2LocalTy srcTy) (by rw [hSup]; rfl)]
  simp only [↓reduceIte]
  rw [hSet]
  dsimp only
  rw [ite_bool_false (b := !isIntLikeTy srcTy || !MirTy.beq ty ty) (by rw [hInt, hBeq]; rfl), hCast]

private theorem evalArgOperandsV2_move_const {bodyLocals : List MirTy} {l l1 : List LocalSlot}
    {m : MemoryState} {srcTy : MirTy} {w : IntWidth} {s : Bool} {lid : LocalId}
    {bits : BitVec 128} {v1 v2 : Val}
    (hLocTy : Trusted.MirSemantics.getElem? bodyLocals lid = some srcTy)
    (hSup : isSupportedV2LocalTy srcTy = true)
    (hSlot : Trusted.MirSemantics.getElem? l lid = some (.immediate (some v1)))
    (hSet : setElem? l lid (liveUninitSlot srcTy) = some l1)
    (hLit : evalConstLit (.int w s) (.scalar bits) = .ok v2) :
    evalArgOperandsV2 bodyLocals l m [.move ⟨lid, []⟩, .constant ⟨.int w s, .scalar bits⟩] =
      .ok ([(srcTy, v1), (.int w s, v2)], l1, m) := by
  dsimp only [evalArgOperandsV2, evalOperandToSlotV2, readPlaceV2]
  rw [hLocTy, hSlot]
  dsimp only
  rw [ite_bool_false (b := !isSupportedV2LocalTy srcTy) (by rw [hSup]; rfl)]
  simp only [↓reduceIte]
  rw [hSet]
  dsimp only
  rw [hLit]

private theorem evalRvalueV2_discriminant_option_some {bodyLocals : List MirTy} {l : List LocalSlot}
    {m : MemoryState} {elemTy : MirTy} {lid : LocalId} {v : Val}
    (hLocTy : Trusted.MirSemantics.getElem? bodyLocals lid = some (.option elemTy))
    (hSlot : Trusted.MirSemantics.getElem? l lid = some (.immediate (some (.optionVal (some v))))) :
    evalRvalueV2 bodyLocals l m (.int .isize true) (.discriminant ⟨lid, []⟩) [] =
      .ok (.scalar ⟨.isize, true, BitVec.ofNat 128 1⟩, l, m) := by
  dsimp only [evalRvalueV2]
  rw [hLocTy, hSlot]
  rfl

private theorem evalRvalueV2_discriminant_option_none {bodyLocals : List MirTy} {l : List LocalSlot}
    {m : MemoryState} {elemTy : MirTy} {lid : LocalId}
    (hLocTy : Trusted.MirSemantics.getElem? bodyLocals lid = some (.option elemTy))
    (hSlot : Trusted.MirSemantics.getElem? l lid = some (.immediate (some (.optionVal none)))) :
    evalRvalueV2 bodyLocals l m (.int .isize true) (.discriminant ⟨lid, []⟩) [] =
      .ok (.scalar ⟨.isize, true, BitVec.ofNat 128 0⟩, l, m) := by
  dsimp only [evalRvalueV2]
  rw [hLocTy, hSlot]
  rfl

private theorem evalRvalueV2_use_copy_option_some_field0 {bodyLocals : List MirTy} {l : List LocalSlot}
    {m : MemoryState} {lid : LocalId} {v : Val}
    (hLocTy : Trusted.MirSemantics.getElem? bodyLocals lid = some (.option (.int .i32 false)))
    (hSlot : Trusted.MirSemantics.getElem? l lid = some (.immediate (some (.optionVal (some v))))) :
    evalRvalueV2 bodyLocals l m (.int .i32 false)
      (.use (.copy ⟨lid, [.downcast 1, .field 0 (.int .i32 false)]⟩)) [] = .ok (v, l, m) := by
  dsimp only [evalRvalueV2, evalOperandToSlotV2, readPlaceV2, resolveIndexProjsV2,
    consResolvedProjV2, projectValFieldV2]
  rw [hLocTy, hSlot]
  rfl

private theorem evalConstLit_u64 {n : Nat} (hn : n < Nat.pow 2 64) :
    evalConstLit (.int .i64 false) (.scalar (BitVec.ofNat 128 n)) = .ok (Spec.u64Val n) := by
  dsimp only [evalConstLit, Spec.u64Val]
  rw [truncateBits_u64 hn, bv128_bne_self]
  rfl

private theorem evalConstLit_u32 {n : Nat} (hn : n < Nat.pow 2 32) :
    evalConstLit (.int .i32 false) (.scalar (BitVec.ofNat 128 n)) = .ok (Spec.u32Val n) := by
  dsimp only [evalConstLit, Spec.u32Val]
  rw [truncateBits_u32 hn, bv128_bne_self]
  rfl

private theorem evalConstLit_bool_true :
    evalConstLit .bool (.scalar (BitVec.ofNat 128 1)) = .ok (.bool true) := rfl

private theorem land_u64_lt {a b : Nat} (ha : a < Nat.pow 2 64) (hb : b < Nat.pow 2 64) :
    Nat.land a b < Nat.pow 2 64 := by
  have h1 : (BitVec.ofNat 64 a &&& BitVec.ofNat 64 b).toNat =
      Nat.land (a % Nat.pow 2 64) (b % Nat.pow 2 64) := rfl
  rw [Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb] at h1
  rw [← h1]
  exact (BitVec.ofNat 64 a &&& BitVec.ofNat 64 b).isLt

private theorem lor_u64_lt {a b : Nat} (ha : a < Nat.pow 2 64) (hb : b < Nat.pow 2 64) :
    Nat.lor a b < Nat.pow 2 64 := by
  have h1 : (BitVec.ofNat 64 a ||| BitVec.ofNat 64 b).toNat =
      Nat.lor (a % Nat.pow 2 64) (b % Nat.pow 2 64) := rfl
  rw [Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb] at h1
  rw [← h1]
  exact (BitVec.ofNat 64 a ||| BitVec.ofNat 64 b).isLt

private theorem evalBinOp_u64_bitAnd {a b : Nat} (ha : a < Nat.pow 2 64) (hb : b < Nat.pow 2 64) :
    evalBinOp .bitAnd (Spec.u64Val a) (Spec.u64Val b) = .ok (Spec.u64Val (Nat.land a b)) := by
  unfold Spec.u64Val
  rw [evalBinOp_bitAnd_eq .i64 false _ _ (by rw [u64Lit_toNat ha]; exact ha)
    (by rw [u64Lit_toNat hb]; exact hb),
    u64Lit_toNat ha, u64Lit_toNat hb, truncateBits_u64 (land_u64_lt ha hb)]

private theorem evalBinOp_u64_bitOr {a b : Nat} (ha : a < Nat.pow 2 64) (hb : b < Nat.pow 2 64) :
    evalBinOp .bitOr (Spec.u64Val a) (Spec.u64Val b) = .ok (Spec.u64Val (Nat.lor a b)) := by
  unfold Spec.u64Val
  rw [evalBinOp_bitOr_eq .i64 false _ _ (by rw [u64Lit_toNat ha]; exact ha)
    (by rw [u64Lit_toNat hb]; exact hb),
    u64Lit_toNat ha, u64Lit_toNat hb, truncateBits_u64 (lor_u64_lt ha hb)]

private theorem evalBinOp_u64_gt {a b : Nat} (ha : a < Nat.pow 2 64) (hb : b < Nat.pow 2 64) :
    evalBinOp .gt (Spec.u64Val a) (Spec.u64Val b) = .ok (.bool (decide (b < a))) := by
  unfold Spec.u64Val
  rw [(evalBinOp_cmp_eq .i64 false _ _).2.2.2.2.1,
    decodeScalar_unsigned_of_lt (by rw [u64Lit_toNat ha]; exact ha),
    decodeScalar_unsigned_of_lt (by rw [u64Lit_toNat hb]; exact hb),
    u64Lit_toNat ha, u64Lit_toNat hb]
  congr 1; congr 1
  cases h : decide (b < a) with
  | true => exact decide_eq_true (Int.ofNat_lt.mpr (of_decide_eq_true h))
  | false =>
      have hle : a ≤ b := Nat.le_of_not_lt (of_decide_eq_false h)
      exact decide_eq_false (fun hgt => Nat.not_lt_of_ge hle (Int.ofNat_lt.mp hgt))

private theorem evalBinOp_u32_ge {a b : Nat} (ha : a < Nat.pow 2 32) (hb : b < Nat.pow 2 32) :
    evalBinOp .ge (Spec.u32Val a) (Spec.u32Val b) = .ok (.bool (decide (b ≤ a))) := by
  unfold Spec.u32Val
  rw [(evalBinOp_cmp_eq .i32 false _ _).2.2.2.2.2,
    decodeScalar_unsigned_of_lt (by rw [u32Lit_toNat ha]; exact ha),
    decodeScalar_unsigned_of_lt (by rw [u32Lit_toNat hb]; exact hb),
    u32Lit_toNat ha, u32Lit_toNat hb]
  congr 1; congr 1
  cases h : decide (b ≤ a) with
  | true => exact decide_eq_true (Int.ofNat_le.mpr (of_decide_eq_true h))
  | false =>
      have hlt : a < b := Nat.lt_of_not_le (of_decide_eq_false h)
      exact decide_eq_false (fun hge => Nat.not_le_of_gt hlt (Int.ofNat_le.mp hge))

private theorem evalBinOp_u64_sub {a b : Nat} (ha : a < Nat.pow 2 64) (hb : b < Nat.pow 2 64) :
    evalBinOp .sub (Spec.u64Val a) (Spec.u64Val b) =
      .ok (Spec.u64Val ((a + (Nat.pow 2 64 - b)) % Nat.pow 2 64)) := by
  unfold Spec.u64Val
  rw [evalBinOp_sub_unsigned_eq .i64 (by rw [u64Lit_toNat ha]; exact ha)
    (by rw [u64Lit_toNat hb]; exact hb),
    u64Lit_toNat ha, u64Lit_toNat hb]
  rfl

private theorem evalBinOp_u32_add {a b : Nat} (ha : a < Nat.pow 2 32) (hb : b < Nat.pow 2 32) :
    evalBinOp .add (Spec.u32Val a) (Spec.u32Val b) =
      .ok (Spec.u32Val ((a + b) % Nat.pow 2 32)) := by
  unfold Spec.u32Val
  rw [evalBinOp_add_unsigned_eq .i32 (by rw [u32Lit_toNat ha]; exact ha)
    (by rw [u32Lit_toNat hb]; exact hb),
    u32Lit_toNat ha, u32Lit_toNat hb]
  rfl

private theorem evalCast_u32_to_u64 {n : Nat} (hn : n < Nat.pow 2 32) :
    evalIntToIntCast (Spec.u32Val n) (.int .i64 false) = .ok (Spec.u64Val n) := by
  unfold Spec.u32Val Spec.u64Val
  rw [evalIntToIntCast_unsigned, u32Lit_toNat hn]
  have h1 : Nat.mod n (intWidthModulus .i32) = n := Nat.mod_eq_of_lt hn
  have h2 : Nat.mod n (intWidthModulus .i64) = n := Nat.mod_eq_of_lt (lt_pow64_of_lt_pow32 hn)
  rw [h1, h2]

private theorem evalCast_u64_to_u32 {n : Nat} (hn : n < Nat.pow 2 64) :
    evalIntToIntCast (Spec.u64Val n) (.int .i32 false) =
      .ok (Spec.u32Val (n % Nat.pow 2 32)) := by
  unfold Spec.u64Val Spec.u32Val
  rw [evalIntToIntCast_unsigned, u64Lit_toNat hn]
  have h1 : Nat.mod n (intWidthModulus .i64) = n := Nat.mod_eq_of_lt hn
  rw [h1]; rfl

private theorem saturateScalar_u64_sub {a b : Nat} (ha : a < Nat.pow 2 64) :
    saturateScalar .i64 false (Int.ofNat a - Int.ofNat b) =
      .ok ⟨.i64, false, BitVec.ofNat 128 (a - b)⟩ := by
  dsimp only [saturateScalar, truncateScalarWithHostOverflow]
  rw [truncateScalar_unsigned_eq]
  dsimp only [intHostOverflow]
  cases hle : decide (b ≤ a) with
  | true =>
      have hB : b ≤ a := of_decide_eq_true hle
      rw [int_ofNat_sub_of_le hB]
      have hLt64 : a - b < Nat.pow 2 64 := by omega
      have hLt128 : a - b < Nat.pow 2 128 := lt_pow128_of_lt_pow64 hLt64
      have hBv : bvOfInt 128 (Int.ofNat (a - b)) = BitVec.ofNat 128 (a - b) := by
        apply bitVec_eq_of_toNat_eq
        rw [bvOfInt_ofNat_toNat, u64Lit_toNat hLt64]
        change (a - b) % Nat.pow 2 128 = a - b
        exact Nat.mod_eq_of_lt hLt128
      rw [hBv, truncateBits_u64 hLt64, bv128_bne_self]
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

private theorem execCoreCall_satSub_u64 (m : MemoryState) {a b : Nat}
    (ha : a < Nat.pow 2 64) (hb : b < Nat.pow 2 64) :
    execCoreCallWithMemOutcome m (.numSaturatingSub .i64 false)
      [(.int .i64 false, Spec.u64Val a), (.int .i64 false, Spec.u64Val b)]
      (.int .i64 false) = .ok (Spec.u64Val (a - b)) m := by
  dsimp only [execCoreCallWithMemOutcome, execCoreContractOpOutcome, execCoreContractOpInfallible,
    CoreCallOutcome.ofExcept, Spec.u64Val]
  rw [ite_bool_false (b := (!IntWidth.beq .i64 .i64 || !IntWidth.beq .i64 .i64 ||
      !(false == false) || !(false == false) ||
      !MirTy.beq (.int .i64 false) (.int .i64 false))) rfl]
  rw [decodeScalar_unsigned_of_lt (by rw [u64Lit_toNat ha]; exact ha),
      decodeScalar_unsigned_of_lt (by rw [u64Lit_toNat hb]; exact hb),
      u64Lit_toNat ha, u64Lit_toNat hb, saturateScalar_u64_sub ha]

private theorem execCoreCall_checkedAdd_u32 (m : MemoryState) {a b : Nat}
    (ha : a < Nat.pow 2 32) (hb : b < Nat.pow 2 32) :
    execCoreCallWithMemOutcome m (.numCheckedAdd .i32 false)
      [(.int .i32 false, Spec.u32Val a), (.int .i32 false, Spec.u32Val b)]
      (.option (.int .i32 false)) =
      .ok (.optionVal (if a + b < Nat.pow 2 32 then some (Spec.u32Val (a + b)) else none)) m := by
  dsimp only [execCoreCallWithMemOutcome, execCoreContractOpOutcome, execCoreContractOpInfallible,
    CoreCallOutcome.ofExcept, execCheckedArith, Spec.u32Val]
  rw [ite_bool_false (b := (!IntWidth.beq .i32 .i32 || !IntWidth.beq .i32 .i32 ||
      !(false == false) || !(false == false) ||
      !MirTy.beq (.option (.int .i32 false)) (.option (.int .i32 false)))) rfl]
  rw [decodeScalar_unsigned_of_lt (by rw [u32Lit_toNat ha]; exact ha),
      decodeScalar_unsigned_of_lt (by rw [u32Lit_toNat hb]; exact hb),
      u32Lit_toNat ha, u32Lit_toNat hb]
  dsimp only [truncateScalarWithHostOverflow]
  rw [truncateScalar_unsigned_eq]
  dsimp only [intHostOverflow]
  have hInt : Int.ofNat a + Int.ofNat b = Int.ofNat (a + b) := rfl
  rw [hInt]
  have hLt64 : a + b < Nat.pow 2 64 := by rw [pow2_32] at ha hb; rw [pow2_64]; omega
  have hLt128 : a + b < Nat.pow 2 128 := lt_pow128_of_lt_pow64 hLt64
  have hBv : bvOfInt 128 (Int.ofNat (a + b)) = BitVec.ofNat 128 (a + b) := by
    apply bitVec_eq_of_toNat_eq
    rw [bvOfInt_ofNat_toNat, u64Lit_toNat hLt64]
    change (a + b) % Nat.pow 2 128 = a + b
    exact Nat.mod_eq_of_lt hLt128
  rw [hBv]
  rw [decide_eq_false (int_ofNat_not_lt_zero (a + b)),
      decide_eq_false (int_ofNat_lt_pow128 hLt128)]
  cases hLt : decide (a + b < Nat.pow 2 32) with
  | true =>
      have hS : a + b < Nat.pow 2 32 := of_decide_eq_true hLt
      simp only [hS, ↓reduceIte]
      rw [truncateBits_u32 hS, bv128_bne_self]
      rfl
  | false =>
      have hGe : ¬ (a + b < Nat.pow 2 32) := of_decide_eq_false hLt
      simp only [hGe, ↓reduceIte]
      have hNe : (truncateBits .i32 (BitVec.ofNat 128 (a + b)) != BitVec.ofNat 128 (a + b)) = true := by
        change (!(truncateBits .i32 (BitVec.ofNat 128 (a + b)) == BitVec.ofNat 128 (a + b))) = true
        cases hEq : (truncateBits .i32 (BitVec.ofNat 128 (a + b)) == BitVec.ofNat 128 (a + b)) with
        | false => rfl
        | true =>
            have hE : truncateBits .i32 (BitVec.ofNat 128 (a + b)) = BitVec.ofNat 128 (a + b) :=
              eq_of_beq hEq
            have hTo := congrArg BitVec.toNat hE
            rw [toNat_truncateBits, u64Lit_toNat hLt64] at hTo
            have hModLt : Nat.mod (a + b) (intWidthModulus .i32) < Nat.pow 2 32 :=
              Nat.mod_lt _ (intWidth_modulus_pos .i32)
            exact False.elim (hGe (hTo ▸ hModLt))
      rw [hNe]
      rfl

private theorem scalar_no_refs_u64 (cm : CallerMemory) (n : Nat) :
    refsStayInCallerMem cm (.int .i64 false) (Spec.u64Val n) = true ∧
    refsValidInMem (entryMemoryWithCaller cm) (.int .i64 false) (Spec.u64Val n) = true ∧
    spansPairwiseDisjoint (valueAccessSpans (entryMemoryWithCaller cm) (.int .i64 false) (Spec.u64Val n)) = true :=
  ⟨rfl, rfl, rfl⟩

private theorem scalar_no_refs_u32 (cm : CallerMemory) (n : Nat) :
    refsStayInCallerMem cm (.int .i32 false) (Spec.u32Val n) = true ∧
    refsValidInMem (entryMemoryWithCaller cm) (.int .i32 false) (Spec.u32Val n) = true ∧
    spansPairwiseDisjoint (valueAccessSpans (entryMemoryWithCaller cm) (.int .i32 false) (Spec.u32Val n)) = true :=
  ⟨rfl, rfl, rfl⟩

private theorem scalar_no_refs_bool (cm : CallerMemory) (b : Bool) :
    refsStayInCallerMem cm .bool (.bool b) = true ∧
    refsValidInMem (entryMemoryWithCaller cm) .bool (.bool b) = true ∧
    spansPairwiseDisjoint (valueAccessSpans (entryMemoryWithCaller cm) .bool (.bool b)) = true :=
  ⟨rfl, rfl, rfl⟩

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

private theorem checkArgs2_elim {v1 : Val} {rest : List Val} {t1 t2 : MirTy}
    (h : checkArgsMatchV2 (v1 :: rest) [t1, t2] = true) :
    ∃ v2, rest = [v2] ∧ checkValV2 v1 t1 = true ∧ checkValV2 v2 t2 = true := by
  cases rest with
  | nil =>
      have h1 : (checkValV2 v1 t1 && false) = true := h
      cases hc : checkValV2 v1 t1 <;> rw [hc] at h1 <;> cases h1
  | cons v2 rest2 =>
      cases rest2 with
      | nil =>
          have h1 : (checkValV2 v1 t1 && (checkValV2 v2 t2 && true)) = true := h
          have hc1 : checkValV2 v1 t1 = true := by
            cases h1' : checkValV2 v1 t1 with
            | true => rfl
            | false => rw [h1'] at h1; cases h1
          have hc2 : checkValV2 v2 t2 = true := by
            cases h2' : checkValV2 v2 t2 with
            | true => rfl
            | false => rw [hc1, h2'] at h1; cases h1
          exact ⟨v2, rfl, hc1, hc2⟩
      | cons _ _ =>
          have h1 : (checkValV2 v1 t1 && (checkValV2 v2 t2 && false)) = true := h
          cases hc1 : checkValV2 v1 t1 <;> cases hc2 : checkValV2 v2 t2 <;>
            rw [hc1, hc2] at h1 <;> cases h1

/-! ## Body Contexts & Static Admissibility -/

private def ctx0 : BodyCtx := { program := Captured.program, defId := 0, body := Captured.body_0 }
private def ctx1 : BodyCtx := { program := Captured.program, defId := 1, body := Captured.body_1 }
private def ctx2 : BodyCtx := { program := Captured.program, defId := 2, body := Captured.body_2 }
private def ctx3 : BodyCtx := { program := Captured.program, defId := 3, body := Captured.body_3 }
private def ctx4 : BodyCtx := { program := Captured.program, defId := 4, body := Captured.body_4 }
private def ctx5 : BodyCtx := { program := Captured.program, defId := 5, body := Captured.body_5 }

private theorem body0_adm : BodyStaticAdmittedV2 Captured.program Captured.body_0 = true := rfl
private theorem body1_adm : BodyStaticAdmittedV2 Captured.program Captured.body_1 = true := rfl
private theorem body2_adm : BodyStaticAdmittedV2 Captured.program Captured.body_2 = true := rfl
private theorem body3_adm : BodyStaticAdmittedV2 Captured.program Captured.body_3 = true := rfl
private theorem body4_adm : BodyStaticAdmittedV2 Captured.program Captured.body_4 = true := rfl
private theorem body5_adm : BodyStaticAdmittedV2 Captured.program Captured.body_5 = true := rfl

private theorem lenMask_lt : (8589934591 : Nat) < Nat.pow 2 64 := by rw [pow2_64]; decide
private theorem len0_lt : (4294967296 : Nat) < Nat.pow 2 64 := by rw [pow2_64]; decide
private theorem disBit_lt : (8589934592 : Nat) < Nat.pow 2 64 := by rw [pow2_64]; decide
private theorem genBit_lt : (17179869184 : Nat) < Nat.pow 2 64 := by rw [pow2_64]; decide
private theorem zero64_lt : (0 : Nat) < Nat.pow 2 64 := by rw [pow2_64]; decide
private theorem u32Max_lt : (4294967295 : Nat) < Nat.pow 2 32 := by rw [pow2_32]; decide

/-! ## Body 0: `free_count_new_zero_len() -> u64` -/

private theorem exec_body0 (cm : CallerMemory) (hCM : validCallerMemory cm = true) :
    RunsV2 (entryProgForBody Captured.program 0)
      (fun out => out = .returned ⟨Spec.u64Val 4294967296, cm⟩)
      (stateV2 (frameV2 0 0 0 [.immediate none]) cm (entryMemoryWithCaller cm)) := by
  apply runsV2_step
  · exact evalStepV2_assign_local (hBody := rfl) (hBB := rfl) (hStmt := rfl)
      (hTy := rfl)
      (hRv := by dsimp only [evalRvalueV2, evalOperandToSlotV2]; rw [evalConstLit_u64 len0_lt]; rfl)
      (hW := writePlaceDestV2_local_imm (checkValV2_u64 len0_lt) rfl rfl)
      (hHaz := rfl)
  apply runsV2_done
  · exact evalStepV2_return_entry_ok hCM rfl rfl rfl rfl rfl rfl rfl rfl
      (scalar_no_refs_u64 cm 4294967296).1
      (scalar_no_refs_u64 cm 4294967296).2.1
      (scalar_no_refs_u64 cm 4294967296).2.2
  · rfl

private theorem body0_run (q : Query) (hValid : ValidEntryArgsV2 Captured.body_0 q) :
    WellFormedV2 (entryProgForBody Captured.program 0) q ∧
    BehaviorV2 (entryProgForBody Captured.program 0) q (.returned ⟨Spec.u64Val 4294967296, q.callerMem⟩) := by
  have hInit := ctx0.initStateV2_ok_frameV2 rfl body0_adm hValid
  have hCM : validCallerMemory q.callerMem = true := hValid.1
  have hArgs : checkArgsMatchV2 q.args [] = true := hValid.2.1
  cases hA : q.args with
  | nil =>
      rw [hA] at hInit
      exact wellFormed_and_behaviorV2_of_runsV2 hInit (exec_body0 q.callerMem hCM)
  | cons _ _ => rw [hA] at hArgs; cases hArgs

/-! ## Body 1: `free_count_length(raw: u64) -> u32` -/

private theorem exec_body1 (cm : CallerMemory) (hCM : validCallerMemory cm = true)
    {raw : Nat} (hRaw : raw < Nat.pow 2 64) :
    RunsV2 (entryProgForBody Captured.program 1)
      (fun out => out = .returned ⟨Spec.u32Val ((Nat.land raw 8589934591 - 4294967296) % Nat.pow 2 32), cm⟩)
      (stateV2 (frameV2 1 0 0 [.immediate none, .immediate (some (Spec.u64Val raw)),
        .dead, .dead, .dead, .dead]) cm (entryMemoryWithCaller cm)) := by
  have hLandLt : Nat.land raw 8589934591 < Nat.pow 2 64 := land_u64_lt hRaw lenMask_lt
  have hSubLt : Nat.land raw 8589934591 - 4294967296 < Nat.pow 2 64 := by omega
  have hModLt : (Nat.land raw 8589934591 - 4294967296) % Nat.pow 2 32 < Nat.pow 2 32 :=
    Nat.mod_lt _ (by rw [pow2_32]; decide)
  apply runsV2_step; exact evalStepV2_storageLive rfl rfl rfl rfl rfl rfl rfl
  apply runsV2_step; exact evalStepV2_storageLive rfl rfl rfl rfl rfl rfl rfl
  apply runsV2_step
  · exact evalStepV2_assign_local rfl rfl rfl rfl rfl
      (writePlaceDestV2_local_imm (checkValV2_u64 hRaw) rfl rfl) rfl
  apply runsV2_step
  · exact evalStepV2_assign_local rfl rfl rfl rfl
      (evalRvalueV2_binOp_move_const (by intro h; cases h) rfl rfl rfl rfl rfl (evalConstLit_u64 lenMask_lt)
        (evalBinOp_u64_bitAnd hRaw lenMask_lt))
      (writePlaceDestV2_local_imm (checkValV2_u64 hLandLt) rfl rfl) rfl
  apply runsV2_step; exact evalStepV2_storageDead rfl rfl rfl rfl rfl rfl rfl
  apply runsV2_step; exact evalStepV2_storageLive rfl rfl rfl rfl rfl rfl rfl
  apply runsV2_step; exact evalStepV2_storageLive rfl rfl rfl rfl rfl rfl rfl
  apply runsV2_step
  · exact evalStepV2_assign_local rfl rfl rfl rfl rfl
      (writePlaceDestV2_local_imm (checkValV2_u64 hLandLt) rfl rfl) rfl
  apply runsV2_step
  · exact evalStepV2_coreCall_contract_ok (hBody := rfl) (hBB := rfl) (hStmt := rfl)
      (hLen := rfl) (hTerm := rfl) (hEmp := rfl) (hDstTy := rfl)
      (hArgs := evalArgOperandsV2_move_const rfl rfl rfl rfl (evalConstLit_u64 len0_lt))
      (hCall := execCoreCall_satSub_u64 _ hLandLt len0_lt)
      (hWr := writePlaceV2_local_imm (checkValV2_u64 hSubLt) rfl rfl)
  apply runsV2_step; exact evalStepV2_storageDead rfl rfl rfl rfl rfl rfl rfl
  apply runsV2_step
  · exact evalStepV2_assign_local rfl rfl rfl rfl
      (evalRvalueV2_cast_move rfl rfl rfl rfl rfl rfl rfl (evalCast_u64_to_u32 hSubLt))
      (writePlaceDestV2_local_imm (checkValV2_u32 hModLt) rfl rfl) rfl
  apply runsV2_step; exact evalStepV2_storageDead rfl rfl rfl rfl rfl rfl rfl
  apply runsV2_step; exact evalStepV2_storageDead rfl rfl rfl rfl rfl rfl rfl
  apply runsV2_done
  · exact evalStepV2_return_entry_ok hCM rfl rfl rfl rfl rfl rfl rfl rfl
      (scalar_no_refs_u32 cm _).1 (scalar_no_refs_u32 cm _).2.1 (scalar_no_refs_u32 cm _).2.2
  · rfl

private theorem body1_wf (q : Query) (hValid : ValidEntryArgsV2 Captured.body_1 q) :
    WellFormedV2 (entryProgForBody Captured.program 1) q := by
  have hInit := ctx1.initStateV2_ok_frameV2 rfl body1_adm hValid
  have hCM : validCallerMemory q.callerMem = true := hValid.1
  have hArgs : checkArgsMatchV2 q.args [.int .i64 false] = true := hValid.2.1
  cases hA : q.args with
  | nil => rw [hA] at hArgs; cases hArgs
  | cons v rest =>
      rw [hA] at hArgs hInit
      rcases checkArgs1_elim hArgs with ⟨rfl, hChk⟩
      rcases u64_val_of_check hChk with ⟨raw, hRaw, rfl⟩
      exact wellFormedV2_of_runsV2 hInit (exec_body1 q.callerMem hCM hRaw)

private theorem body1_behavior {raw : Nat} (hRaw : raw < Nat.pow 2 64) :
    BehaviorV2 (entryProgForBody Captured.program 1) (Spec.mkQuery [Spec.u64Val raw])
      (Spec.u32Out ((Nat.land raw 8589934591 - 4294967296) % Nat.pow 2 32)) := by
  have hValid : ValidEntryArgsV2 Captured.body_1 (Spec.mkQuery [Spec.u64Val raw]) := by
    refine ⟨rfl, ?_, rfl, rfl, rfl⟩
    change (checkValV2 (Spec.u64Val raw) (.int .i64 false) && true) = true
    rw [checkValV2_u64 hRaw]; rfl
  have hInit := ctx1.initStateV2_ok_frameV2 rfl body1_adm hValid
  exact (wellFormed_and_behaviorV2_of_runsV2 hInit (exec_body1 ⟨[]⟩ rfl hRaw)).2

/-! ## Body 2: `free_count_is_disabled(raw: u64) -> bool` -/

private theorem exec_body2 (cm : CallerMemory) (hCM : validCallerMemory cm = true)
    {raw : Nat} (hRaw : raw < Nat.pow 2 64) :
    RunsV2 (entryProgForBody Captured.program 2)
      (fun out => out = .returned ⟨.bool (decide (0 < Nat.land raw 8589934592)), cm⟩)
      (stateV2 (frameV2 2 0 0 [.immediate none, .immediate (some (Spec.u64Val raw)),
        .dead, .dead]) cm (entryMemoryWithCaller cm)) := by
  have hLandLt : Nat.land raw 8589934592 < Nat.pow 2 64 := land_u64_lt hRaw disBit_lt
  apply runsV2_step; exact evalStepV2_storageLive rfl rfl rfl rfl rfl rfl rfl
  apply runsV2_step; exact evalStepV2_storageLive rfl rfl rfl rfl rfl rfl rfl
  apply runsV2_step
  · exact evalStepV2_assign_local rfl rfl rfl rfl rfl
      (writePlaceDestV2_local_imm (checkValV2_u64 hRaw) rfl rfl) rfl
  apply runsV2_step
  · exact evalStepV2_assign_local rfl rfl rfl rfl
      (evalRvalueV2_binOp_move_const (by intro h; cases h) rfl rfl rfl rfl rfl (evalConstLit_u64 disBit_lt)
        (evalBinOp_u64_bitAnd hRaw disBit_lt))
      (writePlaceDestV2_local_imm (checkValV2_u64 hLandLt) rfl rfl) rfl
  apply runsV2_step; exact evalStepV2_storageDead rfl rfl rfl rfl rfl rfl rfl
  apply runsV2_step
  · exact evalStepV2_assign_local rfl rfl rfl rfl
      (evalRvalueV2_binOp_move_const (by intro h; cases h) rfl rfl rfl rfl rfl (evalConstLit_u64 zero64_lt)
        (evalBinOp_u64_gt hLandLt zero64_lt))
      (writePlaceDestV2_local_imm (checkValV2_bool _) rfl rfl) rfl
  apply runsV2_step; exact evalStepV2_storageDead rfl rfl rfl rfl rfl rfl rfl
  apply runsV2_done
  · exact evalStepV2_return_entry_ok hCM rfl rfl rfl rfl rfl rfl rfl rfl
      (scalar_no_refs_bool cm _).1 (scalar_no_refs_bool cm _).2.1 (scalar_no_refs_bool cm _).2.2
  · rfl

private theorem body2_wf (q : Query) (hValid : ValidEntryArgsV2 Captured.body_2 q) :
    WellFormedV2 (entryProgForBody Captured.program 2) q := by
  have hInit := ctx2.initStateV2_ok_frameV2 rfl body2_adm hValid
  have hCM : validCallerMemory q.callerMem = true := hValid.1
  have hArgs : checkArgsMatchV2 q.args [.int .i64 false] = true := hValid.2.1
  cases hA : q.args with
  | nil => rw [hA] at hArgs; cases hArgs
  | cons v rest =>
      rw [hA] at hArgs hInit
      rcases checkArgs1_elim hArgs with ⟨rfl, hChk⟩
      rcases u64_val_of_check hChk with ⟨raw, hRaw, rfl⟩
      exact wellFormedV2_of_runsV2 hInit (exec_body2 q.callerMem hCM hRaw)

private theorem body2_behavior {raw : Nat} (hRaw : raw < Nat.pow 2 64) :
    BehaviorV2 (entryProgForBody Captured.program 2) (Spec.mkQuery [Spec.u64Val raw])
      (Spec.boolOut (decide (0 < Nat.land raw 8589934592))) := by
  have hValid : ValidEntryArgsV2 Captured.body_2 (Spec.mkQuery [Spec.u64Val raw]) := by
    refine ⟨rfl, ?_, rfl, rfl, rfl⟩
    change (checkValV2 (Spec.u64Val raw) (.int .i64 false) && true) = true
    rw [checkValV2_u64 hRaw]; rfl
  have hInit := ctx2.initStateV2_ok_frameV2 rfl body2_adm hValid
  exact (wellFormed_and_behaviorV2_of_runsV2 hInit (exec_body2 ⟨[]⟩ rfl hRaw)).2

/-! ## Body 3: `free_count_pop(raw: u64, num: u32) -> u64` -/

private theorem exec_body3 (cm : CallerMemory) (hCM : validCallerMemory cm = true)
    {raw num : Nat} (hRaw : raw < Nat.pow 2 64) (hNum : num < Nat.pow 2 32) :
    RunsV2 (entryProgForBody Captured.program 3)
      (fun out => out = .returned
        ⟨Spec.u64Val ((raw + (Nat.pow 2 64 - Nat.lor num 17179869184)) % Nat.pow 2 64), cm⟩)
      (stateV2 (frameV2 3 0 0 [.immediate none, .immediate (some (Spec.u64Val raw)),
        .immediate (some (Spec.u32Val num)),
        .dead, .dead, .dead, .dead, .dead, .dead]) cm (entryMemoryWithCaller cm)) := by
  have hNum64 : num < Nat.pow 2 64 := lt_pow64_of_lt_pow32 hNum
  have hLorLt : Nat.lor num 17179869184 < Nat.pow 2 64 := lor_u64_lt hNum64 genBit_lt
  have hResLt : (raw + (Nat.pow 2 64 - Nat.lor num 17179869184)) % Nat.pow 2 64 < Nat.pow 2 64 :=
    Nat.mod_lt _ (by rw [pow2_64]; decide)
  apply runsV2_step; exact evalStepV2_storageLive rfl rfl rfl rfl rfl rfl rfl
  apply runsV2_step; exact evalStepV2_storageLive rfl rfl rfl rfl rfl rfl rfl
  apply runsV2_step
  · exact evalStepV2_assign_local rfl rfl rfl rfl rfl
      (writePlaceDestV2_local_imm (checkValV2_u32 hNum) rfl rfl) rfl
  apply runsV2_step
  · exact evalStepV2_assign_local rfl rfl rfl rfl
      (evalRvalueV2_cast_move rfl rfl rfl rfl rfl rfl rfl (evalCast_u32_to_u64 hNum))
      (writePlaceDestV2_local_imm (checkValV2_u64 hNum64) rfl rfl) rfl
  apply runsV2_step; exact evalStepV2_storageDead rfl rfl rfl rfl rfl rfl rfl
  apply runsV2_step; exact evalStepV2_storageLive rfl rfl rfl rfl rfl rfl rfl
  apply runsV2_step; exact evalStepV2_storageLive rfl rfl rfl rfl rfl rfl rfl
  apply runsV2_step
  · exact evalStepV2_assign_local rfl rfl rfl rfl rfl
      (writePlaceDestV2_local_imm (checkValV2_u64 hNum64) rfl rfl) rfl
  apply runsV2_step
  · exact evalStepV2_assign_local rfl rfl rfl rfl
      (evalRvalueV2_binOp_move_const (by intro h; cases h) rfl rfl rfl rfl rfl (evalConstLit_u64 genBit_lt)
        (evalBinOp_u64_bitOr hNum64 genBit_lt))
      (writePlaceDestV2_local_imm (checkValV2_u64 hLorLt) rfl rfl) rfl
  apply runsV2_step; exact evalStepV2_storageDead rfl rfl rfl rfl rfl rfl rfl
  apply runsV2_step; exact evalStepV2_storageLive rfl rfl rfl rfl rfl rfl rfl
  apply runsV2_step
  · exact evalStepV2_assign_local rfl rfl rfl rfl rfl
      (writePlaceDestV2_local_imm (checkValV2_u64 hRaw) rfl rfl) rfl
  apply runsV2_step; exact evalStepV2_storageLive rfl rfl rfl rfl rfl rfl rfl
  apply runsV2_step
  · exact evalStepV2_assign_local rfl rfl rfl rfl rfl
      (writePlaceDestV2_local_imm (checkValV2_u64 hLorLt) rfl rfl) rfl
  apply runsV2_step
  · exact evalStepV2_sysrootNum_ok (hBody := rfl) (hBB := rfl) (hStmt := rfl) (hEnd := rfl)
      (hTerm := rfl) (hArgs := rfl) (hBin := evalBinOp_u64_sub hRaw hLorLt)
      (hWr := writePlaceV2_local_imm (checkValV2_u64 hResLt) rfl rfl)
  apply runsV2_step; exact evalStepV2_storageDead rfl rfl rfl rfl rfl rfl rfl
  apply runsV2_step; exact evalStepV2_storageDead rfl rfl rfl rfl rfl rfl rfl
  apply runsV2_step; exact evalStepV2_storageDead rfl rfl rfl rfl rfl rfl rfl
  apply runsV2_step; exact evalStepV2_storageDead rfl rfl rfl rfl rfl rfl rfl
  apply runsV2_done
  · exact evalStepV2_return_entry_ok hCM rfl rfl rfl rfl rfl rfl rfl rfl
      (scalar_no_refs_u64 cm _).1 (scalar_no_refs_u64 cm _).2.1 (scalar_no_refs_u64 cm _).2.2
  · rfl

private theorem body3_wf (q : Query) (hValid : ValidEntryArgsV2 Captured.body_3 q) :
    WellFormedV2 (entryProgForBody Captured.program 3) q := by
  have hInit := ctx3.initStateV2_ok_frameV2 rfl body3_adm hValid
  have hCM : validCallerMemory q.callerMem = true := hValid.1
  have hArgs : checkArgsMatchV2 q.args [.int .i64 false, .int .i32 false] = true := hValid.2.1
  cases hA : q.args with
  | nil => rw [hA] at hArgs; cases hArgs
  | cons v1 rest =>
      rw [hA] at hArgs hInit
      rcases checkArgs2_elim hArgs with ⟨v2, rfl, hChk1, hChk2⟩
      rcases u64_val_of_check hChk1 with ⟨raw, hRaw, rfl⟩
      rcases u32_val_of_check hChk2 with ⟨num, hNum, rfl⟩
      exact wellFormedV2_of_runsV2 hInit (exec_body3 q.callerMem hCM hRaw hNum)

private theorem body3_behavior {raw num : Nat} (hRaw : raw < Nat.pow 2 64) (hNum : num < Nat.pow 2 32) :
    BehaviorV2 (entryProgForBody Captured.program 3)
      (Spec.mkQuery [Spec.u64Val raw, Spec.u32Val num])
      (Spec.u64Out ((raw + (Nat.pow 2 64 - Nat.lor num 17179869184)) % Nat.pow 2 64)) := by
  have hValid : ValidEntryArgsV2 Captured.body_3
      (Spec.mkQuery [Spec.u64Val raw, Spec.u32Val num]) := by
    refine ⟨rfl, ?_, rfl, rfl, rfl⟩
    change (checkValV2 (Spec.u64Val raw) (.int .i64 false) &&
      (checkValV2 (Spec.u32Val num) (.int .i32 false) && true)) = true
    rw [checkValV2_u64 hRaw, checkValV2_u32 hNum]; rfl
  have hInit := ctx3.initStateV2_ok_frameV2 rfl body3_adm hValid
  exact (wellFormed_and_behaviorV2_of_runsV2 hInit (exec_body3 ⟨[]⟩ rfl hRaw hNum)).2

/-! ## Body 4: `fresh_alloc_many_next(cur_next: u32, count: u32) -> u32` -/

private theorem exec_body4 (cm : CallerMemory) (hCM : validCallerMemory cm = true)
    {a b : Nat} (ha : a < Nat.pow 2 32) (hb : b < Nat.pow 2 32) :
    RunsV2 (entryProgForBody Captured.program 4)
      (fun out => out = .returned ⟨Spec.u32Val ((a + b) % Nat.pow 2 32), cm⟩)
      (stateV2 (frameV2 4 0 0 [.immediate none, .immediate (some (Spec.u32Val a)),
        .immediate (some (Spec.u32Val b)), .dead, .dead]) cm (entryMemoryWithCaller cm)) := by
  have hResLt : (a + b) % Nat.pow 2 32 < Nat.pow 2 32 := Nat.mod_lt _ (by rw [pow2_32]; decide)
  apply runsV2_step; exact evalStepV2_storageLive rfl rfl rfl rfl rfl rfl rfl
  apply runsV2_step
  · exact evalStepV2_assign_local rfl rfl rfl rfl rfl
      (writePlaceDestV2_local_imm (checkValV2_u32 ha) rfl rfl) rfl
  apply runsV2_step; exact evalStepV2_storageLive rfl rfl rfl rfl rfl rfl rfl
  apply runsV2_step
  · exact evalStepV2_assign_local rfl rfl rfl rfl rfl
      (writePlaceDestV2_local_imm (checkValV2_u32 hb) rfl rfl) rfl
  apply runsV2_step
  · exact evalStepV2_sysrootNum_ok (hBody := rfl) (hBB := rfl) (hStmt := rfl) (hEnd := rfl)
      (hTerm := rfl) (hArgs := rfl) (hBin := evalBinOp_u32_add ha hb)
      (hWr := writePlaceV2_local_imm (checkValV2_u32 hResLt) rfl rfl)
  apply runsV2_step; exact evalStepV2_storageDead rfl rfl rfl rfl rfl rfl rfl
  apply runsV2_step; exact evalStepV2_storageDead rfl rfl rfl rfl rfl rfl rfl
  apply runsV2_done
  · exact evalStepV2_return_entry_ok hCM rfl rfl rfl rfl rfl rfl rfl rfl
      (scalar_no_refs_u32 cm _).1 (scalar_no_refs_u32 cm _).2.1 (scalar_no_refs_u32 cm _).2.2
  · rfl

private theorem body4_wf (q : Query) (hValid : ValidEntryArgsV2 Captured.body_4 q) :
    WellFormedV2 (entryProgForBody Captured.program 4) q := by
  have hInit := ctx4.initStateV2_ok_frameV2 rfl body4_adm hValid
  have hCM : validCallerMemory q.callerMem = true := hValid.1
  have hArgs : checkArgsMatchV2 q.args [.int .i32 false, .int .i32 false] = true := hValid.2.1
  cases hA : q.args with
  | nil => rw [hA] at hArgs; cases hArgs
  | cons v1 rest =>
      rw [hA] at hArgs hInit
      rcases checkArgs2_elim hArgs with ⟨v2, rfl, hChk1, hChk2⟩
      rcases u32_val_of_check hChk1 with ⟨a, ha, rfl⟩
      rcases u32_val_of_check hChk2 with ⟨b, hb, rfl⟩
      exact wellFormedV2_of_runsV2 hInit (exec_body4 q.callerMem hCM ha hb)

private theorem body4_behavior {a b : Nat} (ha : a < Nat.pow 2 32) (hb : b < Nat.pow 2 32) :
    BehaviorV2 (entryProgForBody Captured.program 4)
      (Spec.mkQuery [Spec.u32Val a, Spec.u32Val b])
      (Spec.u32Out ((a + b) % Nat.pow 2 32)) := by
  have hValid : ValidEntryArgsV2 Captured.body_4
      (Spec.mkQuery [Spec.u32Val a, Spec.u32Val b]) := by
    refine ⟨rfl, ?_, rfl, rfl, rfl⟩
    change (checkValV2 (Spec.u32Val a) (.int .i32 false) &&
      (checkValV2 (Spec.u32Val b) (.int .i32 false) && true)) = true
    rw [checkValV2_u32 ha, checkValV2_u32 hb]; rfl
  have hInit := ctx4.initStateV2_ok_frameV2 rfl body4_adm hValid
  exact (wellFormed_and_behaviorV2_of_runsV2 hInit (exec_body4 ⟨[]⟩ rfl ha hb)).2

/-! ## Body 5: `fresh_alloc_many_panics(start_new: u32, count: u32) -> bool` -/

private theorem exec_body5 (cm : CallerMemory) (hCM : validCallerMemory cm = true)
    {a b : Nat} (ha : a < Nat.pow 2 32) (hb : b < Nat.pow 2 32) :
    RunsV2 (entryProgForBody Captured.program 5)
      (fun out => out = .returned ⟨.bool (decide (4294967295 ≤ a + b)), cm⟩)
      (stateV2 (frameV2 5 0 0 [.immediate none, .immediate (some (Spec.u32Val a)),
        .immediate (some (Spec.u32Val b)),
        .dead, .dead, .dead, .immediate none, .dead, .dead]) cm (entryMemoryWithCaller cm)) := by
  have hOptChk : checkValV2 (.optionVal (if a + b < Nat.pow 2 32 then some (Spec.u32Val (a + b)) else none))
      (.option (.int .i32 false)) = true := by
    cases hLt : decide (a + b < Nat.pow 2 32) with
    | true =>
        have hS : a + b < Nat.pow 2 32 := of_decide_eq_true hLt
        simp only [hS, ↓reduceIte]
        exact checkValV2_option_u32 (some (Spec.u32Val (a + b))) (checkValV2_u32 hS)
    | false =>
        have hGe : ¬ (a + b < Nat.pow 2 32) := of_decide_eq_false hLt
        simp only [hGe, ↓reduceIte]
        exact checkValV2_option_u32 none trivial
  apply runsV2_step; exact evalStepV2_storageLive rfl rfl rfl rfl rfl rfl rfl
  apply runsV2_step; exact evalStepV2_storageLive rfl rfl rfl rfl rfl rfl rfl
  apply runsV2_step
  · exact evalStepV2_assign_local rfl rfl rfl rfl rfl
      (writePlaceDestV2_local_imm (checkValV2_u32 ha) rfl rfl) rfl
  apply runsV2_step; exact evalStepV2_storageLive rfl rfl rfl rfl rfl rfl rfl
  apply runsV2_step
  · exact evalStepV2_assign_local rfl rfl rfl rfl rfl
      (writePlaceDestV2_local_imm (checkValV2_u32 hb) rfl rfl) rfl
  apply runsV2_step
  · exact evalStepV2_coreCall_contract_ok (hBody := rfl) (hBB := rfl) (hStmt := rfl)
      (hLen := rfl) (hTerm := rfl) (hEmp := rfl) (hDstTy := rfl) (hArgs := rfl)
      (hCall := execCoreCall_checkedAdd_u32 _ ha hb)
      (hWr := writePlaceV2_local_imm hOptChk rfl rfl)
  apply runsV2_step; exact evalStepV2_storageDead rfl rfl rfl rfl rfl rfl rfl
  apply runsV2_step; exact evalStepV2_storageDead rfl rfl rfl rfl rfl rfl rfl
  apply runsV2_step; exact evalStepV2_nop rfl rfl rfl
  cases hLt : decide (a + b < Nat.pow 2 32) with
  | true =>
      have hS : a + b < Nat.pow 2 32 := of_decide_eq_true hLt
      simp only [hS, ↓reduceIte]
      apply runsV2_step
      · exact evalStepV2_assign_local rfl rfl rfl rfl
          (evalRvalueV2_discriminant_option_some rfl rfl)
          (writePlaceDestV2_local_imm rfl rfl rfl) rfl
      apply runsV2_step
      · rw [evalStepV2_term rfl rfl rfl rfl]; rfl
      apply runsV2_step; exact evalStepV2_storageLive rfl rfl rfl rfl rfl rfl rfl
      apply runsV2_step
      · exact evalStepV2_assign_local rfl rfl rfl rfl
          (evalRvalueV2_use_copy_option_some_field0 rfl rfl)
          (writePlaceDestV2_local_imm (checkValV2_u32 hS) rfl rfl) rfl
      apply runsV2_step; exact evalStepV2_storageLive rfl rfl rfl rfl rfl rfl rfl
      apply runsV2_step
      · exact evalStepV2_assign_local rfl rfl rfl rfl rfl
          (writePlaceDestV2_local_imm (checkValV2_u32 hS) rfl rfl) rfl
      apply runsV2_step
      · exact evalStepV2_assign_local rfl rfl rfl rfl
          (evalRvalueV2_binOp_move_const (by intro h; cases h) rfl rfl rfl rfl rfl (evalConstLit_u32 u32Max_lt)
            (evalBinOp_u32_ge hS u32Max_lt))
          (writePlaceDestV2_local_imm (checkValV2_bool _) rfl rfl) rfl
      apply runsV2_step; exact evalStepV2_storageDead rfl rfl rfl rfl rfl rfl rfl
      apply runsV2_step; exact evalStepV2_storageDead rfl rfl rfl rfl rfl rfl rfl
      apply runsV2_step; exact evalStepV2_goto rfl rfl rfl rfl rfl
      apply runsV2_step; exact evalStepV2_storageDead rfl rfl rfl rfl rfl rfl rfl
      apply runsV2_done
      · exact evalStepV2_return_entry_ok hCM rfl rfl rfl rfl rfl rfl rfl rfl
          (scalar_no_refs_bool cm _).1 (scalar_no_refs_bool cm _).2.1 (scalar_no_refs_bool cm _).2.2
      · rfl
  | false =>
      have hGe : ¬ (a + b < Nat.pow 2 32) := of_decide_eq_false hLt
      simp only [hGe, ↓reduceIte]
      have hGeTrue : decide (4294967295 ≤ a + b) = true := by
        rw [pow2_32] at hGe
        exact decide_eq_true (by omega)
      rw [hGeTrue]
      apply runsV2_step
      · exact evalStepV2_assign_local rfl rfl rfl rfl
          (evalRvalueV2_discriminant_option_none rfl rfl)
          (writePlaceDestV2_local_imm rfl rfl rfl) rfl
      apply runsV2_step
      · rw [evalStepV2_term rfl rfl rfl rfl]; rfl
      apply runsV2_step
      · exact evalStepV2_assign_local rfl rfl rfl rfl
          (by dsimp only [evalRvalueV2, evalOperandToSlotV2]; rw [evalConstLit_bool_true]; rfl)
          (writePlaceDestV2_local_imm (checkValV2_bool true) rfl rfl) rfl
      apply runsV2_step; exact evalStepV2_goto rfl rfl rfl rfl rfl
      apply runsV2_step; exact evalStepV2_storageDead rfl rfl rfl rfl rfl rfl rfl
      apply runsV2_done
      · exact evalStepV2_return_entry_ok hCM rfl rfl rfl rfl rfl rfl rfl rfl
          (scalar_no_refs_bool cm _).1 (scalar_no_refs_bool cm _).2.1 (scalar_no_refs_bool cm _).2.2
      · rfl

private theorem body5_wf (q : Query) (hValid : ValidEntryArgsV2 Captured.body_5 q) :
    WellFormedV2 (entryProgForBody Captured.program 5) q := by
  have hInit := ctx5.initStateV2_ok_frameV2 rfl body5_adm hValid
  have hCM : validCallerMemory q.callerMem = true := hValid.1
  have hArgs : checkArgsMatchV2 q.args [.int .i32 false, .int .i32 false] = true := hValid.2.1
  cases hA : q.args with
  | nil => rw [hA] at hArgs; cases hArgs
  | cons v1 rest =>
      rw [hA] at hArgs hInit
      rcases checkArgs2_elim hArgs with ⟨v2, rfl, hChk1, hChk2⟩
      rcases u32_val_of_check hChk1 with ⟨a, ha, rfl⟩
      rcases u32_val_of_check hChk2 with ⟨b, hb, rfl⟩
      exact wellFormedV2_of_runsV2 hInit (exec_body5 q.callerMem hCM ha hb)

private theorem body5_behavior {a b : Nat} (ha : a < Nat.pow 2 32) (hb : b < Nat.pow 2 32) :
    BehaviorV2 (entryProgForBody Captured.program 5)
      (Spec.mkQuery [Spec.u32Val a, Spec.u32Val b])
      (Spec.boolOut (decide (4294967295 ≤ a + b))) := by
  have hValid : ValidEntryArgsV2 Captured.body_5
      (Spec.mkQuery [Spec.u32Val a, Spec.u32Val b]) := by
    refine ⟨rfl, ?_, rfl, rfl, rfl⟩
    change (checkValV2 (Spec.u32Val a) (.int .i32 false) &&
      (checkValV2 (Spec.u32Val b) (.int .i32 false) && true)) = true
    rw [checkValV2_u32 ha, checkValV2_u32 hb]; rfl
  have hInit := ctx5.initStateV2_ok_frameV2 rfl body5_adm hValid
  exact (wellFormed_and_behaviorV2_of_runsV2 hInit (exec_body5 ⟨[]⟩ rfl ha hb)).2

/-! ## Universal Threshold Theorem for Bug A -/

private theorem lor_genBit_eq_add {n : Nat} (hn : n < Nat.pow 2 32) :
    Nat.lor n 17179869184 = n + 17179869184 := by
  have hAddLt : n + 17179869184 < Nat.pow 2 64 := by rw [pow2_32] at hn; rw [pow2_64]; omega
  have hLorLt : Nat.lor n 17179869184 < Nat.pow 2 64 := lor_u64_lt (lt_pow64_of_lt_pow32 hn) genBit_lt
  have hEq : BitVec.ofNat 64 (Nat.lor n 17179869184) = BitVec.ofNat 64 (n + 17179869184) := by
    apply Anneal.BitVec.eq_of_testBit_eq
    intro i hi
    rw [bv_toNat_ofNat, Nat.mod_eq_of_lt hLorLt, Anneal.NatBitwise.testBit_lor,
      bv_toNat_ofNat, Nat.mod_eq_of_lt hAddLt,
      show (17179869184 : Nat) = Nat.pow 2 34 from rfl, Anneal.NatBitwise.testBit_two_pow]
    cases hlt32 : decide (i < 32) with
    | true =>
        have hi32 : i < 32 := of_decide_eq_true hlt32
        have hNe : decide (34 = i) = false := decide_eq_false (by omega)
        rw [hNe, Bool.or_false]
        have hle : i ≤ 34 := by omega
        have hP : 2 ^ 34 = 2 ^ (34 - i) * 2 ^ i := by
          rw [← Nat.pow_add, Nat.sub_add_cancel hle]
        have hEven : 2 ∣ 2 ^ (34 - i) := by
          have : 34 - i = (34 - i - 1) + 1 := by omega
          rw [this, Nat.pow_succ]; exact ⟨2 ^ (34 - i - 1), by omega⟩
        rw [Anneal.NatBitwise.testBit_eq, Anneal.NatBitwise.testBit_eq]
        change decide ((n / 2 ^ i) % 2 = 1) = decide (((n + 2 ^ 34) / 2 ^ i) % 2 = 1)
        rw [hP, Nat.add_mul_div_right _ _ (Nat.pow_pos (by decide : 0 < 2))]
        rcases hEven with ⟨k, hk⟩
        rw [hk]
        have h1 : (n / 2 ^ i + 2 * k) % 2 = (n / 2 ^ i) % 2 := by omega
        rw [h1]
    | false =>
        have hge32 : 32 ≤ i := Nat.le_of_not_lt (of_decide_eq_false hlt32)
        have hnZero : n.testBit i = false :=
          Anneal.NatBitwise.testBit_eq_false_of_lt
            (Nat.lt_of_lt_of_le hn (Anneal.BitVec.nat_pow_le_pow_right hge32))
        rw [hnZero, Bool.false_or]
        cases hEq34 : decide (i = 34) with
        | true =>
            have h34 : i = 34 := of_decide_eq_true hEq34
            subst h34
            rw [Anneal.NatBitwise.testBit_eq]
            change decide (34 = 34) = decide (((n + 17179869184) / 17179869184) % 2 = 1)
            have hQ : (n + 17179869184) / 17179869184 = 1 := by rw [pow2_32] at hn; omega
            rw [hQ]; rfl
        | false =>
            have hNe34 : i ≠ 34 := of_decide_eq_false hEq34
            have hNe : decide (34 = i) = false := decide_eq_false (fun h => hNe34 h.symm)
            rw [hNe]
            cases hlt34 : decide (i < 34) with
            | true =>
                have hi34 : i < 34 := of_decide_eq_true hlt34
                have hle : i ≤ 34 := by omega
                have hP : 2 ^ 34 = 2 ^ (34 - i) * 2 ^ i := by
                  rw [← Nat.pow_add, Nat.sub_add_cancel hle]
                have hDiv0 : n / 2 ^ i = 0 :=
                  Nat.div_eq_of_lt (Nat.lt_of_lt_of_le hn (Anneal.BitVec.nat_pow_le_pow_right hge32))
                have hEven : 2 ∣ 2 ^ (34 - i) := by
                  have : 34 - i = (34 - i - 1) + 1 := by omega
                  rw [this, Nat.pow_succ]; exact ⟨2 ^ (34 - i - 1), by omega⟩
                rw [Anneal.NatBitwise.testBit_eq]
                change false = decide (((n + 2 ^ 34) / 2 ^ i) % 2 = 1)
                rw [hP, Nat.add_mul_div_right _ _ (Nat.pow_pos (by decide : 0 < 2)), hDiv0, Nat.zero_add]
                rcases hEven with ⟨k, hk⟩
                rw [hk]
                have hMod0 : (2 * k) % 2 = 0 := by omega
                rw [hMod0]; rfl
            | false =>
                have hge34 : 34 ≤ i := Nat.le_of_not_lt (of_decide_eq_false hlt34)
                have hGt34 : 35 ≤ i := by omega
                have hSumLt : n + Nat.pow 2 34 < Nat.pow 2 i := by
                  have h1 : n + Nat.pow 2 34 < Nat.pow 2 35 := by
                    rw [show Nat.pow 2 34 = 17179869184 from rfl,
                        show Nat.pow 2 35 = 34359738368 from rfl]
                    rw [pow2_32] at hn; omega
                  exact Nat.lt_of_lt_of_le h1 (Anneal.BitVec.nat_pow_le_pow_right hGt34)
                exact (Anneal.NatBitwise.testBit_eq_false_of_lt hSumLt).symm
  have hToNat := congrArg BitVec.toNat hEq
  rw [bv_toNat_ofNat, Nat.mod_eq_of_lt hLorLt, bv_toNat_ofNat, Nat.mod_eq_of_lt hAddLt] at hToNat
  exact hToNat

private theorem land_two_pow_eq_u64 {x : Nat} (hx : x < Nat.pow 2 64) {k : Nat} (hk : k < 64) :
    Nat.land x (Nat.pow 2 k) = if x.testBit k then Nat.pow 2 k else 0 := by
  have hkLt : Nat.pow 2 k < Nat.pow 2 64 := Nat.pow_lt_pow_right (by decide : 1 < 2) hk
  have hLandLt : Nat.land x (Nat.pow 2 k) < Nat.pow 2 64 := land_u64_lt hx hkLt
  have hRhsLt : (if x.testBit k then Nat.pow 2 k else 0) < Nat.pow 2 64 := by
    cases x.testBit k
    · exact zero64_lt
    · exact hkLt
  have hEq : BitVec.ofNat 64 (Nat.land x (Nat.pow 2 k)) =
      BitVec.ofNat 64 (if x.testBit k then Nat.pow 2 k else 0) := by
    apply Anneal.BitVec.eq_of_testBit_eq
    intro i hi
    rw [bv_toNat_ofNat, Nat.mod_eq_of_lt hLandLt, Anneal.NatBitwise.testBit_land,
      Anneal.NatBitwise.testBit_two_pow, bv_toNat_ofNat, Nat.mod_eq_of_lt hRhsLt]
    cases htb : x.testBit k with
    | true =>
        simp only [↓reduceIte]
        rw [Anneal.NatBitwise.testBit_two_pow]
        cases hEqI : decide (k = i) with
        | true =>
            have hki : k = i := of_decide_eq_true hEqI
            subst hki
            rw [htb, Bool.true_and]
        | false =>
            rw [Bool.and_false]
    | false =>
        simp only [Bool.false_eq_true, ↓reduceIte]
        rw [Anneal.NatBitwise.testBit_eq_false_of_lt (Nat.pow_pos (by decide : 0 < 2))]
        cases hEqI : decide (k = i) with
        | true =>
            have hki : k = i := of_decide_eq_true hEqI
            subst hki
            rw [htb, Bool.false_and]
        | false =>
            rw [Bool.and_false]
  have hToNat := congrArg BitVec.toNat hEq
  rw [bv_toNat_ofNat, Nat.mod_eq_of_lt hLandLt, bv_toNat_ofNat, Nat.mod_eq_of_lt hRhsLt] at hToNat
  exact hToNat

private theorem land_pow2_sub_one_u64 {x : Nat} (hx : x < Nat.pow 2 64) {k : Nat} (hk : k < 64) :
    Nat.land x (Nat.pow 2 k - 1) = x % Nat.pow 2 k := by
  have hkLt : Nat.pow 2 k - 1 < Nat.pow 2 64 :=
    Nat.lt_of_le_of_lt (Nat.sub_le _ _) (Nat.pow_lt_pow_right (by decide : 1 < 2) hk)
  have hLandLt : Nat.land x (Nat.pow 2 k - 1) < Nat.pow 2 64 := land_u64_lt hx hkLt
  have hModLt : x % Nat.pow 2 k < Nat.pow 2 64 :=
    Nat.lt_trans (Nat.mod_lt _ (Nat.pow_pos (by decide : 0 < 2)))
      (Nat.pow_lt_pow_right (by decide : 1 < 2) hk)
  have hEq : BitVec.ofNat 64 (Nat.land x (Nat.pow 2 k - 1)) =
      BitVec.ofNat 64 (x % Nat.pow 2 k) := by
    apply Anneal.BitVec.eq_of_testBit_eq
    intro i hi
    rw [bv_toNat_ofNat, Nat.mod_eq_of_lt hLandLt, Anneal.NatBitwise.testBit_land,
      Anneal.NatBitwise.testBit_two_pow_sub_one, bv_toNat_ofNat, Nat.mod_eq_of_lt hModLt]
    change (x.testBit i && decide (i < k)) = (Nat.mod x (Nat.pow 2 k)).testBit i
    rw [Anneal.NatBitwise.testBit_mod_two_pow]
    cases decide (i < k) <;> simp [Bool.and_true, Bool.and_false, Bool.true_and, Bool.false_and]
  have hToNat := congrArg BitVec.toNat hEq
  rw [bv_toNat_ofNat, Nat.mod_eq_of_lt hLandLt, bv_toNat_ofNat, Nat.mod_eq_of_lt hModLt] at hToNat
  exact hToNat

private theorem bugA_universal (n1 n2 : BitVec 32)
    (hSum : 4294967296 < n1.toNat + n2.toNat) :
    ∃ s1 s2 len2 : Nat,
      BehaviorV2 (entryProgForBody Captured.program 3)
        (Spec.mkQuery [Spec.u64Val Spec.s0Bits, Spec.u32Val n1.toNat]) (Spec.u64Out s1) ∧
      BehaviorV2 (entryProgForBody Captured.program 3)
        (Spec.mkQuery [Spec.u64Val s1, Spec.u32Val n2.toNat]) (Spec.u64Out s2) ∧
      BehaviorV2 (entryProgForBody Captured.program 2)
        (Spec.mkQuery [Spec.u64Val s2]) (Spec.boolOut true) ∧
      BehaviorV2 (entryProgForBody Captured.program 1)
        (Spec.mkQuery [Spec.u64Val s2]) (Spec.u32Out len2) ∧
      0 < len2 := by
  have hn1 : n1.toNat < Nat.pow 2 32 := n1.isLt
  have hn2 : n2.toNat < Nat.pow 2 32 := n2.isLt
  have hn1' : n1.toNat < 4294967296 := by rw [pow2_32] at hn1; exact hn1
  have hn2' : n2.toNat < 4294967296 := by rw [pow2_32] at hn2; exact hn2
  have h1 := body3_behavior len0_lt hn1
  rw [lor_genBit_eq_add hn1] at h1
  let s1 := 18446744060824649728 - n1.toNat
  have hs1Eq : (4294967296 + (Nat.pow 2 64 - (n1.toNat + 17179869184))) % Nat.pow 2 64 = s1 := by
    dsimp only [s1]
    rw [pow2_64]
    omega
  rw [hs1Eq] at h1
  have hs1Lt : s1 < Nat.pow 2 64 := by
    dsimp only [s1]
    rw [pow2_64]
    omega
  have h2 := body3_behavior hs1Lt hn2
  rw [lor_genBit_eq_add hn2] at h2
  let s2 := 18446744043644780544 - (n1.toNat + n2.toNat)
  have hs2Eq : (s1 + (Nat.pow 2 64 - (n2.toNat + 17179869184))) % Nat.pow 2 64 = s2 := by
    dsimp only [s1, s2]
    rw [pow2_64]
    omega
  rw [hs2Eq] at h2
  have hs2Lt : s2 < Nat.pow 2 64 := by
    dsimp only [s2]
    rw [pow2_64]
    omega
  have hBit33 : s2.testBit 33 = true := by
    rw [Anneal.NatBitwise.testBit_eq]
    dsimp only [s2]
    change decide (((18446744043644780544 - (n1.toNat + n2.toNat)) / 8589934592) % 2 = 1) = true
    have hDiv : (18446744043644780544 - (n1.toNat + n2.toNat)) / 8589934592 = 2147483643 := by
      apply Nat.div_eq_of_lt_le
      · omega
      · omega
    rw [hDiv]; rfl
  have hDis := body2_behavior hs2Lt
  have hDisTrue : decide (0 < Nat.land s2 8589934592) = true := by
    rw [show (8589934592 : Nat) = Nat.pow 2 33 from rfl,
      land_two_pow_eq_u64 hs2Lt (by decide : 33 < 64), hBit33]
    decide
  rw [hDisTrue] at hDis
  have hLen := body1_behavior hs2Lt
  let len2 := (Nat.land s2 8589934591 - 4294967296) % Nat.pow 2 32
  have hLenMod : Nat.land s2 8589934591 = s2 % 8589934592 := by
    rw [show (8589934591 : Nat) = Nat.pow 2 33 - 1 from rfl,
        show (8589934592 : Nat) = Nat.pow 2 33 from rfl]
    exact land_pow2_sub_one_u64 hs2Lt (by decide : 33 < 64)
  have hLenPos : 0 < len2 := by
    dsimp only [len2]
    rw [hLenMod, pow2_32]
    dsimp only [s2]
    have hS2Mod : (18446744043644780544 - (n1.toNat + n2.toNat)) % 8589934592 =
        12884901888 - (n1.toNat + n2.toNat) := by
      have hMul : 18446744043644780544 - (n1.toNat + n2.toNat) =
          (12884901888 - (n1.toNat + n2.toNat)) + 2147483643 * 8589934592 := by omega
      rw [hMul, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (by omega)]
    rw [hS2Mod]
    omega
  exact ⟨s1, s2, len2, h1, h2, hDis, hLen, hLenPos⟩

/-! ## Concrete Witnesses & Final Verification Theorem -/

private theorem property_holds : Spec.remoteAllocatorBugs Captured.program := by
  have h0Valid : ValidEntryArgsV2 Captured.body_0 (Spec.mkQuery []) :=
    ⟨rfl, rfl, rfl, rfl, rfl⟩
  have hs0Lt : Spec.s0Bits < Nat.pow 2 64 := by rw [pow2_64]; decide
  have hs1Lt : Spec.s1Bits < Nat.pow 2 64 := by rw [pow2_64]; decide
  have hs2Lt : Spec.s2Bits < Nat.pow 2 64 := by rw [pow2_64]; decide
  have hsA1Lt : Spec.sAfter1Bits < Nat.pow 2 64 := by rw [pow2_64]; decide
  have hsA1MLt : Spec.sAfter1MaxBits < Nat.pow 2 64 := by rw [pow2_64]; decide
  have h0_32 : (0 : Nat) < Nat.pow 2 32 := by rw [pow2_32]; decide
  have h1_32 : (1 : Nat) < Nat.pow 2 32 := by rw [pow2_32]; decide
  have h2_32 : (2 : Nat) < Nat.pow 2 32 := by rw [pow2_32]; decide
  refine ⟨(body0_run _ h0Valid).2, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
    bugA_universal, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · have h := body1_behavior hs0Lt
    rw [show (Nat.land Spec.s0Bits 8589934591 - 4294967296) % Nat.pow 2 32 = 0 from rfl] at h
    exact h
  · have h := body2_behavior hs0Lt
    rw [show decide (0 < Nat.land Spec.s0Bits 8589934592) = false from rfl] at h
    exact h
  · have h := body3_behavior hs0Lt u32Max_lt
    rw [show (Spec.s0Bits + (Nat.pow 2 64 - Nat.lor 4294967295 17179869184)) % Nat.pow 2 64 = Spec.s1Bits from rfl] at h
    exact h
  · have h := body1_behavior hs1Lt
    rw [show (Nat.land Spec.s1Bits 8589934591 - 4294967296) % Nat.pow 2 32 = 0 from rfl] at h
    exact h
  · have h := body2_behavior hs1Lt
    rw [show decide (0 < Nat.land Spec.s1Bits 8589934592) = false from rfl] at h
    exact h
  · have h := body5_behavior h0_32 u32Max_lt
    rw [show decide (4294967295 ≤ 0 + 4294967295) = true from rfl] at h
    exact h
  · have h := body3_behavior hs1Lt h2_32
    rw [show (Spec.s1Bits + (Nat.pow 2 64 - Nat.lor 2 17179869184)) % Nat.pow 2 64 = Spec.s2Bits from rfl] at h
    exact h
  · have h := body5_behavior u32Max_lt h2_32
    rw [show decide (4294967295 ≤ 4294967295 + 2) = true from rfl] at h
    exact h
  · have h := body2_behavior hs2Lt
    rw [show decide (0 < Nat.land Spec.s2Bits 8589934592) = true from rfl] at h
    exact h
  · have h := body1_behavior hs2Lt
    rw [show (Nat.land Spec.s2Bits 8589934591 - 4294967296) % Nat.pow 2 32 = Spec.u32Max from rfl] at h
    exact h
  · have h := body3_behavior hs0Lt h1_32
    rw [show (Spec.s0Bits + (Nat.pow 2 64 - Nat.lor 1 17179869184)) % Nat.pow 2 64 = Spec.sAfter1Bits from rfl] at h
    exact h
  · have h := body3_behavior hsA1Lt u32Max_lt
    rw [show (Spec.sAfter1Bits + (Nat.pow 2 64 - Nat.lor 4294967295 17179869184)) % Nat.pow 2 64 = Spec.sAfter1MaxBits from rfl] at h
    exact h
  · have h := body1_behavior hsA1MLt
    rw [show (Nat.land Spec.sAfter1MaxBits 8589934591 - 4294967296) % Nat.pow 2 32 = 0 from rfl] at h
    exact h
  · have h := body2_behavior hsA1MLt
    rw [show decide (0 < Nat.land Spec.sAfter1MaxBits 8589934592) = false from rfl] at h
    exact h
  · have h := body4_behavior h1_32 u32Max_lt
    rw [show (1 + 4294967295) % Nat.pow 2 32 = 0 from rfl] at h
    exact h
  · have h := body5_behavior h1_32 u32Max_lt
    rw [show decide (4294967295 ≤ 1 + 4294967295) = true from rfl] at h
    exact h

public theorem verify : Expected.claim := by
  refine ⟨rfl, rfl, rfl, rfl, rfl, rfl, ?_, property_holds⟩
  intro id body found
  match id with
  | 0 =>
      have same : Captured.program.bodies[0] = body := Option.some.inj found
      subst body
      exact ⟨found, rfl, fun q hValid _ => (body0_run q hValid).1⟩
  | 1 =>
      have same : Captured.program.bodies[1] = body := Option.some.inj found
      subst body
      exact ⟨found, rfl, fun q hValid _ => body1_wf q hValid⟩
  | 2 =>
      have same : Captured.program.bodies[2] = body := Option.some.inj found
      subst body
      exact ⟨found, rfl, fun q hValid _ => body2_wf q hValid⟩
  | 3 =>
      have same : Captured.program.bodies[3] = body := Option.some.inj found
      subst body
      exact ⟨found, rfl, fun q hValid _ => body3_wf q hValid⟩
  | 4 =>
      have same : Captured.program.bodies[4] = body := Option.some.inj found
      subst body
      exact ⟨found, rfl, fun q hValid _ => body4_wf q hValid⟩
  | 5 =>
      have same : Captured.program.bodies[5] = body := Option.some.inj found
      subst body
      exact ⟨found, rfl, fun q hValid _ => body5_wf q hValid⟩
  | _ + 6 => cases found

end Proof
