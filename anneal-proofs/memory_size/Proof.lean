module
prelude
public import Expected
import Init.Omega
import Anneal.BitVec
import Anneal.MirWp.Core
import Anneal.MirWp.Scalars
import Anneal.MirWp.V2Memory.Refs
import Anneal.MirWp.V2StepShield
import Anneal.MirWp.LeBytesBridge
import Anneal.MirTotal.Ops

namespace Proof

open Trusted.MirAst Trusted.MirSemantics Anneal.MirWp Anneal.MirWp.V2Memory
  Anneal.MirWp.LeBytesBridge Anneal.MirTotal

/-! ## Arithmetic & BitVec Helpers -/

private theorem pow2_8 : Nat.pow 2 8 = 256 := rfl
private theorem pow2_16 : Nat.pow 2 16 = 65536 := rfl
private theorem pow2_32 : Nat.pow 2 32 = 4294967296 := rfl
private theorem pow2_64 : Nat.pow 2 64 = 18446744073709551616 := rfl

private theorem pow64_le_pow128 : Nat.pow 2 64 ≤ Nat.pow 2 128 :=
  Anneal.BitVec.nat_pow_le_pow_right (by decide : 64 ≤ 128)

private theorem lt_pow128_of_lt_pow64 {n : Nat} (h : n < Nat.pow 2 64) :
    n < Nat.pow 2 128 :=
  Nat.lt_of_lt_of_le h pow64_le_pow128

private theorem bv_toNat_ofNat (w k : Nat) : (BitVec.ofNat w k).toNat = k % Nat.pow 2 w := rfl

private theorem u64Lit_toNat {n : Nat} (hn : n < Nat.pow 2 64) :
    (BitVec.ofNat 128 n).toNat = n := by
  rw [bv_toNat_ofNat, Nat.mod_eq_of_lt (lt_pow128_of_lt_pow64 hn)]

private theorem truncateBits_u64 {n : Nat} (hn : n < Nat.pow 2 64) :
    truncateBits .i64 (BitVec.ofNat 128 n) = BitVec.ofNat 128 n :=
  truncateBits_of_toNat_lt (by rw [u64Lit_toNat hn]; exact hn)

private theorem truncateBits_usize {n : Nat} (hn : n < Nat.pow 2 64) :
    truncateBits .isize (BitVec.ofNat 128 n) = BitVec.ofNat 128 n :=
  truncateBits_of_toNat_lt (by rw [u64Lit_toNat hn]; exact hn)

private theorem truncateBits_usize_lt (bits : BitVec 128) :
    (truncateBits .isize bits).toNat < Nat.pow 2 64 := by
  have h1 : (truncateBits .isize bits).toNat = (BitVec.extractLsb 63 0 bits).toNat % Nat.pow 2 128 := rfl
  rw [h1]
  have h2 : (BitVec.extractLsb 63 0 bits).toNat < Nat.pow 2 64 := (BitVec.extractLsb 63 0 bits).isLt
  rw [Nat.mod_eq_of_lt (lt_pow128_of_lt_pow64 h2)]
  exact h2

private theorem evalCast_usize_to_u64 {n : Nat} (hn : n < Nat.pow 2 64) :
    evalIntToIntCast (.scalar ⟨.isize, false, BitVec.ofNat 128 n⟩) (.int .i64 false) =
      .ok (.scalar ⟨.i64, false, BitVec.ofNat 128 n⟩) := by
  dsimp only [evalIntToIntCast, intLikeBits]
  rw [if_neg (by decide), truncateBits_usize hn, u64Lit_toNat hn]
  dsimp only
  rw [truncateBits_u64 hn]

private theorem evalCast_u64_to_usize {n : Nat} (hn : n < Nat.pow 2 64) :
    evalIntToIntCast (.scalar ⟨.i64, false, BitVec.ofNat 128 n⟩) (.int .isize false) =
      .ok (.scalar ⟨.isize, false, BitVec.ofNat 128 n⟩) := by
  dsimp only [evalIntToIntCast, intLikeBits]
  rw [if_neg (by decide), truncateBits_u64 hn, u64Lit_toNat hn]
  dsimp only
  rw [truncateBits_usize hn]

private theorem checkValV2_u64 {n : Nat} (hn : n < Nat.pow 2 64) :
    checkValV2 (.scalar ⟨.i64, false, BitVec.ofNat 128 n⟩) (.int .i64 false) = true :=
  checkValV2_int_iff.mpr ⟨BitVec.ofNat 128 n, rfl, truncateBits_u64 hn⟩

private theorem checkValV2_usize {n : Nat} (hn : n < Nat.pow 2 64) :
    checkValV2 (.scalar ⟨.isize, false, BitVec.ofNat 128 n⟩) (.int .isize false) = true :=
  checkValV2_int_iff.mpr ⟨BitVec.ofNat 128 n, rfl, truncateBits_usize hn⟩

private theorem checkValV2_ty0 {n : Nat} (hn : n < Nat.pow 2 64) :
    checkValV2 (.tuple [.scalar ⟨.i64, false, BitVec.ofNat 128 n⟩]) Captured.ty_0 = true := by
  dsimp only [Captured.ty_0, checkValV2]
  change checkValV2 (.scalar ⟨.i64, false, BitVec.ofNat 128 n⟩) (.int .i64 false) && true = true
  rw [checkValV2_u64 hn]
  rfl

private theorem evalConstLit_u64_1024 :
    evalConstLit (.int .i64 false) (.scalar (BitVec.ofNat 128 1024)) =
      .ok (.scalar ⟨.i64, false, BitVec.ofNat 128 1024⟩) := by
  dsimp only [evalConstLit]
  have h1024 : (1024 : Nat) < Nat.pow 2 64 := by rw [pow2_64]; decide
  rw [truncateBits_u64 h1024, bv128_bne_self_eq_false]
  rfl

private theorem evalMul_1024_1024 :
    evalBinOp .mul (.scalar ⟨.i64, false, BitVec.ofNat 128 1024⟩)
      (.scalar ⟨.i64, false, BitVec.ofNat 128 1024⟩) =
      .ok (.scalar ⟨.i64, false, BitVec.ofNat 128 1048576⟩) := by
  rw [← evalBinOpComp_eq]; rfl

private theorem evalMul_1048576_1024 :
    evalBinOp .mul (.scalar ⟨.i64, false, BitVec.ofNat 128 1048576⟩)
      (.scalar ⟨.i64, false, BitVec.ofNat 128 1024⟩) =
      .ok (.scalar ⟨.i64, false, BitVec.ofNat 128 1073741824⟩) := by
  rw [← evalBinOpComp_eq]; rfl

private theorem evalMul_1073741824_1024 :
    evalBinOp .mul (.scalar ⟨.i64, false, BitVec.ofNat 128 1073741824⟩)
      (.scalar ⟨.i64, false, BitVec.ofNat 128 1024⟩) =
      .ok (.scalar ⟨.i64, false, BitVec.ofNat 128 1099511627776⟩) := by
  rw [← evalBinOpComp_eq]; rfl

private theorem decodeScalar_u64 {n : Nat} (hn : n < Nat.pow 2 64) :
    decodeScalar ⟨.i64, false, BitVec.ofNat 128 n⟩ = Int.ofNat n := by
  dsimp only [decodeScalar]
  rw [if_neg (by decide), truncateBits_u64 hn, u64Lit_toNat hn]

private theorem evalBinOp_ge_u64 {a b : Nat}
    (ha : a < Nat.pow 2 64) (hb : b < Nat.pow 2 64) :
    evalBinOp .ge (.scalar ⟨.i64, false, BitVec.ofNat 128 a⟩)
      (.scalar ⟨.i64, false, BitVec.ofNat 128 b⟩) =
      .ok (.bool (decide (b ≤ a))) := by
  have hGe := (evalBinOp_cmp_eq .i64 false (BitVec.ofNat 128 a) (BitVec.ofNat 128 b)).2.2.2.2.2
  rw [hGe, decodeScalar_u64 ha, decodeScalar_u64 hb]
  apply congrArg Except.ok
  apply congrArg Val.bool
  exact decide_eq_decide.mpr ⟨fun h => Int.ofNat_le.mp h, fun h => Int.ofNat_le.mpr h⟩

private theorem lt_pow64_1024 : (1024 : Nat) < Nat.pow 2 64 := by rw [pow2_64]; decide
private theorem lt_pow64_1048576 : (1048576 : Nat) < Nat.pow 2 64 := by rw [pow2_64]; decide
private theorem lt_pow64_1073741824 : (1073741824 : Nat) < Nat.pow 2 64 := by rw [pow2_64]; decide
private theorem lt_pow64_1099511627776 : (1099511627776 : Nat) < Nat.pow 2 64 := by rw [pow2_64]; decide

private theorem list_take_self {α : Type} : ∀ (xs : List α), xs.take xs.length = xs
  | [] => rfl
  | x :: xs => by dsimp only [List.length, List.take]; rw [list_take_self xs]

private theorem list_take_drop_zero_eq {α : Type} (xs : List α) (k : Nat) (hLen : xs.length = k) :
    (xs.drop 0).take k = xs := by
  dsimp only [List.drop]
  rw [← hLen, list_take_self]

/-! ## Reference & Memory-Read Lemmas for `&MemorySize` -/

private abbrev ReadField0Ok (mem : MemoryState) (pv : PtrVal) (n : Nat) : Prop :=
  ∀ locals : List LocalSlot,
    readDerefProjectedV2 locals mem true Captured.ty_0 (.immediate (some (.ptr pv)))
      [.field 0 (.int .i64 false)] =
      .ok (.int .i64 false, some (.scalar ⟨.i64, false, BitVec.ofNat 128 n⟩), locals, mem)

private theorem ty0_pointee_ok :
    (!isSupportedV2PointeeTy Captured.ty_0 && !isOwnedDataTyV2 Captured.ty_0) = false := rfl

private theorem ite_false_eq_true {α : Type} {d : Decidable (false = true)} (a b : α) :
    @ite α (false = true) d a b = b := by
  cases d with
  | isTrue h => cases h
  | isFalse _ => rfl

private theorem ite_true_eq_true {α : Type} {d : Decidable (true = true)} (a b : α) :
    @ite α (true = true) d a b = a := by
  cases d with
  | isTrue _ => rfl
  | isFalse h => exact False.elim (h rfl)

private theorem ite_not_true_eq_true {α : Type} {d : Decidable ((!true) = true)} (a b : α) :
    @ite α ((!true) = true) d a b = b := by
  cases d with
  | isTrue h => cases h
  | isFalse _ => rfl

private theorem ite_not_false_eq_true {α : Type} {d : Decidable ((!false) = true)} (a b : α) :
    @ite α ((!false) = true) d a b = a := by
  cases d with
  | isTrue _ => rfl
  | isFalse h => exact False.elim (h rfl)

private theorem isUnsizedTy_ty0 : isUnsizedTy Captured.ty_0 = false := rfl
private theorem isSupported_usize : isSupportedV2LocalTy (.int .isize false) = true := rfl
private theorem isSupported_u64 : isSupportedV2LocalTy (.int .i64 false) = true := rfl
private theorem i64_beq_self : MirTy.beq (.int .i64 false) (.int .i64 false) = true := rfl
private theorem usize_beq_self : MirTy.beq (.int .isize false) (.int .isize false) = true := rfl
private theorem isIntLike_usize : isIntLikeTy (.int .isize false) = true := rfl
private theorem isIntLike_u64 : isIntLikeTy (.int .i64 false) = true := rfl
private theorem isPrim_u64 : isPrimitiveReadableTy (.int .i64 false) = true := rfl
private theorem underAligned_ty0 :
    underAlignedPlaceAlignV2 (.rawPtr .shared Captured.ty_0)
      [.deref, .field 0 (.int .i64 false)] = none := rfl

private theorem ty0_beq_self : MirTy.beq Captured.ty_0 Captured.ty_0 = true := rfl
private theorem beq_8_0_false : Nat.beq 8 0 = false := rfl

private theorem ite_or_not_true {α : Type} {d : Decidable ((!true || !true) = true)} (a b : α) :
    @ite α ((!true || !true) = true) d a b = b := by
  cases d with
  | isTrue h => cases h
  | isFalse _ => rfl

private theorem ite_deref_guard_false {α : Type}
    {d : Decidable ((!true || true && (!true || !true) || !true && Nat.blt 0 8 && !true || !true) = true)}
    (a b : α) :
    @ite α ((!true || true && (!true || !true) || !true && Nat.blt 0 8 && !true || !true) = true) d a b = b := by
  cases d with
  | isTrue h => cases h
  | isFalse _ => rfl

private theorem ite_readBytes_guard_false {α : Type}
    {d : Decidable ((!true || !true || !true) = true)} (a b : α) :
    @ite α ((!true || !true || !true) = true) d a b = b := by
  cases d with
  | isTrue h => cases h
  | isFalse _ => rfl

private theorem i64_layout :
    layoutOfTyV2 (.int .i64 false) = some { size := 8, alignLog2 := 3 } := rfl

private theorem ty0_layout :
    layoutOfTyV2 Captured.ty_0 = some { size := 8, alignLog2 := 3 } := rfl

private theorem read_memorySize_of_refValid (mem : MemoryState) (pv : PtrVal)
    (hRef : refValidInMem mem .shared Captured.ty_0 (.ptr pv) = .ok ()) :
    ∃ n : Nat, n < Nat.pow 2 64 ∧ ReadField0Ok mem pv n := by
  unfold refValidInMem at hRef
  rw [ty0_pointee_ok, ty0_layout] at hRef
  dsimp only at hRef
  cases hAid : pv.allocId with
  | none =>
      rw [hAid] at hRef
      dsimp only at hRef
      have h8 : Nat.blt 0 8 = true := rfl
      rw [h8, Bool.or_true] at hRef
      cases hRef
  | some aid =>
      rw [hAid] at hRef
      dsimp only at hRef
      cases hFind : findAllocation aid mem.allocations with
      | none => rw [hFind] at hRef; cases hRef
      | some a =>
          rw [hFind] at hRef
          dsimp only at hRef
          cases hLive : a.live with
          | false => rw [hLive] at hRef; cases hRef
          | true =>
              cases hInb : isInBounds a pv.offsetBytes.toNat 8 with
              | false => rw [hLive, hInb] at hRef; cases hRef
              | true =>
                  cases hAl : isAligned a pv.offsetBytes.toNat 3 with
                  | false => rw [hLive, hInb, hAl] at hRef; cases hRef
                  | true =>
                      rw [hLive, hInb, hAl] at hRef
                      let sliceBytes := (a.bytes.drop pv.offsetBytes.toNat).take 8
                      change (match decodeValV2 profileV2TargetEndian Captured.ty_0 sliceBytes with
                        | .ok (some decVal) => recOwnedValidFromV2 mem false [aid] Captured.ty_0 decVal
                        | .ok none => .error .undefined
                        | .error k => .error k) = .ok () at hRef
                      cases hLen : Nat.beq sliceBytes.length 8 with
                      | false =>
                          unfold decodeValV2 at hRef
                          rw [ty0_layout] at hRef
                          dsimp only at hRef
                          rw [hLen] at hRef
                          cases hRef
                      | true =>
                          have hSliceLen : sliceBytes.length = 8 := Nat.eq_of_beq_eq_true hLen
                          unfold decodeValV2 at hRef
                          rw [ty0_layout] at hRef
                          dsimp only at hRef
                          rw [hLen] at hRef
                          dsimp only [Captured.ty_0, decodeStructFieldsV2] at hRef
                          rw [i64_layout] at hRef
                          dsimp only at hRef
                          rw [list_take_drop_zero_eq sliceBytes 8 hSliceLen] at hRef
                          have hDecInt : ∃ n : Nat, n < Nat.pow 2 64 ∧
                              decodeValV2 profileV2TargetEndian (.int .i64 false) sliceBytes =
                                .ok (some (.scalar ⟨.i64, false, BitVec.ofNat 128 n⟩)) := by
                            cases hInit : initBytes? sliceBytes with
                            | none =>
                                dsimp only [decodeValV2, decodeVal, layoutOfTy, intLayout, IntWidth.byteSize] at hRef
                                rw [ite_not_true_eq_true] at hRef
                                rw [hLen, ite_not_true_eq_true] at hRef
                                rw [hInit] at hRef
                                cases hRef
                            | some raw =>
                                have hRawLen : raw.length = 8 := by
                                  have := initBytes?_length hInit
                                  omega
                                refine ⟨decodeUInt profileV2TargetEndian raw, ?_, ?_⟩
                                · have hLt := decodeUInt_lt profileV2TargetEndian raw
                                  rw [hRawLen] at hLt
                                  exact hLt
                                · exact (decodeVal_int_of_initBytes? profileV2TargetEndian .i64 false
                                    hSliceLen hInit).1
                          let ⟨n, hn, hDec⟩ := hDecInt
                          refine ⟨n, hn, ?_⟩
                          intro locals
                          unfold readDerefProjectedV2
                          rw [isUnsizedTy_ty0, ite_false_eq_true, ty0_layout]
                          dsimp only [Captured.ty_0, projectMemoryLayoutV2, Trusted.MirSemantics.getElem?, Nat.add_zero]
                          rw [i64_beq_self, ite_not_true_eq_true]
                          dsimp only
                          rw [i64_layout]
                          dsimp only
                          rw [hAid]
                          dsimp only
                          rw [hFind]
                          dsimp only
                          rw [hLive, hInb, hAl, Nat.add_zero]
                          have hOffLt : Nat.blt pv.offsetBytes.toNat (Nat.pow 2 64) = true := by
                            have hU64 : pv.offsetBytes.toNat < Nat.pow 2 64 := pv.offsetBytes.toBitVec.isLt
                            exact (Iff.of_eq Nat.blt_eq).mpr hU64
                          rw [hOffLt, ite_deref_guard_false]
                          dsimp only [loadPlaceLeafAtV2]
                          rw [underAligned_ty0]
                          dsimp only [loadIndirectV2]
                          rw [i64_layout]
                          dsimp only [readBytes]
                          rw [hFind]
                          dsimp only
                          rw [beq_8_0_false, ite_false_eq_true, hLive, hInb, hAl, ite_readBytes_guard_false]
                          dsimp only
                          rw [hDec]

private theorem u64LeBytes_len (n : Nat) : (Spec.u64LeBytes n).length = 8 := by
  dsimp only [Spec.u64LeBytes]
  rw [Anneal.MirWp.LeBytesBridge.list_length_map, Anneal.MirWp.LeBytesBridge.leBytesOfNat_length]

private theorem memSizeAlloc_bytes_len (n : BitVec 64) :
    (Spec.memSizeAlloc n).bytes.length = 8 :=
  u64LeBytes_len n.toNat

private theorem memSizeRefQuery_validCaller (n : BitVec 64) :
    validCallerMemory (Spec.memSizeRefQuery n).callerMem = true := by
  unfold validCallerMemory allocIdsValid
  dsimp only [Spec.memSizeRefQuery]
  rw [memSizeAlloc_bytes_len n]
  rfl

private theorem ui64_zero_toNat : (0 : UInt64).toNat = 0 := rfl

private theorem memSizeRefQuery_read_gen (a : Allocation)
    (hId : a.allocId = 1) (hAl : a.alignLog2 = 3) (hLive : a.live = true)
    (hLen : a.bytes.length = 8) (n : Nat)
    (hDec : decodeValV2 profileV2TargetEndian (.int .i64 false) a.bytes =
      .ok (some (.scalar ⟨.i64, false, BitVec.ofNat 128 n⟩))) :
    ReadField0Ok (entryMemoryWithCaller ⟨[a]⟩)
      { allocId := some 1, offsetBytes := 0, width := .isize } n := by
  have hInb : isInBounds a 0 8 = true := by
    unfold isInBounds; rw [hLen]; rfl
  have hAli : isAligned a 0 3 = true := by
    unfold isAligned; rw [hAl]; rfl
  have hBeq1 : Nat.beq 1 1 = true := rfl
  intro locals
  unfold readDerefProjectedV2
  rw [isUnsizedTy_ty0, ite_false_eq_true, ty0_layout]
  dsimp only [Captured.ty_0, projectMemoryLayoutV2, Trusted.MirSemantics.getElem?, Nat.add_zero]
  rw [i64_beq_self, ite_not_true_eq_true]
  dsimp only
  rw [i64_layout]
  dsimp only [entryMemoryWithCaller, findAllocation]
  rw [hId, hBeq1, ite_true_eq_true]
  dsimp only
  rw [ui64_zero_toNat, hAli, hLive, hInb, Nat.add_zero]
  have h0Lt : Nat.blt 0 (Nat.pow 2 64) = true := by rw [pow2_64]; rfl
  rw [h0Lt, ite_deref_guard_false]
  dsimp only [loadPlaceLeafAtV2]
  rw [underAligned_ty0]
  dsimp only [loadIndirectV2]
  rw [i64_layout]
  dsimp only [readBytes, findAllocation]
  rw [hId, hBeq1, ite_true_eq_true]
  dsimp only
  rw [beq_8_0_false, ite_false_eq_true, hLive, hInb, hAli, ite_readBytes_guard_false]
  dsimp only [List.drop]
  have hTake : a.bytes.take 8 = a.bytes := by rw [← hLen, list_take_self]
  rw [hTake, hDec]

private theorem memSizeRefQuery_read (n : BitVec 64) :
    ReadField0Ok (entryMemoryWithCaller (Spec.memSizeRefQuery n).callerMem)
      { allocId := some 1, offsetBytes := 0, width := .isize } n.toNat := by
  have hInit : initBytes? (Spec.u64LeBytes n.toNat) = some (leBytesOfNat 8 n.toNat) := by
    dsimp only [Spec.u64LeBytes]; exact initBytes?_map_init _
  have hDec := (decodeVal_int_of_initBytes? profileV2TargetEndian .i64 false
    (u64LeBytes_len n.toNat) hInit).1
  have hDecodeUInt : decodeUInt profileV2TargetEndian (leBytesOfNat 8 n.toNat) = n.toNat := by
    dsimp only [profileV2TargetEndian, decodeUInt]
    rw [natOfLeBytes_leBytesOfNat 8 n.toNat]
    exact Nat.mod_eq_of_lt n.isLt
  rw [hDecodeUInt] at hDec
  exact memSizeRefQuery_read_gen (Spec.memSizeAlloc n) rfl rfl rfl (u64LeBytes_len n.toNat) n.toNat hDec

private theorem memSizeRefQuery_refValid_gen (a : Allocation)
    (hId : a.allocId = 1) (hAl : a.alignLog2 = 3) (hLive : a.live = true)
    (hLen : a.bytes.length = 8) (n : Nat)
    (hDec : decodeValV2 profileV2TargetEndian (.int .i64 false) a.bytes =
      .ok (some (.scalar ⟨.i64, false, BitVec.ofNat 128 n⟩))) :
    refValidInMem (entryMemoryWithCaller ⟨[a]⟩)
      .shared Captured.ty_0 Spec.memSizeRefVal = .ok () := by
  have hInb : isInBounds a 0 8 = true := by
    unfold isInBounds; rw [hLen]; rfl
  have hAli : isAligned a 0 3 = true := by
    unfold isAligned; rw [hAl]; rfl
  have hBeq1 : Nat.beq 1 1 = true := rfl
  unfold refValidInMem
  dsimp only [Spec.memSizeRefVal]
  rw [ty0_pointee_ok, ite_false_eq_true, ty0_layout]
  dsimp only [entryMemoryWithCaller, findAllocation]
  rw [hId, hBeq1, ite_true_eq_true]
  dsimp only
  rw [ui64_zero_toNat, hLive, hInb, hAli]
  dsimp only [List.drop]
  have hTake : a.bytes.take 8 = a.bytes := by rw [← hLen, list_take_self]
  rw [hTake]
  unfold decodeValV2
  rw [ty0_layout]
  dsimp only
  rw [hLen]
  dsimp only [Captured.ty_0, decodeStructFieldsV2]
  rw [i64_layout]
  dsimp only [List.drop]
  rw [hTake, hDec]
  rfl

private theorem memSizeRefQuery_refValid (n : BitVec 64) :
    refValidInMem (entryMemoryWithCaller (Spec.memSizeRefQuery n).callerMem)
      .shared Captured.ty_0 Spec.memSizeRefVal = .ok () := by
  have hInit : initBytes? (Spec.u64LeBytes n.toNat) = some (leBytesOfNat 8 n.toNat) := by
    dsimp only [Spec.u64LeBytes]; exact initBytes?_map_init _
  have hDec := (decodeVal_int_of_initBytes? profileV2TargetEndian .i64 false
    (u64LeBytes_len n.toNat) hInit).1
  have hDecodeUInt : decodeUInt profileV2TargetEndian (leBytesOfNat 8 n.toNat) = n.toNat := by
    dsimp only [profileV2TargetEndian, decodeUInt]
    rw [natOfLeBytes_leBytesOfNat 8 n.toNat]
    exact Nat.mod_eq_of_lt n.isLt
  rw [hDecodeUInt] at hDec
  exact memSizeRefQuery_refValid_gen (Spec.memSizeAlloc n) rfl rfl rfl (u64LeBytes_len n.toNat) n.toNat hDec

private theorem checkArgs_ref_ty0 :
    checkArgsMatchV2 [Spec.memSizeRefVal] [.ref .shared Captured.ty_0] = true := rfl

private theorem ownedTree_ref_ty0 (m : MemoryState) :
    ownedTreeOkV2 m [.ref .shared Captured.ty_0] [Spec.memSizeRefVal] = true := rfl

private theorem noNestedHeap_ref_ty0 :
    tyListHasNestedHeapHandleV2 [.ref .shared Captured.ty_0] = false := rfl

private theorem noDyn_ref_ty0 :
    tyListHasDynV2 [.ref .shared Captured.ty_0] = false := rfl

private theorem spans_ref_ty0 (m : MemoryState) :
    spansPairwiseDisjoint (valueAccessSpansList m [.ref .shared Captured.ty_0] [Spec.memSizeRefVal]) = true := by
  dsimp only [valueAccessSpansList]
  rw [noNestedHeap_ref_ty0, ite_not_false_eq_true]
  rfl

private theorem memSizeRefQuery_valid (body : Body)
    (hParams : (body.locals.drop 1).take body.argumentCount = [.ref .shared Captured.ty_0])
    (n : BitVec 64) :
    ValidEntryArgsV2 body (Spec.memSizeRefQuery n) := by
  unfold ValidEntryArgsV2
  rw [hParams]
  have hArgs : (Spec.memSizeRefQuery n).args = [Spec.memSizeRefVal] := rfl
  rw [hArgs]
  refine ⟨memSizeRefQuery_validCaller n, checkArgs_ref_ty0, ?_, spans_ref_ty0 _, ?_⟩
  · unfold refsValidInMemList
    unfold refsValidInMem
    rw [memSizeRefQuery_refValid n]
    rfl
  · rw [noDyn_ref_ty0, ite_not_false_eq_true]
    exact ownedTree_ref_ty0 _

private theorem newQuery_valid (n : BitVec 64) :
    ValidEntryArgsV2 Captured.body_0 (Spec.newQuery n) := by
  unfold ValidEntryArgsV2
  dsimp only [Captured.body_0, List.drop, List.take]
  refine ⟨rfl, ?_, rfl, rfl, rfl⟩
  dsimp only [Spec.newQuery, checkArgsMatchV2]
  rw [checkValV2_usize n.isLt]
  rfl

/-! ## Stepwise Execution Theorems for `body_0`, `body_1`, `body_2` -/

private theorem execStateV2_step {p : Program} {fuel : Nat} {s s' : State} {post : TerminalOut → Prop}
    (hStep : evalStepV2 p s = .step s')
    (hRest : execStateV2 p fuel s' post) :
    execStateV2 p (fuel + 1) s post := by
  change (match evalStepV2 p s with
    | .step st' => execStateV2 p fuel st' post
    | .done out => post out
    | .fault _ => False)
  rw [hStep]
  exact hRest

private theorem execStateV2_done {p : Program} {fuel : Nat} {s : State} {out : TerminalOut}
    {post : TerminalOut → Prop}
    (hDone : evalStepV2 p s = .done out) (hPost : post out) :
    execStateV2 p (fuel + 1) s post := by
  change (match evalStepV2 p s with
    | .step st' => execStateV2 p fuel st' post
    | .done out => post out
    | .fault _ => False)
  rw [hDone]
  exact hPost

private theorem extractReturnMem_singleton_gen (a : Allocation) (hId : a.allocId = 1)
    (locals : List LocalSlot) :
    extractReturnMemoryV2 ⟨[a]⟩ (entryMemoryWithCaller ⟨[a]⟩) locals = ⟨[a]⟩ := by
  unfold extractReturnMemoryV2 extractCallerMemory entryMemoryWithCaller
    extractCallerAllocations calleeLiveAllocations allocIdsOf
  dsimp only [findAllocation, List.map, List.filter]
  rw [hId]
  have hElem : natNotElem 1 (1 :: allocIdsOf []) = false := rfl
  have hCond : (a.live && a.mutability.beq .mut && natNotElem 1 (1 :: allocIdsOf []) &&
      natNotElem 1 (frameLocalAllocIds locals)) = false := by
    rw [hElem, Bool.and_false, Bool.false_and]
  rw [hCond]
  rfl

private theorem extractReturnMem_empty_gen (locals : List LocalSlot) :
    extractReturnMemoryV2 ⟨[]⟩ (entryMemoryWithCaller ⟨[]⟩) locals = ⟨[]⟩ := rfl

/-! ### `body_0`: `MemorySize::new` -/

private theorem exec_body0_state (mem : MemoryState) (cm : CallerMemory)
    (n : Nat) (hn : n < Nat.pow 2 64) (post : TerminalOut → Prop)
    (hPost : post (.returned ⟨.tuple [.scalar ⟨.i64, false, BitVec.ofNat 128 n⟩],
      extractReturnMemoryV2 cm mem
        [.immediate (some (.tuple [.scalar ⟨.i64, false, BitVec.ofNat 128 n⟩])),
         .immediate (some (.scalar ⟨.isize, false, BitVec.ofNat 128 n⟩)),
         .dead, .dead]⟩)) :
    execStateV2 (entryProgForBody Captured.program 0) 10
      (stateV2 (frameV2 0 0 0
        [.immediate none,
         .immediate (some (.scalar ⟨.isize, false, BitVec.ofNat 128 n⟩)),
         .dead, .dead]) cm mem) post := by
  dsimp only [stateV2, frameV2]
  apply execStateV2_step rfl -- 0: storageLive 2
  apply execStateV2_step rfl -- 1: storageLive 3
  apply execStateV2_step (by -- 2: _3 := copy _1
    dsimp only [evalStepV2, activeFrameBody, entryProgForBody, Captured.program,
      Captured.body_0, Trusted.MirSemantics.getElem?, attachCallers, evalStatementV2,
      placeStaticTyV2, resolvePlaceDestV2, writePlaceDestV2, evalRvalueV2,
      evalOperandToSlotV2, readPlaceV2, liveUninitSlot, setElem?]
    rw [isSupported_usize, ite_not_true_eq_true, ite_false_eq_true]
    dsimp only
    rw [usize_beq_self, ite_not_true_eq_true]
    dsimp only
    rw [checkValV2_usize hn]; rfl)
  apply execStateV2_step (by -- 3: _2 := move _3 as u64
    dsimp only [evalStepV2, activeFrameBody, entryProgForBody, Captured.program,
      Captured.body_0, Trusted.MirSemantics.getElem?, attachCallers, evalStatementV2,
      placeStaticTyV2, resolvePlaceDestV2, writePlaceDestV2, evalRvalueV2,
      evalOperandToSlotV2, readPlaceV2, liveUninitSlot, setElem?]
    rw [isSupported_usize, ite_not_true_eq_true, ite_true_eq_true]
    dsimp only
    rw [isIntLike_usize, i64_beq_self, ite_or_not_true]
    rw [evalCast_usize_to_u64 hn]
    dsimp only
    rw [checkValV2_u64 hn]; rfl)
  apply execStateV2_step rfl -- 4: storageDead 3
  apply execStateV2_step (by -- 5: _0 := MemorySize(move _2)
    have hM : typedArgsMatchV2
        [(.int .i64 false, .scalar ⟨.i64, false, BitVec.ofNat 128 n⟩)]
        [.int .i64 false] = true := rfl
    have hC : checkValV2List
        (argValues [(.int .i64 false, .scalar ⟨.i64, false, BitVec.ofNat 128 n⟩)])
        [.int .i64 false] = true := by
      dsimp only [argValues, checkValV2List]; rw [checkValV2_u64 hn]; rfl
    dsimp only [evalStepV2, activeFrameBody, entryProgForBody, Captured.program,
      Captured.body_0, Trusted.MirSemantics.getElem?, attachCallers, evalStatementV2,
      placeStaticTyV2, resolvePlaceDestV2, writePlaceDestV2, evalRvalueV2,
      evalArgOperandsV2, evalOperandToSlotV2, readPlaceV2, liveUninitSlot, setElem?]
    rw [ty0_beq_self, ite_not_true_eq_true]
    rw [isSupported_u64, ite_not_true_eq_true, ite_true_eq_true]
    dsimp only
    rw [hM, hC, ite_or_not_true]
    dsimp only [argValues]
    rw [checkValV2_ty0 hn]; rfl)
  apply execStateV2_step rfl -- 6: storageDead 2
  apply execStateV2_done (by -- return_
    dsimp only [evalStepV2, activeFrameBody, entryProgForBody, Captured.program,
      Captured.body_0, Trusted.MirSemantics.getElem?, evalTerminatorV2,
      hasEscapingRodataPtr, refsStayInCallerMem, refsValidInMem, refsValidInMemList,
      tyHasDynV2, valueAccessSpans, valueAccessSpansList, spansPairwiseDisjoint]
    rfl)
  exact hPost

/-! ### `body_1`: `MemorySize::as_bytes` -/

private theorem exec_body1_state (mem : MemoryState) (cm : CallerMemory)
    (pv : PtrVal) (n : Nat) (hn : n < Nat.pow 2 64)
    (hRead : ReadField0Ok mem pv n) (post : TerminalOut → Prop)
    (hPost : post (.returned ⟨.scalar ⟨.isize, false, BitVec.ofNat 128 n⟩,
      extractReturnMemoryV2 cm mem
        [.immediate (some (.scalar ⟨.isize, false, BitVec.ofNat 128 n⟩)),
         .immediate (some (.ptr pv)), .dead]⟩)) :
    execStateV2 (entryProgForBody Captured.program 1) 8
      (stateV2 (frameV2 1 0 0
        [.immediate none, .immediate (some (.ptr pv)), .dead]) cm mem) post := by
  dsimp only [stateV2, frameV2]
  apply execStateV2_step rfl
  apply execStateV2_step (by
    dsimp only [evalStepV2, activeFrameBody, entryProgForBody, Captured.program,
      Captured.body_1, Trusted.MirSemantics.getElem?, attachCallers, evalStatementV2,
      placeStaticTyV2, resolvePlaceDestV2, writePlaceDestV2, evalRvalueV2,
      evalOperandToSlotV2, readPlaceV2, resolveIndexProjsV2, consResolvedProjV2,
      isSupportedV2LocalTy, List.isEmpty, liveUninitSlot]
    rw [ite_false_eq_true, ite_not_false_eq_true, hRead]
    dsimp only
    rw [i64_beq_self, ite_not_true_eq_true]
    dsimp only
    rw [checkValV2_u64 hn]
    rfl)
  apply execStateV2_step (by
    dsimp only [evalStepV2, activeFrameBody, entryProgForBody, Captured.program,
      Captured.body_1, Trusted.MirSemantics.getElem?, attachCallers, evalStatementV2,
      placeStaticTyV2, resolvePlaceDestV2, writePlaceDestV2, evalRvalueV2,
      evalOperandToSlotV2, readPlaceV2, liveUninitSlot, setElem?]
    rw [isSupported_u64, ite_not_true_eq_true, ite_true_eq_true]
    dsimp only
    rw [isIntLike_u64, usize_beq_self, ite_or_not_true]
    rw [evalCast_u64_to_usize hn]
    dsimp only
    rw [checkValV2_usize hn]
    rfl)
  apply execStateV2_step rfl
  apply execStateV2_done (by
    dsimp only [evalStepV2, activeFrameBody, entryProgForBody, Captured.program,
      Captured.body_1, Trusted.MirSemantics.getElem?, evalTerminatorV2,
      hasEscapingRodataPtr, refsStayInCallerMem, refsValidInMem, tyHasDynV2,
      valueAccessSpans, spansPairwiseDisjoint]
    rfl)
  exact hPost

/-! ### `body_2`: `MemorySize::appropriate_unit` -/

private def modelUnit (n : Nat) : Nat :=
  if 1099511627776 ≤ n then 4
  else if 1073741824 ≤ n then 3
  else if 1048576 ≤ n then 2
  else if 1024 ≤ n then 1
  else 0

private theorem exec_body2_bb6 (mem : MemoryState) (cm : CallerMemory)
    (pv : PtrVal) (n : Nat) (hn : n < Nat.pow 2 64)
    (hNot4 : ¬ (1099511627776 ≤ n)) (hNot3 : ¬ (1073741824 ≤ n)) (hNot2 : ¬ (1048576 ≤ n))
    (hRead : ReadField0Ok mem pv n) (post : TerminalOut → Prop)
    (hPost : ∀ ls,
      post (.returned ⟨.enumVal Spec.memoryUnitEnumTy (modelUnit n),
        extractReturnMemoryV2 cm mem ls⟩)) :
    execStateV2 (entryProgForBody Captured.program 2) 25
      (stateV2 (frameV2 2 6 0
        [.immediate none, .immediate (some (.ptr pv)),
         .immediate none, .dead, .dead, .dead, .dead,
         .immediate none, .dead, .dead, .dead,
         .immediate none, .immediate none, .immediate none, .dead, .dead]) cm mem) post := by
  dsimp only [stateV2, frameV2]
  apply execStateV2_step rfl -- storageDead 13
  apply execStateV2_step rfl -- storageDead 12
  apply execStateV2_step rfl -- storageLive 14
  apply execStateV2_step rfl -- storageLive 15
  apply execStateV2_step (by  -- _15 := copy (*_1).0
    dsimp only [evalStepV2, activeFrameBody, entryProgForBody, Captured.program,
      Captured.body_2, Trusted.MirSemantics.getElem?, attachCallers, evalStatementV2,
      placeStaticTyV2, resolvePlaceDestV2, writePlaceDestV2, evalRvalueV2,
      evalOperandToSlotV2, readPlaceV2, resolveIndexProjsV2, consResolvedProjV2,
      isSupportedV2LocalTy, List.isEmpty, liveUninitSlot]
    rw [ite_false_eq_true, ite_not_false_eq_true, hRead]
    dsimp only; rw [i64_beq_self, ite_not_true_eq_true]; dsimp only
    rw [checkValV2_u64 hn]; rfl)
  apply execStateV2_step (by  -- _14 := move _15 >= 1024
    dsimp only [evalStepV2, activeFrameBody, entryProgForBody, Captured.program,
      Captured.body_2, Trusted.MirSemantics.getElem?, attachCallers, evalStatementV2,
      placeStaticTyV2, resolvePlaceDestV2, writePlaceDestV2, evalRvalueV2,
      evalPrimitiveOperandV2, evalOperandToSlotV2, readPlaceV2, setElem?, liveUninitSlot]
    rw [isSupported_u64, ite_not_true_eq_true, ite_true_eq_true]
    dsimp only
    rw [isPrim_u64, ite_not_true_eq_true]
    dsimp only
    rw [evalConstLit_u64_1024]
    dsimp only
    rw [isPrim_u64, ite_not_true_eq_true]
    dsimp only
    rw [evalBinOp_ge_u64 hn lt_pow64_1024]; rfl)
  cases h1 : decide (1024 ≤ n) with
  | true =>
      have hMod : modelUnit n = 1 := by
        unfold modelUnit
        rw [if_neg hNot4, if_neg hNot3, if_neg hNot2, if_pos (of_decide_eq_true h1)]
      apply execStateV2_step rfl -- switchInt -> bb7
      apply execStateV2_step rfl -- storageDead 15
      apply execStateV2_step rfl -- _0 := Kilobytes (1)
      apply execStateV2_step rfl -- goto 9
      apply execStateV2_step rfl -- storageDead 14
      apply execStateV2_step rfl -- goto 10
      apply execStateV2_step rfl -- storageDead 11
      apply execStateV2_step rfl -- goto 11
      apply execStateV2_step rfl -- storageDead 7
      apply execStateV2_step rfl -- goto 12
      apply execStateV2_step rfl -- storageDead 2
      apply execStateV2_done (by
        dsimp only [evalStepV2, activeFrameBody, entryProgForBody, Captured.program,
          Captured.body_2, Trusted.MirSemantics.getElem?, evalTerminatorV2,
          hasEscapingRodataPtr, refsStayInCallerMem, refsValidInMem, tyHasDynV2,
          valueAccessSpans, spansPairwiseDisjoint]
        rfl)
      rw [hMod] at hPost; exact hPost _
  | false =>
      have hNot1 : ¬ (1024 ≤ n) := of_decide_eq_false h1
      have hMod : modelUnit n = 0 := by
        unfold modelUnit
        rw [if_neg hNot4, if_neg hNot3, if_neg hNot2, if_neg hNot1]
      apply execStateV2_step rfl -- switchInt -> bb8
      apply execStateV2_step rfl -- storageDead 15
      apply execStateV2_step rfl -- _0 := Bytes (0)
      apply execStateV2_step rfl -- goto 9
      apply execStateV2_step rfl -- storageDead 14
      apply execStateV2_step rfl -- goto 10
      apply execStateV2_step rfl -- storageDead 11
      apply execStateV2_step rfl -- goto 11
      apply execStateV2_step rfl -- storageDead 7
      apply execStateV2_step rfl -- goto 12
      apply execStateV2_step rfl -- storageDead 2
      apply execStateV2_done (by
        dsimp only [evalStepV2, activeFrameBody, entryProgForBody, Captured.program,
          Captured.body_2, Trusted.MirSemantics.getElem?, evalTerminatorV2,
          hasEscapingRodataPtr, refsStayInCallerMem, refsValidInMem, tyHasDynV2,
          valueAccessSpans, spansPairwiseDisjoint]
        rfl)
      rw [hMod] at hPost; exact hPost _

private theorem exec_body2_bb4 (mem : MemoryState) (cm : CallerMemory)
    (pv : PtrVal) (n : Nat) (hn : n < Nat.pow 2 64)
    (hNot4 : ¬ (1099511627776 ≤ n)) (hNot3 : ¬ (1073741824 ≤ n))
    (hRead : ReadField0Ok mem pv n) (post : TerminalOut → Prop)
    (hPost : ∀ ls,
      post (.returned ⟨.enumVal Spec.memoryUnitEnumTy (modelUnit n),
        extractReturnMemoryV2 cm mem ls⟩)) :
    execStateV2 (entryProgForBody Captured.program 2) 34
      (stateV2 (frameV2 2 4 0
        [.immediate none, .immediate (some (.ptr pv)),
         .immediate none, .dead, .dead, .dead, .dead,
         .immediate none, .immediate none, .immediate none, .dead,
         .dead, .dead, .dead, .dead, .dead]) cm mem) post := by
  dsimp only [stateV2, frameV2]
  apply execStateV2_step rfl -- storageDead 9
  apply execStateV2_step rfl -- storageDead 8
  apply execStateV2_step rfl -- storageLive 11
  apply execStateV2_step rfl -- storageLive 12
  apply execStateV2_step (by  -- _12 := copy (*_1).0
    dsimp only [evalStepV2, activeFrameBody, entryProgForBody, Captured.program,
      Captured.body_2, Trusted.MirSemantics.getElem?, attachCallers, evalStatementV2,
      placeStaticTyV2, resolvePlaceDestV2, writePlaceDestV2, evalRvalueV2,
      evalOperandToSlotV2, readPlaceV2, resolveIndexProjsV2, consResolvedProjV2,
      isSupportedV2LocalTy, List.isEmpty, liveUninitSlot]
    rw [ite_false_eq_true, ite_not_false_eq_true, hRead]
    dsimp only; rw [i64_beq_self, ite_not_true_eq_true]; dsimp only
    rw [checkValV2_u64 hn]; rfl)
  apply execStateV2_step rfl -- storageLive 13
  apply execStateV2_step (by  -- _13 := 1024 * 1024
    dsimp only [evalStepV2, activeFrameBody, entryProgForBody, Captured.program,
      Captured.body_2, Trusted.MirSemantics.getElem?, attachCallers, evalStatementV2,
      placeStaticTyV2, resolvePlaceDestV2, writePlaceDestV2, evalRvalueV2,
      evalPrimitiveOperandV2, evalOperandToSlotV2, liveUninitSlot]
    rw [evalConstLit_u64_1024]
    dsimp only
    rw [isPrim_u64, ite_not_true_eq_true]
    dsimp only
    rw [ite_not_true_eq_true]
    dsimp only
    rw [evalMul_1024_1024]; rfl)
  apply execStateV2_step (by  -- _11 := move _12 >= move _13
    dsimp only [evalStepV2, activeFrameBody, entryProgForBody, Captured.program,
      Captured.body_2, Trusted.MirSemantics.getElem?, attachCallers, evalStatementV2,
      placeStaticTyV2, resolvePlaceDestV2, writePlaceDestV2, evalRvalueV2,
      evalPrimitiveOperandV2, evalOperandToSlotV2, readPlaceV2, setElem?, liveUninitSlot]
    rw [isSupported_u64, ite_not_true_eq_true, ite_true_eq_true]
    dsimp only [Trusted.MirSemantics.getElem?, setElem?]
    rw [isPrim_u64, ite_not_true_eq_true]
    dsimp only [Trusted.MirSemantics.getElem?, setElem?]
    rw [isSupported_u64, ite_not_true_eq_true, ite_true_eq_true]
    dsimp only [Trusted.MirSemantics.getElem?, setElem?]
    rw [isPrim_u64, ite_not_true_eq_true]
    dsimp only [Trusted.MirSemantics.getElem?, setElem?]
    rw [evalBinOp_ge_u64 hn lt_pow64_1048576]; rfl)
  cases h2 : decide (1048576 ≤ n) with
  | true =>
      have hMod : modelUnit n = 2 := by
        unfold modelUnit; rw [if_neg hNot4, if_neg hNot3, if_pos (of_decide_eq_true h2)]
      apply execStateV2_step rfl -- switchInt -> bb5
      apply execStateV2_step rfl -- storageDead 13
      apply execStateV2_step rfl -- storageDead 12
      apply execStateV2_step rfl -- _0 := Megabytes (2)
      apply execStateV2_step rfl -- goto 10
      apply execStateV2_step rfl -- storageDead 11
      apply execStateV2_step rfl -- goto 11
      apply execStateV2_step rfl -- storageDead 7
      apply execStateV2_step rfl -- goto 12
      apply execStateV2_step rfl -- storageDead 2
      apply execStateV2_done (by
        dsimp only [evalStepV2, activeFrameBody, entryProgForBody, Captured.program,
          Captured.body_2, Trusted.MirSemantics.getElem?, evalTerminatorV2,
          hasEscapingRodataPtr, refsStayInCallerMem, refsValidInMem, tyHasDynV2,
          valueAccessSpans, spansPairwiseDisjoint]
        rfl)
      rw [hMod] at hPost; exact hPost _
  | false =>
      have hNot2 : ¬ (1048576 ≤ n) := of_decide_eq_false h2
      apply execStateV2_step rfl -- switchInt -> bb6
      exact exec_body2_bb6 mem cm pv n hn hNot4 hNot3 hNot2 hRead post hPost

private theorem exec_body2_bb2 (mem : MemoryState) (cm : CallerMemory)
    (pv : PtrVal) (n : Nat) (hn : n < Nat.pow 2 64)
    (hNot4 : ¬ (1099511627776 ≤ n))
    (hRead : ReadField0Ok mem pv n) (post : TerminalOut → Prop)
    (hPost : ∀ ls,
      post (.returned ⟨.enumVal Spec.memoryUnitEnumTy (modelUnit n),
        extractReturnMemoryV2 cm mem ls⟩)) :
    execStateV2 (entryProgForBody Captured.program 2) 46
      (stateV2 (frameV2 2 2 0
        [.immediate none, .immediate (some (.ptr pv)),
         .immediate none, .immediate none, .immediate none,
         .dead, .dead, .dead, .dead, .dead, .dead,
         .dead, .dead, .dead, .dead, .dead]) cm mem) post := by
  dsimp only [stateV2, frameV2]
  apply execStateV2_step rfl -- storageDead 4
  apply execStateV2_step rfl -- storageDead 3
  apply execStateV2_step rfl -- storageLive 7
  apply execStateV2_step rfl -- storageLive 8
  apply execStateV2_step (by  -- _8 := copy (*_1).0
    dsimp only [evalStepV2, activeFrameBody, entryProgForBody, Captured.program,
      Captured.body_2, Trusted.MirSemantics.getElem?, attachCallers, evalStatementV2,
      placeStaticTyV2, resolvePlaceDestV2, writePlaceDestV2, evalRvalueV2,
      evalOperandToSlotV2, readPlaceV2, resolveIndexProjsV2, consResolvedProjV2,
      isSupportedV2LocalTy, List.isEmpty, liveUninitSlot]
    rw [ite_false_eq_true, ite_not_false_eq_true, hRead]
    dsimp only; rw [i64_beq_self, ite_not_true_eq_true]; dsimp only
    rw [checkValV2_u64 hn]; rfl)
  apply execStateV2_step rfl -- storageLive 9
  apply execStateV2_step rfl -- storageLive 10
  apply execStateV2_step (by  -- _10 := 1024 * 1024
    dsimp only [evalStepV2, activeFrameBody, entryProgForBody, Captured.program,
      Captured.body_2, Trusted.MirSemantics.getElem?, attachCallers, evalStatementV2,
      placeStaticTyV2, resolvePlaceDestV2, writePlaceDestV2, evalRvalueV2,
      evalPrimitiveOperandV2, evalOperandToSlotV2, liveUninitSlot]
    rw [evalConstLit_u64_1024]
    dsimp only
    rw [isPrim_u64, ite_not_true_eq_true]
    dsimp only
    rw [ite_not_true_eq_true]
    dsimp only
    rw [evalMul_1024_1024]; rfl)
  apply execStateV2_step (by  -- _9 := move _10 * 1024
    dsimp only [evalStepV2, activeFrameBody, entryProgForBody, Captured.program,
      Captured.body_2, Trusted.MirSemantics.getElem?, attachCallers, evalStatementV2,
      placeStaticTyV2, resolvePlaceDestV2, writePlaceDestV2, evalRvalueV2,
      evalPrimitiveOperandV2, evalOperandToSlotV2, readPlaceV2, setElem?, liveUninitSlot]
    rw [isSupported_u64, ite_not_true_eq_true, ite_true_eq_true]
    dsimp only
    rw [isPrim_u64, ite_not_true_eq_true]
    dsimp only
    rw [evalConstLit_u64_1024]
    dsimp only
    rw [isPrim_u64, ite_not_true_eq_true]
    dsimp only
    rw [evalMul_1048576_1024]; rfl)
  apply execStateV2_step rfl -- storageDead 10
  apply execStateV2_step (by  -- _7 := move _8 >= move _9
    dsimp only [evalStepV2, activeFrameBody, entryProgForBody, Captured.program,
      Captured.body_2, Trusted.MirSemantics.getElem?, attachCallers, evalStatementV2,
      placeStaticTyV2, resolvePlaceDestV2, writePlaceDestV2, evalRvalueV2,
      evalPrimitiveOperandV2, evalOperandToSlotV2, readPlaceV2, setElem?, liveUninitSlot]
    rw [isSupported_u64, ite_not_true_eq_true, ite_true_eq_true]
    dsimp only [Trusted.MirSemantics.getElem?, setElem?]
    rw [isPrim_u64, ite_not_true_eq_true]
    dsimp only [Trusted.MirSemantics.getElem?, setElem?]
    rw [isSupported_u64, ite_not_true_eq_true, ite_true_eq_true]
    dsimp only [Trusted.MirSemantics.getElem?, setElem?]
    rw [isPrim_u64, ite_not_true_eq_true]
    dsimp only [Trusted.MirSemantics.getElem?, setElem?]
    rw [evalBinOp_ge_u64 hn lt_pow64_1073741824]; rfl)
  cases h3 : decide (1073741824 ≤ n) with
  | true =>
      have hMod : modelUnit n = 3 := by
        unfold modelUnit; rw [if_neg hNot4, if_pos (of_decide_eq_true h3)]
      apply execStateV2_step rfl -- switchInt -> bb3
      apply execStateV2_step rfl -- storageDead 9
      apply execStateV2_step rfl -- storageDead 8
      apply execStateV2_step rfl -- _0 := Gigabytes (3)
      apply execStateV2_step rfl -- goto 11
      apply execStateV2_step rfl -- storageDead 7
      apply execStateV2_step rfl -- goto 12
      apply execStateV2_step rfl -- storageDead 2
      apply execStateV2_done (by
        dsimp only [evalStepV2, activeFrameBody, entryProgForBody, Captured.program,
          Captured.body_2, Trusted.MirSemantics.getElem?, evalTerminatorV2,
          hasEscapingRodataPtr, refsStayInCallerMem, refsValidInMem, tyHasDynV2,
          valueAccessSpans, spansPairwiseDisjoint]
        rfl)
      rw [hMod] at hPost; exact hPost _
  | false =>
      have hNot3 : ¬ (1073741824 ≤ n) := of_decide_eq_false h3
      apply execStateV2_step rfl -- switchInt -> bb4
      exact exec_body2_bb4 mem cm pv n hn hNot4 hNot3 hRead post hPost

private theorem exec_body2_state (mem : MemoryState) (cm : CallerMemory)
    (pv : PtrVal) (n : Nat) (hn : n < Nat.pow 2 64)
    (hRead : ReadField0Ok mem pv n) (post : TerminalOut → Prop)
    (hPost : ∀ ls,
      post (.returned ⟨.enumVal Spec.memoryUnitEnumTy (modelUnit n),
        extractReturnMemoryV2 cm mem ls⟩)) :
    execStateV2 (entryProgForBody Captured.program 2) 59
      (stateV2 (frameV2 2 0 0
        [.immediate none, .immediate (some (.ptr pv)),
         .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead,
         .dead, .dead, .dead, .dead, .dead, .dead]) cm mem) post := by
  dsimp only [stateV2, frameV2]
  -- Block 0: 12 statements + switchInt on `n ≥ 1024^4`
  apply execStateV2_step rfl -- 0: storageLive 2
  apply execStateV2_step rfl -- 1: storageLive 3
  apply execStateV2_step (by  -- 2: _3 := copy (*_1).0
    dsimp only [evalStepV2, activeFrameBody, entryProgForBody, Captured.program,
      Captured.body_2, Trusted.MirSemantics.getElem?, attachCallers, evalStatementV2,
      placeStaticTyV2, resolvePlaceDestV2, writePlaceDestV2, evalRvalueV2,
      evalOperandToSlotV2, readPlaceV2, resolveIndexProjsV2, consResolvedProjV2,
      isSupportedV2LocalTy, List.isEmpty, liveUninitSlot]
    rw [ite_false_eq_true, ite_not_false_eq_true, hRead]
    dsimp only; rw [i64_beq_self, ite_not_true_eq_true]; dsimp only
    rw [checkValV2_u64 hn]; rfl)
  apply execStateV2_step rfl -- 3: storageLive 4
  apply execStateV2_step rfl -- 4: storageLive 5
  apply execStateV2_step rfl -- 5: storageLive 6
  apply execStateV2_step (by  -- 6: _6 := 1024 * 1024
    dsimp only [evalStepV2, activeFrameBody, entryProgForBody, Captured.program,
      Captured.body_2, Trusted.MirSemantics.getElem?, attachCallers, evalStatementV2,
      placeStaticTyV2, resolvePlaceDestV2, writePlaceDestV2, evalRvalueV2,
      evalPrimitiveOperandV2, evalOperandToSlotV2, liveUninitSlot]
    rw [evalConstLit_u64_1024]
    dsimp only
    rw [isPrim_u64, ite_not_true_eq_true]
    dsimp only
    rw [ite_not_true_eq_true]
    dsimp only
    rw [evalMul_1024_1024]; rfl)
  apply execStateV2_step (by  -- 7: _5 := move _6 * 1024
    dsimp only [evalStepV2, activeFrameBody, entryProgForBody, Captured.program,
      Captured.body_2, Trusted.MirSemantics.getElem?, attachCallers, evalStatementV2,
      placeStaticTyV2, resolvePlaceDestV2, writePlaceDestV2, evalRvalueV2,
      evalPrimitiveOperandV2, evalOperandToSlotV2, readPlaceV2, setElem?, liveUninitSlot]
    rw [isSupported_u64, ite_not_true_eq_true, ite_true_eq_true]
    dsimp only
    rw [isPrim_u64, ite_not_true_eq_true]
    dsimp only
    rw [evalConstLit_u64_1024]
    dsimp only
    rw [isPrim_u64, ite_not_true_eq_true]
    dsimp only
    rw [evalMul_1048576_1024]; rfl)
  apply execStateV2_step rfl -- 8: storageDead 6
  apply execStateV2_step (by  -- 9: _4 := move _5 * 1024
    dsimp only [evalStepV2, activeFrameBody, entryProgForBody, Captured.program,
      Captured.body_2, Trusted.MirSemantics.getElem?, attachCallers, evalStatementV2,
      placeStaticTyV2, resolvePlaceDestV2, writePlaceDestV2, evalRvalueV2,
      evalPrimitiveOperandV2, evalOperandToSlotV2, readPlaceV2, setElem?, liveUninitSlot]
    rw [isSupported_u64, ite_not_true_eq_true, ite_true_eq_true]
    dsimp only
    rw [isPrim_u64, ite_not_true_eq_true]
    dsimp only
    rw [evalConstLit_u64_1024]
    dsimp only
    rw [isPrim_u64, ite_not_true_eq_true]
    dsimp only
    rw [evalMul_1073741824_1024]; rfl)
  apply execStateV2_step rfl -- 10: storageDead 5
  apply execStateV2_step (by  -- 11: _2 := move _3 >= move _4
    dsimp only [evalStepV2, activeFrameBody, entryProgForBody, Captured.program,
      Captured.body_2, Trusted.MirSemantics.getElem?, attachCallers, evalStatementV2,
      placeStaticTyV2, resolvePlaceDestV2, writePlaceDestV2, evalRvalueV2,
      evalPrimitiveOperandV2, evalOperandToSlotV2, readPlaceV2, setElem?, liveUninitSlot]
    rw [isSupported_u64, ite_not_true_eq_true, ite_true_eq_true]
    dsimp only [Trusted.MirSemantics.getElem?, setElem?]
    rw [isPrim_u64, ite_not_true_eq_true]
    dsimp only [Trusted.MirSemantics.getElem?, setElem?]
    rw [isSupported_u64, ite_not_true_eq_true, ite_true_eq_true]
    dsimp only [Trusted.MirSemantics.getElem?, setElem?]
    rw [isPrim_u64, ite_not_true_eq_true]
    dsimp only [Trusted.MirSemantics.getElem?, setElem?]
    rw [evalBinOp_ge_u64 hn lt_pow64_1099511627776]; rfl)
  cases h4 : decide (1099511627776 ≤ n) with
  | true =>
      have hMod : modelUnit n = 4 := by
        unfold modelUnit; rw [if_pos (of_decide_eq_true h4)]
      apply execStateV2_step rfl -- switchInt -> bb1
      apply execStateV2_step rfl -- storageDead 4
      apply execStateV2_step rfl -- storageDead 3
      apply execStateV2_step rfl -- _0 := Terabytes (4)
      apply execStateV2_step rfl -- goto 12
      apply execStateV2_step rfl -- storageDead 2
      apply execStateV2_done (by
        dsimp only [evalStepV2, activeFrameBody, entryProgForBody, Captured.program,
          Captured.body_2, Trusted.MirSemantics.getElem?, evalTerminatorV2,
          hasEscapingRodataPtr, refsStayInCallerMem, refsValidInMem, tyHasDynV2,
          valueAccessSpans, spansPairwiseDisjoint]
        rfl)
      rw [hMod] at hPost; exact hPost _
  | false =>
      have hNot4 : ¬ (1099511627776 ≤ n) := of_decide_eq_false h4
      apply execStateV2_step rfl -- switchInt -> bb2
      exact exec_body2_bb2 mem cm pv n hn hNot4 hRead post hPost

/-! ## Entry-Argument Inversion & Universal Well-Formedness -/

private theorem invert_arg_usize {args : List Val}
    (h : checkArgsMatchV2 args [.int .isize false] = true) :
    ∃ n : Nat, n < Nat.pow 2 64 ∧ args = [.scalar ⟨.isize, false, BitVec.ofNat 128 n⟩] := by
  cases args with
  | nil => cases h
  | cons v rest =>
      cases rest with
      | cons _ _ =>
          dsimp only [checkArgsMatchV2] at h
          cases h1 : checkValV2 v (.int .isize false) <;> (rw [h1] at h; cases h)
      | nil =>
          dsimp only [checkArgsMatchV2] at h
          have hv : checkValV2 v (.int .isize false) = true := by
            cases h1 : checkValV2 v (.int .isize false)
            · rw [h1] at h; cases h
            · rfl
          let ⟨bits, hEq, hTrunc⟩ := checkValV2_int_iff.mp hv
          have hLt : bits.toNat < Nat.pow 2 64 := by
            have := truncateBits_usize_lt bits
            rw [hTrunc] at this
            exact this
          have hBits : bits = BitVec.ofNat 128 bits.toNat := by
            apply Anneal.BitVec.eq_of_toNat_eq
            rw [u64Lit_toNat hLt]
          exact ⟨bits.toNat, hLt, by rw [hEq, ← hBits]⟩

private theorem invert_arg_ref_ty0 {args : List Val}
    (h : checkArgsMatchV2 args [.ref .shared Captured.ty_0] = true) :
    ∃ pv : PtrVal, args = [.ptr pv] := by
  cases args with
  | nil => cases h
  | cons v rest =>
      cases rest with
      | cons _ _ =>
          dsimp only [checkArgsMatchV2] at h
          cases h1 : checkValV2 v (.ref .shared Captured.ty_0) <;> (rw [h1] at h; cases h)
      | nil =>
          dsimp only [checkArgsMatchV2] at h
          have hv : checkValV2 v (.ref .shared Captured.ty_0) = true := by
            cases h1 : checkValV2 v (.ref .shared Captured.ty_0)
            · rw [h1] at h; cases h
            · rfl
          let ⟨pv, hEq, _⟩ := (checkValV2_ref_sized_iff rfl rfl).mp hv
          exact ⟨pv, by rw [hEq]⟩

private theorem body0_wf (q : Query) (hValid : ValidEntryArgsV2 Captured.body_0 q) :
    WellFormedV2 (entryProgForBody Captured.program 0) q := by
  let ⟨n, hn, hArgs⟩ := invert_arg_usize hValid.2.1
  let ctx : BodyCtx := ⟨Captured.program, 0, Captured.body_0⟩
  have hInit : initStateV2 (entryProgForBody Captured.program 0) q =
      .ok (stateV2 (frameV2 0 0 0 (initLocalsLoop Captured.body_0 q.args 0 Captured.body_0.locals))
        q.callerMem (entryMemoryWithCaller q.callerMem)) :=
    ctx.initStateV2_ok_frameV2 rfl rfl hValid rfl
  have hExec : execProgV2 (entryProgForBody Captured.program 0) 10 q (fun _ => True) := by
    unfold execProgV2
    rw [hInit, hArgs]
    exact exec_body0_state (entryMemoryWithCaller q.callerMem) q.callerMem n hn (fun _ => True) trivial
  exact (wellFormed_and_spec_of_execV2_base (entryProgForBody Captured.program 0) q 10
    (fun _ => True) hExec).1.1

private theorem body1_wf (q : Query) (hValid : ValidEntryArgsV2 Captured.body_1 q) :
    WellFormedV2 (entryProgForBody Captured.program 1) q := by
  let ⟨pv, hArgs⟩ := invert_arg_ref_ty0 hValid.2.1
  have hRefBool : refsValidInMem (entryMemoryWithCaller q.callerMem)
      (.ref .shared Captured.ty_0) (.ptr pv) = true := by
    have hr := hValid.2.2.1
    rw [hArgs] at hr
    dsimp only [Captured.body_1, List.drop, List.take, refsValidInMemList] at hr
    cases h1 : refsValidInMem (entryMemoryWithCaller q.callerMem) (.ref .shared Captured.ty_0) (.ptr pv)
    · rw [h1] at hr; cases hr
    · rfl
  have hRefOk : refValidInMem (entryMemoryWithCaller q.callerMem) .shared Captured.ty_0 (.ptr pv) = .ok () := by
    dsimp only [refsValidInMem] at hRefBool
    cases hR : refValidInMem (entryMemoryWithCaller q.callerMem) .shared Captured.ty_0 (.ptr pv) with
    | error _ => rw [hR] at hRefBool; cases hRefBool
    | ok u => cases u; rfl
  let ⟨n, hn, hRead⟩ := read_memorySize_of_refValid (entryMemoryWithCaller q.callerMem) pv hRefOk
  let ctx : BodyCtx := ⟨Captured.program, 1, Captured.body_1⟩
  have hInit : initStateV2 (entryProgForBody Captured.program 1) q =
      .ok (stateV2 (frameV2 1 0 0 (initLocalsLoop Captured.body_1 q.args 0 Captured.body_1.locals))
        q.callerMem (entryMemoryWithCaller q.callerMem)) :=
    ctx.initStateV2_ok_frameV2 rfl rfl hValid rfl
  have hExec : execProgV2 (entryProgForBody Captured.program 1) 8 q (fun _ => True) := by
    unfold execProgV2
    rw [hInit, hArgs]
    exact exec_body1_state (entryMemoryWithCaller q.callerMem) q.callerMem pv n hn hRead (fun _ => True) trivial
  exact (wellFormed_and_spec_of_execV2_base (entryProgForBody Captured.program 1) q 8
    (fun _ => True) hExec).1.1

private theorem body2_wf (q : Query) (hValid : ValidEntryArgsV2 Captured.body_2 q) :
    WellFormedV2 (entryProgForBody Captured.program 2) q := by
  let ⟨pv, hArgs⟩ := invert_arg_ref_ty0 hValid.2.1
  have hRefBool : refsValidInMem (entryMemoryWithCaller q.callerMem)
      (.ref .shared Captured.ty_0) (.ptr pv) = true := by
    have hr := hValid.2.2.1
    rw [hArgs] at hr
    dsimp only [Captured.body_2, List.drop, List.take, refsValidInMemList] at hr
    cases h1 : refsValidInMem (entryMemoryWithCaller q.callerMem) (.ref .shared Captured.ty_0) (.ptr pv)
    · rw [h1] at hr; cases hr
    · rfl
  have hRefOk : refValidInMem (entryMemoryWithCaller q.callerMem) .shared Captured.ty_0 (.ptr pv) = .ok () := by
    dsimp only [refsValidInMem] at hRefBool
    cases hR : refValidInMem (entryMemoryWithCaller q.callerMem) .shared Captured.ty_0 (.ptr pv) with
    | error _ => rw [hR] at hRefBool; cases hRefBool
    | ok u => cases u; rfl
  let ⟨n, hn, hRead⟩ := read_memorySize_of_refValid (entryMemoryWithCaller q.callerMem) pv hRefOk
  let ctx : BodyCtx := ⟨Captured.program, 2, Captured.body_2⟩
  have hInit : initStateV2 (entryProgForBody Captured.program 2) q =
      .ok (stateV2 (frameV2 2 0 0 (initLocalsLoop Captured.body_2 q.args 0 Captured.body_2.locals))
        q.callerMem (entryMemoryWithCaller q.callerMem)) :=
    ctx.initStateV2_ok_frameV2 rfl rfl hValid rfl
  have hExec : execProgV2 (entryProgForBody Captured.program 2) 59 q (fun _ => True) := by
    unfold execProgV2
    rw [hInit, hArgs]
    exact exec_body2_state (entryMemoryWithCaller q.callerMem) q.callerMem pv n hn hRead
      (fun _ => True) (fun _ => trivial)
  exact (wellFormed_and_spec_of_execV2_base (entryProgForBody Captured.program 2) q 59
    (fun _ => True) hExec).1.1

/-! ## High-Level Behavioral Specification Proof (`Spec.memorySizeSpec`) -/

private theorem body0_behavior (n : BitVec 64) :
    BehaviorV2 (entryProgForBody Captured.program 0) (Spec.newQuery n) (Spec.newOut n) ∧
    ¬ DivergesV2 (entryProgForBody Captured.program 0) (Spec.newQuery n) := by
  let ctx : BodyCtx := ⟨Captured.program, 0, Captured.body_0⟩
  have hInit : initStateV2 (entryProgForBody Captured.program 0) (Spec.newQuery n) =
      .ok (stateV2 (frameV2 0 0 0 (initLocalsLoop Captured.body_0 (Spec.newQuery n).args 0 Captured.body_0.locals))
        (Spec.newQuery n).callerMem (entryMemoryWithCaller (Spec.newQuery n).callerMem)) :=
    ctx.initStateV2_ok_frameV2 rfl rfl (newQuery_valid n) rfl
  have hExec : execProgV2 (entryProgForBody Captured.program 0) 10 (Spec.newQuery n)
      (fun o => o = Spec.newOut n) := by
    unfold execProgV2
    rw [hInit]
    exact exec_body0_state (entryMemoryWithCaller ⟨[]⟩) ⟨[]⟩ n.toNat n.isLt
      (fun o => o = Spec.newOut n)
      (by rw [extractReturnMem_empty_gen]; rfl)
  have ⟨_, hNdiv, _, hRet, hEq⟩ :=
    wellFormed_and_spec_of_execV2_base (entryProgForBody Captured.program 0)
      (Spec.newQuery n) 10 (fun o => o = Spec.newOut n) hExec
  exact ⟨hEq ▸ hRet, hNdiv⟩

private theorem initLocals_body1 (v : Val) :
    initLocalsLoop Captured.body_1 [v] 0 Captured.body_1.locals =
      [.immediate none, .immediate (some v), .dead] := rfl

private theorem initLocals_body2 (v : Val) :
    initLocalsLoop Captured.body_2 [v] 0 Captured.body_2.locals =
      [.immediate none, .immediate (some v),
       .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead,
       .dead, .dead, .dead, .dead, .dead, .dead] := rfl

private theorem body1_behavior_aux (q : Query) (a : Allocation) (n : Nat)
    (hn : n < Nat.pow 2 64) (hId : a.allocId = 1)
    (hArgs : q.args = [Spec.memSizeRefVal]) (hCm : q.callerMem = ⟨[a]⟩)
    (hValid : ValidEntryArgsV2 Captured.body_1 q)
    (hRead : ReadField0Ok (entryMemoryWithCaller q.callerMem)
      { allocId := some 1, offsetBytes := 0, width := .isize } n) :
    let out := TerminalOut.returned ⟨.scalar ⟨.isize, false, BitVec.ofNat 128 n⟩, ⟨[a]⟩⟩
    BehaviorV2 (entryProgForBody Captured.program 1) q out ∧
    ¬ DivergesV2 (entryProgForBody Captured.program 1) q := by
  let ctx : BodyCtx := ⟨Captured.program, 1, Captured.body_1⟩
  have hInit : initStateV2 (entryProgForBody Captured.program 1) q =
      .ok (stateV2 (frameV2 1 0 0 (initLocalsLoop Captured.body_1 q.args 0 Captured.body_1.locals))
        q.callerMem (entryMemoryWithCaller q.callerMem)) :=
    ctx.initStateV2_ok_frameV2 rfl rfl hValid rfl
  let out := TerminalOut.returned ⟨.scalar ⟨.isize, false, BitVec.ofNat 128 n⟩, ⟨[a]⟩⟩
  have hExec : execProgV2 (entryProgForBody Captured.program 1) 8 q (fun o => o = out) := by
    unfold execProgV2
    rw [hInit, hArgs, initLocals_body1]
    exact exec_body1_state (entryMemoryWithCaller q.callerMem) q.callerMem
      { allocId := some 1, offsetBytes := 0, width := .isize } n hn hRead (fun o => o = out)
      (by rw [hCm, extractReturnMem_singleton_gen a hId])
  have ⟨_, hNdiv, _, hRet, hEq⟩ :=
    wellFormed_and_spec_of_execV2_base (entryProgForBody Captured.program 1) q 8 (fun o => o = out) hExec
  rw [hEq] at hRet
  exact ⟨hRet, hNdiv⟩

private theorem body1_behavior (n : BitVec 64) :
    BehaviorV2 (entryProgForBody Captured.program 1) (Spec.memSizeRefQuery n) (Spec.asBytesOut n) ∧
    ¬ DivergesV2 (entryProgForBody Captured.program 1) (Spec.memSizeRefQuery n) :=
  body1_behavior_aux (Spec.memSizeRefQuery n) (Spec.memSizeAlloc n) n.toNat n.isLt rfl rfl rfl
    (memSizeRefQuery_valid Captured.body_1 rfl n) (memSizeRefQuery_read n)

private theorem body2_behavior_aux (q : Query) (a : Allocation) (n : Nat)
    (hn : n < Nat.pow 2 64) (hId : a.allocId = 1)
    (hArgs : q.args = [Spec.memSizeRefVal]) (hCm : q.callerMem = ⟨[a]⟩)
    (hValid : ValidEntryArgsV2 Captured.body_2 q)
    (hRead : ReadField0Ok (entryMemoryWithCaller q.callerMem)
      { allocId := some 1, offsetBytes := 0, width := .isize } n) :
    let out := TerminalOut.returned ⟨.enumVal Spec.memoryUnitEnumTy (modelUnit n), ⟨[a]⟩⟩
    BehaviorV2 (entryProgForBody Captured.program 2) q out ∧
    ¬ DivergesV2 (entryProgForBody Captured.program 2) q ∧
    (∀ o, BehaviorV2 (entryProgForBody Captured.program 2) q o → o = out) := by
  let ctx : BodyCtx := ⟨Captured.program, 2, Captured.body_2⟩
  have hInit : initStateV2 (entryProgForBody Captured.program 2) q =
      .ok (stateV2 (frameV2 2 0 0 (initLocalsLoop Captured.body_2 q.args 0 Captured.body_2.locals))
        q.callerMem (entryMemoryWithCaller q.callerMem)) :=
    ctx.initStateV2_ok_frameV2 rfl rfl hValid rfl
  let out := TerminalOut.returned ⟨.enumVal Spec.memoryUnitEnumTy (modelUnit n), ⟨[a]⟩⟩
  have hExec : execProgV2 (entryProgForBody Captured.program 2) 59 q (fun o => o = out) := by
    unfold execProgV2
    rw [hInit, hArgs, initLocals_body2]
    exact exec_body2_state (entryMemoryWithCaller q.callerMem) q.callerMem
      { allocId := some 1, offsetBytes := 0, width := .isize } n hn hRead (fun o => o = out)
      (fun _ => by rw [hCm, extractReturnMem_singleton_gen a hId])
  have ⟨⟨_, hAll⟩, hNdiv, _, hRet, hEq⟩ :=
    wellFormed_and_spec_of_execV2_base (entryProgForBody Captured.program 2) q 59 (fun o => o = out) hExec
  rw [hEq] at hRet
  exact ⟨hRet, hNdiv, hAll⟩

private theorem body2_behavior (n : BitVec 64) :
    BehaviorV2 (entryProgForBody Captured.program 2) (Spec.memSizeRefQuery n)
      (Spec.unitOut n (modelUnit n.toNat)) ∧
    ¬ DivergesV2 (entryProgForBody Captured.program 2) (Spec.memSizeRefQuery n) ∧
    (∀ out, BehaviorV2 (entryProgForBody Captured.program 2) (Spec.memSizeRefQuery n) out →
      out = Spec.unitOut n (modelUnit n.toNat)) :=
  body2_behavior_aux (Spec.memSizeRefQuery n) (Spec.memSizeAlloc n) n.toNat n.isLt rfl rfl rfl
    (memSizeRefQuery_valid Captured.body_2 rfl n) (memSizeRefQuery_read n)

private theorem unitOut_inj {n : BitVec 64} {u1 u2 : Nat}
    (h : Spec.unitOut n u1 = Spec.unitOut n u2) : u1 = u2 := by
  injection h with h1
  injection h1 with h2 _
  injection h2

private theorem modelUnit_spec (n : Nat) :
    modelUnit n ≤ 4 ∧
    (modelUnit n > 0 → Spec.unitThreshold (modelUnit n) ≤ n) ∧
    (modelUnit n < 4 → n < Spec.unitThreshold (modelUnit n + 1)) := by
  unfold modelUnit
  cases h4 : decide (1099511627776 ≤ n) with
  | true =>
      have hp := of_decide_eq_true h4
      rw [if_pos hp]; refine ⟨by omega, fun _ => hp, fun hlt => by omega⟩
  | false =>
      have hn4 := of_decide_eq_false h4
      rw [if_neg hn4]
      cases h3 : decide (1073741824 ≤ n) with
      | true =>
          have hp := of_decide_eq_true h3
          rw [if_pos hp]; refine ⟨by omega, fun _ => hp, fun _ => by change n < 1099511627776; omega⟩
      | false =>
          have hn3 := of_decide_eq_false h3
          rw [if_neg hn3]
          cases h2 : decide (1048576 ≤ n) with
          | true =>
              have hp := of_decide_eq_true h2
              rw [if_pos hp]; refine ⟨by omega, fun _ => hp, fun _ => by change n < 1073741824; omega⟩
          | false =>
              have hn2 := of_decide_eq_false h2
              rw [if_neg hn2]
              cases h1 : decide (1024 ≤ n) with
              | true =>
                  have hp := of_decide_eq_true h1
                  rw [if_pos hp]; refine ⟨by omega, fun _ => hp, fun _ => by change n < 1048576; omega⟩
              | false =>
                  have hn1 := of_decide_eq_false h1
                  rw [if_neg hn1]; refine ⟨by omega, fun hgt => by omega, fun _ => by change n < 1024; omega⟩

private theorem modelUnit_mono {a b : Nat} (h : a ≤ b) : modelUnit a ≤ modelUnit b := by
  unfold modelUnit
  cases ha4 : decide (1099511627776 ≤ a) with
  | true =>
      have ha := of_decide_eq_true ha4
      rw [if_pos ha, if_pos (by omega)]; exact Nat.le_refl _
  | false =>
      rw [if_neg (of_decide_eq_false ha4)]
      cases hb4 : decide (1099511627776 ≤ b) with
      | true =>
          rw [if_pos (of_decide_eq_true hb4)]
          cases ha3 : decide (1073741824 ≤ a) with
          | true => rw [if_pos (of_decide_eq_true ha3)]; omega
          | false =>
              rw [if_neg (of_decide_eq_false ha3)]
              cases ha2 : decide (1048576 ≤ a) with
              | true => rw [if_pos (of_decide_eq_true ha2)]; omega
              | false =>
                  rw [if_neg (of_decide_eq_false ha2)]
                  cases ha1 : decide (1024 ≤ a) with
                  | true => rw [if_pos (of_decide_eq_true ha1)]; omega
                  | false => rw [if_neg (of_decide_eq_false ha1)]; omega
      | false =>
          rw [if_neg (of_decide_eq_false hb4)]
          cases ha3 : decide (1073741824 ≤ a) with
          | true =>
              have ha := of_decide_eq_true ha3
              rw [if_pos ha, if_pos (by omega)]; exact Nat.le_refl _
          | false =>
              rw [if_neg (of_decide_eq_false ha3)]
              cases hb3 : decide (1073741824 ≤ b) with
              | true =>
                  rw [if_pos (of_decide_eq_true hb3)]
                  cases ha2 : decide (1048576 ≤ a) with
                  | true => rw [if_pos (of_decide_eq_true ha2)]; omega
                  | false =>
                      rw [if_neg (of_decide_eq_false ha2)]
                      cases ha1 : decide (1024 ≤ a) with
                      | true => rw [if_pos (of_decide_eq_true ha1)]; omega
                      | false => rw [if_neg (of_decide_eq_false ha1)]; omega
              | false =>
                  rw [if_neg (of_decide_eq_false hb3)]
                  cases ha2 : decide (1048576 ≤ a) with
                  | true =>
                      have ha := of_decide_eq_true ha2
                      rw [if_pos ha, if_pos (by omega)]; exact Nat.le_refl _
                  | false =>
                      rw [if_neg (of_decide_eq_false ha2)]
                      cases hb2 : decide (1048576 ≤ b) with
                      | true =>
                          rw [if_pos (of_decide_eq_true hb2)]
                          cases ha1 : decide (1024 ≤ a) with
                          | true => rw [if_pos (of_decide_eq_true ha1)]; omega
                          | false => rw [if_neg (of_decide_eq_false ha1)]; omega
                      | false =>
                          rw [if_neg (of_decide_eq_false hb2)]
                          cases ha1 : decide (1024 ≤ a) with
                          | true =>
                              have ha := of_decide_eq_true ha1
                              rw [if_pos ha, if_pos (by omega)]; exact Nat.le_refl _
                          | false =>
                              rw [if_neg (of_decide_eq_false ha1)]
                              cases hb1 : decide (1024 ≤ b) with
                              | true => rw [if_pos (of_decide_eq_true hb1)]; omega
                              | false => rw [if_neg (of_decide_eq_false hb1)]; omega

private theorem property_part3 (n : BitVec 64) :
    ∃ u : Nat,
      u ≤ 4 ∧
      BehaviorV2 (entryProgForBody Captured.program 2) (Spec.memSizeRefQuery n) (Spec.unitOut n u) ∧
      ¬ DivergesV2 (entryProgForBody Captured.program 2) (Spec.memSizeRefQuery n) ∧
      (u > 0 → Spec.unitThreshold u ≤ n.toNat) ∧
      (u < 4 → n.toNat < Spec.unitThreshold (u + 1)) := by
  have hb := body2_behavior n
  have hm := modelUnit_spec n.toNat
  exact ⟨modelUnit n.toNat, hm.1, hb.1, hb.2.1, hm.2.1, hm.2.2⟩

private theorem body2_unique (n : BitVec 64) (u : Nat)
    (hB : BehaviorV2 (entryProgForBody Captured.program 2) (Spec.memSizeRefQuery n) (Spec.unitOut n u)) :
    u = modelUnit n.toNat :=
  unitOut_inj ((body2_behavior n).2.2 (Spec.unitOut n u) hB)

set_option maxHeartbeats 400000 in
private theorem property_part4 (a b : BitVec 64) (ua ub : Nat)
    (hLe : a.toNat ≤ b.toNat)
    (hBa : BehaviorV2 (entryProgForBody Captured.program 2) (Spec.memSizeRefQuery a) (Spec.unitOut a ua))
    (hBb : BehaviorV2 (entryProgForBody Captured.program 2) (Spec.memSizeRefQuery b) (Spec.unitOut b ub)) :
    ua ≤ ub := by
  have hua : ua = modelUnit a.toNat := body2_unique a ua hBa
  have hub : ub = modelUnit b.toNat := body2_unique b ub hBb
  rw [hua, hub]
  exact modelUnit_mono hLe

private theorem property_holds : Spec.memorySizeSpec Captured.program :=
  ⟨body0_behavior, body1_behavior, property_part3, property_part4⟩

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
  | 2 =>
      have same : Captured.program.bodies[2] = body := Option.some.inj found
      subst body
      exact ⟨found, rfl, fun q hValid _ => body2_wf q hValid⟩
  | _ + 3 => cases found

end Proof
