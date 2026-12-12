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

open Trusted.MirAst Trusted.MirSemantics Anneal.MirWp Anneal.MirTotal Anneal.MirSymExec Anneal.MirSymExecCall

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

private theorem pow64_le_pow128 : Nat.pow 2 64 ≤ Nat.pow 2 128 :=
  Anneal.BitVec.nat_pow_le_pow_right (by decide : 64 ≤ 128)

private theorem lt_pow128_of_lt_pow64 {n : Nat} (h : n < Nat.pow 2 64) : n < Nat.pow 2 128 :=
  Nat.lt_of_lt_of_le h pow64_le_pow128

private theorem phi_lt_pow64 : (11400714817187610625 : Nat) < Nat.pow 2 64 := by
  rw [pow2_64]; decide

private theorem mask_lt_pow64 : (4261412864 : Nat) < Nat.pow 2 64 := by
  rw [pow2_64]; decide

private theorem low32_lt_pow64 : (4294967295 : Nat) < Nat.pow 2 64 := by
  rw [pow2_64]; decide

private theorem c25_lt_pow64 : (25 : Nat) < Nat.pow 2 64 := by
  rw [pow2_64]; decide

private theorem c25_lt_half32 : (25 : Nat) < intWidthHalfModulus .i32 := by
  change (25 : Nat) < Nat.pow 2 (16 + 15)
  rw [show Nat.pow 2 (16 + 15) = Nat.pow 2 16 * Nat.pow 2 15 from Nat.pow_add 2 16 15, pow2_16]
  decide

private def upperPhi : BitVec 64 := BitVec.ofNat 64 0x9e37_79b9_0000_0001
private def upperPhiInv : BitVec 64 := BitVec.ofNat 64 0x61c8_8647_0000_0001
private def h2Mask : BitVec 64 := BitVec.ofNat 64 0xFE00_0000

private def model64 (x : BitVec 64) : BitVec 64 := x * upperPhi
private def mix32 (h : BitVec 64) : BitVec 64 := h ^^^ ((h >>> 25) &&& h2Mask)
private def model32 (x : BitVec 64) : BitVec 64 := mix32 (model64 x)

private theorem upperPhi_toNat : upperPhi.toNat = 11400714817187610625 := by
  rw [upperPhi, bv_toNat_ofNat, Nat.mod_eq_of_lt phi_lt_pow64]

private theorem upperPhiInv_toNat : upperPhiInv.toNat = 7046029256521940993 := by
  rw [upperPhiInv, bv_toNat_ofNat, Nat.mod_eq_of_lt (by rw [pow2_64]; decide)]

private theorem h2Mask_toNat : h2Mask.toNat = 4261412864 := by
  rw [h2Mask, bv_toNat_ofNat, Nat.mod_eq_of_lt mask_lt_pow64]

private theorem low32Mask_toNat : Spec.low32Mask.toNat = 4294967295 := by
  rw [Spec.low32Mask, bv_toNat_ofNat, Nat.mod_eq_of_lt low32_lt_pow64]

private theorem upperPhi_mul_inv : upperPhi * upperPhiInv = BitVec.ofNat 64 1 := by
  apply Anneal.BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_mul, upperPhi_toNat, upperPhiInv_toNat, bv_toNat_ofNat]

private theorem inv_mul_upperPhi : upperPhiInv * upperPhi = BitVec.ofNat 64 1 := by
  rw [BitVec.mul_comm]; exact upperPhi_mul_inv

private theorem model64_inv_left (x : BitVec 64) : model64 x * upperPhiInv = x := by
  unfold model64
  rw [BitVec.mul_assoc, upperPhi_mul_inv, BitVec.mul_one]

private theorem model64_inv_right (y : BitVec 64) : model64 (y * upperPhiInv) = y := by
  unfold model64
  rw [BitVec.mul_assoc, inv_mul_upperPhi, BitVec.mul_one]

private theorem testBit_eq_false_of_lt {m i : Nat} (h : m < Nat.pow 2 i) :
    m.testBit i = false := by
  unfold Nat.testBit
  rw [Nat.shiftRight_eq_div_pow, show (2 : Nat) ^ i = Nat.pow 2 i from rfl, Nat.div_eq_of_lt h]
  rfl

private theorem low32Mask_testBit (i : Nat) :
    Spec.low32Mask.toNat.testBit i = decide (i < 32) := by
  cases h : decide (i < 32) with
  | true =>
      have hi : i < 32 := of_decide_eq_true h
      rw [low32Mask_toNat]
      have hAll : ∀ k : Fin 32, (4294967295 : Nat).testBit k.val = true := by decide
      exact hAll ⟨i, hi⟩
  | false =>
      have hge : 32 ≤ i := Nat.le_of_not_lt (of_decide_eq_false h)
      have hlt : Spec.low32Mask.toNat < Nat.pow 2 i :=
        Nat.lt_of_lt_of_le (by rw [low32Mask_toNat, pow2_32]; decide)
          (Anneal.BitVec.nat_pow_le_pow_right hge)
      exact testBit_eq_false_of_lt hlt

private theorem and_low32Mask_eq_setWidth (a : BitVec 64) :
    (a &&& Spec.low32Mask) = Anneal.BitVec.setWidth 64 (Anneal.BitVec.setWidth 32 a) := by
  apply Anneal.BitVec.eq_of_testBit_eq
  intro i hi
  change (Anneal.BitVec.and a Spec.low32Mask).toNat.testBit i =
    (Anneal.BitVec.setWidth 64 (Anneal.BitVec.setWidth 32 a)).toNat.testBit i
  rw [Anneal.BitVec.testBit_and, Anneal.BitVec.testBit_setWidth, Anneal.BitVec.testBit_setWidth,
    low32Mask_testBit, decide_eq_true hi, Bool.true_and, Bool.and_comm]

private theorem setWidth32_upperPhi : Anneal.BitVec.setWidth 32 upperPhi = BitVec.ofNat 32 1 := by
  apply Anneal.BitVec.eq_of_toNat_eq
  rw [Anneal.BitVec.toNat_setWidth, upperPhi_toNat, bv_toNat_ofNat]

private theorem setWidth32_mul (a b : BitVec 64) :
    Anneal.BitVec.setWidth 32 (a * b) =
      Anneal.BitVec.setWidth 32 a * Anneal.BitVec.setWidth 32 b := by
  apply Anneal.BitVec.eq_of_toNat_eq
  rw [Anneal.BitVec.toNat_setWidth, BitVec.toNat_mul, BitVec.toNat_mul,
    Anneal.BitVec.toNat_setWidth, Anneal.BitVec.toNat_setWidth]
  change (a.toNat * b.toNat % Nat.pow 2 64) % Nat.pow 2 32 =
    ((a.toNat % Nat.pow 2 32) * (b.toNat % Nat.pow 2 32)) % Nat.pow 2 32
  have h64 : Nat.pow 2 64 = Nat.pow 2 32 * Nat.pow 2 32 := by
    change (2 : Nat) ^ (32 + 32) = Nat.pow 2 32 * Nat.pow 2 32
    exact Nat.pow_add 2 32 32
  have hmod : ∀ n : Nat, (n % Nat.pow 2 64) % Nat.pow 2 32 = n % Nat.pow 2 32 := by
    intro n
    rw [h64]
    have hq : n = (Nat.pow 2 32 * Nat.pow 2 32) * (n / (Nat.pow 2 32 * Nat.pow 2 32)) +
        n % (Nat.pow 2 32 * Nat.pow 2 32) := (Nat.div_add_mod _ _).symm
    conv => rhs; rw [hq]
    rw [Nat.mul_assoc, Nat.mul_add_mod]
  rw [hmod, Nat.mul_mod]

private theorem model64_low32 (x : BitVec 64) :
    (model64 x &&& Spec.low32Mask) = (x &&& Spec.low32Mask) := by
  rw [and_low32Mask_eq_setWidth, and_low32Mask_eq_setWidth]
  unfold model64
  rw [setWidth32_mul, setWidth32_upperPhi, BitVec.mul_one]

private theorem testBit_h2Mask_ge_32 (i : Nat) (h32 : 32 ≤ i) :
    h2Mask.toNat.testBit i = false := by
  have hlt : h2Mask.toNat < Nat.pow 2 i :=
    Nat.lt_of_lt_of_le (by rw [h2Mask_toNat, pow2_32]; decide)
      (Anneal.BitVec.nat_pow_le_pow_right h32)
  exact testBit_eq_false_of_lt hlt

private theorem testBit_h2Mask_lt_25 (i : Nat) (h25 : i < 25) :
    h2Mask.toNat.testBit i = false := by
  rw [h2Mask_toNat]
  have hAll : ∀ k : Fin 25, (4261412864 : Nat).testBit k.val = false := by decide
  exact hAll ⟨i, h25⟩

private theorem mix32_upper32 (h : BitVec 64) :
    (mix32 h >>> 32) = (h >>> 32) := by
  apply Anneal.BitVec.eq_of_testBit_eq
  intro i _
  change (Anneal.BitVec.ushr (Anneal.BitVec.xor h (Anneal.BitVec.and (Anneal.BitVec.ushr h 25) h2Mask)) 32).toNat.testBit i =
    (Anneal.BitVec.ushr h 32).toNat.testBit i
  rw [Anneal.BitVec.testBit_ushr, Anneal.BitVec.testBit_ushr,
    Anneal.BitVec.testBit_xor, Anneal.BitVec.testBit_and,
    testBit_h2Mask_ge_32 (i + 32) (Nat.le_add_left 32 i),
    Bool.and_false, Bool.bne_false]

private theorem mix32_invol (h : BitVec 64) : mix32 (mix32 h) = h := by
  have hShift : (mix32 h >>> 25) &&& h2Mask = (h >>> 25) &&& h2Mask := by
    apply Anneal.BitVec.eq_of_testBit_eq
    intro i _
    change (Anneal.BitVec.and (Anneal.BitVec.ushr (Anneal.BitVec.xor h (Anneal.BitVec.and (Anneal.BitVec.ushr h 25) h2Mask)) 25) h2Mask).toNat.testBit i =
      (Anneal.BitVec.and (Anneal.BitVec.ushr h 25) h2Mask).toNat.testBit i
    rw [Anneal.BitVec.testBit_and, Anneal.BitVec.testBit_and,
      Anneal.BitVec.testBit_ushr, Anneal.BitVec.testBit_ushr,
      Anneal.BitVec.testBit_xor, Anneal.BitVec.testBit_and]
    cases h25 : decide (i < 25) with
    | true =>
        have hi : i < 25 := of_decide_eq_true h25
        rw [testBit_h2Mask_lt_25 i hi, Bool.and_false, Bool.and_false]
    | false =>
        have hge : 25 ≤ i := Nat.le_of_not_lt (of_decide_eq_false h25)
        have hge32 : 32 ≤ i + 25 := Nat.le_trans (by decide : 32 ≤ 25 + 25) (Nat.add_le_add_right hge 25)
        rw [testBit_h2Mask_ge_32 (i + 25) hge32, Bool.and_false, Bool.bne_false]
  change mix32 h ^^^ ((mix32 h >>> 25) &&& h2Mask) = h
  rw [hShift]
  apply Anneal.BitVec.eq_of_testBit_eq
  intro i _
  change (Anneal.BitVec.xor (Anneal.BitVec.xor h ((h >>> 25) &&& h2Mask)) ((h >>> 25) &&& h2Mask)).toNat.testBit i =
    h.toNat.testBit i
  rw [Anneal.BitVec.testBit_xor, Anneal.BitVec.testBit_xor]
  cases h.toNat.testBit i <;> cases (((h >>> 25) &&& h2Mask).toNat.testBit i) <;> rfl

private theorem model32_inv_left (x : BitVec 64) : mix32 (model32 x) * upperPhiInv = x := by
  unfold model32
  rw [mix32_invol, model64_inv_left]

private theorem model32_inv_right (z : BitVec 64) : model32 (mix32 z * upperPhiInv) = z := by
  unfold model32
  rw [model64_inv_right, mix32_invol]

private def symArg0 : List SymVal := [.scalar (.var 0 .i64 false)]

private def symEnv (x : BitVec 64) : SymEnv :=
  fun _ => Spec.u64Val x

private def symMul64 : SymScalar :=
  .binOp .mul (.var 0 .i64 false)
    (.lit ⟨.i64, false, BitVec.ofNat 128 11400714817187610625⟩)

private def symHash32 : SymScalar :=
  .binOp .bitXor symMul64
    (.binOp .bitAnd
      (.shift .shr symMul64 (.lit ⟨.i32, true, BitVec.ofNat 128 25⟩))
      (.lit ⟨.i64, false, BitVec.ofNat 128 4261412864⟩))

private theorem run64_ok :
    symProgRunSteps (entryProgForBody Captured.program 0) 20
      (symProgEntry 0 Captured.body_0 symArg0) = .ret (.scalar symMul64) [] := rfl

private theorem run32_ok :
    symProgRunSteps (entryProgForBody Captured.program 1) 40
      (symProgEntry 1 Captured.body_1 symArg0) = .ret (.scalar symHash32) [] := rfl

private theorem u64Val_bits_lt (x : BitVec 64) :
    (BitVec.ofNat 128 x.toNat).toNat < intWidthModulus .i64 := by
  rw [bv_toNat_ofNat, Nat.mod_eq_of_lt (lt_pow128_of_lt_pow64 x.isLt)]
  exact x.isLt

private theorem u64Val_truncate (x : BitVec 64) :
    truncateBits .i64 (BitVec.ofNat 128 x.toNat) = BitVec.ofNat 128 x.toNat :=
  truncateBits_of_toNat_lt (u64Val_bits_lt x)

private theorem symArg0_eval (x : BitVec 64) :
    symArg0.map (SymVal.eval (symEnv x)) = [Spec.u64Val x] := by
  dsimp only [symArg0, List.map, SymVal.eval, SymScalar.eval, symEnv, Spec.u64Val]
  rw [truncateBitsComp_eq, u64Val_truncate]

private theorem u64Scalar_wf (x : BitVec 64) :
    (ScalarVal.mk .i64 false (BitVec.ofNat 128 x.toNat)).wf = true := by
  unfold ScalarVal.wf
  exact decide_eq_true (u64Val_truncate x)

private theorem checkVal_u64 (x : BitVec 64) :
    checkVal (Spec.u64Val x) (.int .i64 false) = true := by
  dsimp only [checkVal, Spec.u64Val, Val.ty?]
  rw [u64Scalar_wf x]
  rfl

private theorem valid_u64_arg_0 (x : BitVec 64) :
    ValidEntryArgs Captured.body_0 [Spec.u64Val x] := by
  unfold ValidEntryArgs
  change (checkVal (Spec.u64Val x) (.int .i64 false) && true) = true
  rw [checkVal_u64 x]; rfl

private theorem valid_u64_arg_1 (x : BitVec 64) :
    ValidEntryArgs Captured.body_1 [Spec.u64Val x] := by
  unfold ValidEntryArgs
  change (checkVal (Spec.u64Val x) (.int .i64 false) && true) = true
  rw [checkVal_u64 x]; rfl

private theorem phi128_toNat : (BitVec.ofNat 128 11400714817187610625).toNat = 11400714817187610625 := by
  rw [bv_toNat_ofNat, Nat.mod_eq_of_lt (lt_pow128_of_lt_pow64 phi_lt_pow64)]

private theorem mask128_toNat : (BitVec.ofNat 128 4261412864).toNat = 4261412864 := by
  rw [bv_toNat_ofNat, Nat.mod_eq_of_lt (lt_pow128_of_lt_pow64 mask_lt_pow64)]

private theorem c25_toNat : (BitVec.ofNat 128 25).toNat = 25 := by
  rw [bv_toNat_ofNat, Nat.mod_eq_of_lt (lt_pow128_of_lt_pow64 c25_lt_pow64)]

private theorem eval_binOp_of_eq (env : SymEnv) (op : BinOp) (l r : SymScalar)
    {lv rv res : ScalarVal}
    (hl : l.eval env = lv) (hr : r.eval env = rv)
    (hop : evalBinOp op (.scalar lv) (.scalar rv) = .ok (.scalar res)) :
    (SymScalar.binOp op l r).eval env = res := by
  dsimp only [SymScalar.eval]
  rw [hl, hr, evalBinOpComp_eq, hop]

private theorem eval_shift_of_eq (env : SymEnv) (op : BinOp) (l r : SymScalar)
    {lv rv res : ScalarVal}
    (hl : l.eval env = lv) (hr : r.eval env = rv)
    (hop : evalBinOp op (.scalar lv) (.scalar rv) = .ok (.scalar res)) :
    (SymScalar.shift op l r).eval env = res := by
  dsimp only [SymScalar.eval]
  rw [hl, hr, evalBinOpComp_eq, hop]

private theorem symMul64_eval (x : BitVec 64) :
    symMul64.eval (symEnv x) = ⟨.i64, false, BitVec.ofNat 128 (model64 x).toNat⟩ := by
  have hPhiLt : (BitVec.ofNat 128 11400714817187610625).toNat < intWidthModulus .i64 := by
    rw [phi128_toNat]; exact phi_lt_pow64
  have hL : (SymScalar.var 0 .i64 false).eval (symEnv x) = ⟨.i64, false, BitVec.ofNat 128 x.toNat⟩ := by
    dsimp only [SymScalar.eval, symEnv, Spec.u64Val]
    rw [truncateBitsComp_eq, u64Val_truncate]
  have hR : (SymScalar.lit ⟨.i64, false, BitVec.ofNat 128 11400714817187610625⟩).eval (symEnv x) =
      ⟨.i64, false, BitVec.ofNat 128 11400714817187610625⟩ := by
    dsimp only [SymScalar.eval]
    rw [truncateBitsComp_eq, truncateBits_of_toNat_lt hPhiLt]
  have hOp : evalBinOp .mul
      (.scalar ⟨.i64, false, BitVec.ofNat 128 x.toNat⟩)
      (.scalar ⟨.i64, false, BitVec.ofNat 128 11400714817187610625⟩) =
      .ok (.scalar ⟨.i64, false, BitVec.ofNat 128 (model64 x).toNat⟩) := by
    rw [evalBinOp_mul_unsigned_eq .i64 (u64Val_bits_lt x) hPhiLt]
    apply congrArg Except.ok
    apply congrArg Val.scalar
    apply congrArg (ScalarVal.mk .i64 false)
    apply congrArg (BitVec.ofNat 128)
    rw [phi128_toNat, bv_toNat_ofNat, Nat.mod_eq_of_lt (lt_pow128_of_lt_pow64 x.isLt)]
    unfold model64
    rw [BitVec.toNat_mul, upperPhi_toNat]
    rfl
  exact eval_binOp_of_eq (symEnv x) .mul _ _ hL hR hOp

private theorem out64_eval (x : BitVec 64) :
    (SymVal.scalar symMul64).eval (symEnv x) = Spec.u64Val (model64 x) := by
  dsimp only [SymVal.eval, Spec.u64Val]
  rw [symMul64_eval]

private theorem out32_eval (x : BitVec 64) :
    (SymVal.scalar symHash32).eval (symEnv x) = Spec.u64Val (model32 x) := by
  have hm := u64Val_bits_lt (model64 x)
  have h25Lt : (BitVec.ofNat 128 25).toNat < intWidthHalfModulus .i32 := by
    rw [c25_toNat]; exact c25_lt_half32
  have h25Mod : (BitVec.ofNat 128 25).toNat < intWidthModulus .i32 :=
    Nat.lt_trans h25Lt (intWidthHalfModulus_lt_modulus .i32)
  have hMaskLt : (BitVec.ofNat 128 4261412864).toNat < intWidthModulus .i64 := by
    rw [mask128_toNat]; exact mask_lt_pow64
  have hShrSym :
      (SymScalar.shift .shr symMul64 (.lit ⟨.i32, true, BitVec.ofNat 128 25⟩)).eval (symEnv x) =
      ⟨.i64, false, BitVec.ofNat 128 (model64 x >>> 25).toNat⟩ := by
    have h25Eval : (SymScalar.lit ⟨.i32, true, BitVec.ofNat 128 25⟩).eval (symEnv x) =
        ⟨.i32, true, BitVec.ofNat 128 25⟩ := by
      dsimp only [SymScalar.eval]
      rw [truncateBitsComp_eq, truncateBits_of_toNat_lt h25Mod]
    have hOp : evalBinOp .shr
        (.scalar ⟨.i64, false, BitVec.ofNat 128 (model64 x).toNat⟩)
        (.scalar ⟨.i32, true, BitVec.ofNat 128 25⟩) =
        .ok (.scalar ⟨.i64, false, BitVec.ofNat 128 (model64 x >>> 25).toNat⟩) := by
      rw [evalBinOp_shr_unsigned_signed_rhs_eq .i64 .i32 hm h25Lt]
      apply congrArg Except.ok
      apply congrArg Val.scalar
      apply congrArg (ScalarVal.mk .i64 false)
      apply congrArg (BitVec.ofNat 128)
      rw [c25_toNat, bv_toNat_ofNat, Nat.mod_eq_of_lt (lt_pow128_of_lt_pow64 (model64 x).isLt),
        BitVec.toNat_ushiftRight]
      rfl
    exact eval_shift_of_eq (symEnv x) .shr _ _ (symMul64_eval x) h25Eval hOp
  have hAndSym :
      (SymScalar.binOp .bitAnd
        (.shift .shr symMul64 (.lit ⟨.i32, true, BitVec.ofNat 128 25⟩))
        (.lit ⟨.i64, false, BitVec.ofNat 128 4261412864⟩)).eval (symEnv x) =
      ⟨.i64, false, BitVec.ofNat 128 ((model64 x >>> 25) &&& h2Mask).toNat⟩ := by
    have hMaskEval : (SymScalar.lit ⟨.i64, false, BitVec.ofNat 128 4261412864⟩).eval (symEnv x) =
        ⟨.i64, false, BitVec.ofNat 128 4261412864⟩ := by
      dsimp only [SymScalar.eval]
      rw [truncateBitsComp_eq, truncateBits_of_toNat_lt hMaskLt]
    have hOp : evalBinOp .bitAnd
        (.scalar ⟨.i64, false, BitVec.ofNat 128 (model64 x >>> 25).toNat⟩)
        (.scalar ⟨.i64, false, BitVec.ofNat 128 4261412864⟩) =
        .ok (.scalar ⟨.i64, false, BitVec.ofNat 128 ((model64 x >>> 25) &&& h2Mask).toNat⟩) := by
      rw [evalBinOp_bitAnd_eq .i64 false _ _ (u64Val_bits_lt (model64 x >>> 25)) hMaskLt]
      apply congrArg Except.ok
      apply congrArg Val.scalar
      apply congrArg (ScalarVal.mk .i64 false)
      have hEq1 :
          BitVec.ofNat 128
            (Nat.land (BitVec.ofNat 128 (model64 x >>> 25).toNat).toNat
              (BitVec.ofNat 128 4261412864).toNat) =
          BitVec.ofNat 128 ((model64 x >>> 25) &&& h2Mask).toNat := by
        apply congrArg (BitVec.ofNat 128)
        rw [mask128_toNat, bv_toNat_ofNat,
          Nat.mod_eq_of_lt (lt_pow128_of_lt_pow64 (model64 x >>> 25).isLt),
          BitVec.toNat_and, h2Mask_toNat]
        rfl
      rw [hEq1, u64Val_truncate]
    exact eval_binOp_of_eq (symEnv x) .bitAnd _ _ hShrSym hMaskEval hOp
  have hXorOp : evalBinOp .bitXor
      (.scalar ⟨.i64, false, BitVec.ofNat 128 (model64 x).toNat⟩)
      (.scalar ⟨.i64, false, BitVec.ofNat 128 ((model64 x >>> 25) &&& h2Mask).toNat⟩) =
      .ok (.scalar ⟨.i64, false, BitVec.ofNat 128 (model32 x).toNat⟩) := by
    rw [evalBinOp_bitXor_eq .i64 false _ _ hm (u64Val_bits_lt ((model64 x >>> 25) &&& h2Mask))]
    apply congrArg Except.ok
    apply congrArg Val.scalar
    apply congrArg (ScalarVal.mk .i64 false)
    have hEq2 :
        BitVec.ofNat 128
          (Nat.xor (BitVec.ofNat 128 (model64 x).toNat).toNat
            (BitVec.ofNat 128 ((model64 x >>> 25) &&& h2Mask).toNat).toNat) =
        BitVec.ofNat 128 (model32 x).toNat := by
      apply congrArg (BitVec.ofNat 128)
      rw [bv_toNat_ofNat, Nat.mod_eq_of_lt (lt_pow128_of_lt_pow64 (model64 x).isLt),
        bv_toNat_ofNat, Nat.mod_eq_of_lt (lt_pow128_of_lt_pow64 ((model64 x >>> 25) &&& h2Mask).isLt)]
      unfold model32 mix32
      rw [BitVec.toNat_xor]
      rfl
    rw [hEq2, u64Val_truncate]
  dsimp only [SymVal.eval, Spec.u64Val]
  exact congrArg Val.scalar (eval_binOp_of_eq (symEnv x) .bitXor _ _ (symMul64_eval x) hAndSym hXorOp)

private theorem body0_spec (x : BitVec 64) :
    WellFormed (entryProgForBody Captured.program 0) (Spec.u64Query x) ∧
    Behavior (entryProgForBody Captured.program 0) (Spec.u64Query x) (Spec.u64Out (model64 x)) ∧
    ¬ Diverges (entryProgForBody Captured.program 0) (Spec.u64Query x) ∧
    ∀ out, Behavior (entryProgForBody Captured.program 0) (Spec.u64Query x) out →
      out = Spec.u64Out (model64 x) := by
  have h := symProgRunSteps_entry_behavior
    (p := Captured.program) (defId := 0) (body := Captured.body_0)
    rfl (by decide) (symEnv x)
    (by rw [symArg0_eval]; exact valid_u64_arg_0 x)
    run64_ok rfl
  rw [symArg0_eval, out64_eval] at h
  exact ⟨h.1, h.2.1, h.2.2.1, (h.2.2.2 (fun o => o = Spec.u64Out (model64 x)) rfl).2⟩

private theorem body1_spec (x : BitVec 64) :
    WellFormed (entryProgForBody Captured.program 1) (Spec.u64Query x) ∧
    Behavior (entryProgForBody Captured.program 1) (Spec.u64Query x) (Spec.u64Out (model32 x)) ∧
    ¬ Diverges (entryProgForBody Captured.program 1) (Spec.u64Query x) ∧
    ∀ out, Behavior (entryProgForBody Captured.program 1) (Spec.u64Query x) out →
      out = Spec.u64Out (model32 x) := by
  have h := symProgRunSteps_entry_behavior
    (p := Captured.program) (defId := 1) (body := Captured.body_1)
    rfl (by decide) (symEnv x)
    (by rw [symArg0_eval]; exact valid_u64_arg_1 x)
    run32_ok rfl
  rw [symArg0_eval, out32_eval] at h
  exact ⟨h.1, h.2.1, h.2.2.1, (h.2.2.2 (fun o => o = Spec.u64Out (model32 x)) rfl).2⟩

private theorem u64Out_inj {a b : BitVec 64} (h : Spec.u64Out a = Spec.u64Out b) : a = b := by
  apply Anneal.BitVec.eq_of_toNat_eq
  injection h with h1
  injection h1 with h2 _
  injection h2 with h3
  injection h3 with _ _ h4
  have h4' : (BitVec.ofNat 128 a.toNat).toNat = (BitVec.ofNat 128 b.toNat).toNat :=
    congrArg BitVec.toNat h4
  rwa [bv_toNat_ofNat, bv_toNat_ofNat,
    Nat.mod_eq_of_lt (lt_pow128_of_lt_pow64 a.isLt),
    Nat.mod_eq_of_lt (lt_pow128_of_lt_pow64 b.isLt)] at h4'

private theorem property_holds : Spec.entityHashBijection Captured.program := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro x
    have h := body0_spec x
    exact ⟨model64 x, h.2.1, h.2.2.1, model64_low32 x⟩
  · intro x₁ x₂ y h1 h2
    have e1 := u64Out_inj ((body0_spec x₁).2.2.2 _ h1)
    have e2 := u64Out_inj ((body0_spec x₂).2.2.2 _ h2)
    have eqm : model64 x₁ = model64 x₂ := e1.symm.trans e2
    calc x₁ = model64 x₁ * upperPhiInv := (model64_inv_left x₁).symm
      _ = model64 x₂ * upperPhiInv := congrArg (· * upperPhiInv) eqm
      _ = x₂ := model64_inv_left x₂
  · intro y
    refine ⟨y * upperPhiInv, ?_⟩
    have h := (body0_spec (y * upperPhiInv)).2.1
    rwa [model64_inv_right] at h
  · intro x
    have h0 := body0_spec x
    have h1 := body1_spec x
    exact ⟨model64 x, model32 x, h0.2.1, h1.2.1, h1.2.2.1, mix32_upper32 (model64 x)⟩
  · intro x₁ x₂ z h1 h2
    have e1 := u64Out_inj ((body1_spec x₁).2.2.2 _ h1)
    have e2 := u64Out_inj ((body1_spec x₂).2.2.2 _ h2)
    have eqm : model32 x₁ = model32 x₂ := e1.symm.trans e2
    calc x₁ = mix32 (model32 x₁) * upperPhiInv := (model32_inv_left x₁).symm
      _ = mix32 (model32 x₂) * upperPhiInv := congrArg (fun t => mix32 t * upperPhiInv) eqm
      _ = x₂ := model32_inv_left x₂
  · intro z
    refine ⟨mix32 z * upperPhiInv, ?_⟩
    have h := (body1_spec (mix32 z * upperPhiInv)).2.1
    rwa [model32_inv_right] at h

private theorem val_of_checkVal_u64 (v : Val)
    (h : checkVal v (.int .i64 false) = true) :
    ∃ x : BitVec 64, v = Spec.u64Val x := by
  unfold checkVal at h
  cases hty : v.ty? with
  | none => rw [hty] at h; cases h
  | some vt =>
      rw [hty] at h
      have hBeq : vt.beq (.int .i64 false) = true := h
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
                  have hTrunc : truncateBits .i64 bits = bits := of_decide_eq_true hwf
                  have hlt : bits.toNat < Nat.pow 2 64 := by
                    rw [← hTrunc, toNat_truncateBits]
                    exact Nat.mod_lt bits.toNat (Anneal.BitVec.nat_two_pow_pos 64)
                  refine ⟨BitVec.ofNat 64 bits.toNat, ?_⟩
                  unfold Spec.u64Val
                  apply congrArg Val.scalar
                  apply congrArg (ScalarVal.mk .i64 false)
                  apply Anneal.BitVec.eq_of_toNat_eq
                  rw [bv_toNat_ofNat, bv_toNat_ofNat,
                    Nat.mod_eq_of_lt hlt, Nat.mod_eq_of_lt (lt_pow128_of_lt_pow64 hlt)]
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

private theorem args_of_checkArgsMatch_u64 (args : List Val)
    (h : checkArgsMatch args [.int .i64 false] = true) :
    ∃ x : BitVec 64, args = [Spec.u64Val x] := by
  cases args with
  | nil => cases h
  | cons v rest =>
      cases rest with
      | nil =>
          change (checkVal v (.int .i64 false) && true) = true at h
          rw [Bool.and_true] at h
          rcases val_of_checkVal_u64 v h with ⟨x, rfl⟩
          exact ⟨x, rfl⟩
      | cons _ _ =>
          change (checkVal v (.int .i64 false) && false) = true at h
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
      rcases args_of_checkArgsMatch_u64 args valid with ⟨x, rfl⟩
      exact (body0_spec x).1
  | succ id =>
      cases id with
      | zero =>
          have same : Captured.program.bodies[1] = body := Option.some.inj found
          subst body
          refine ⟨found, rfl, ?_⟩
          intro args valid _
          rcases args_of_checkArgsMatch_u64 args valid with ⟨x, rfl⟩
          exact (body1_spec x).1
      | succ id => cases found

end Proof
