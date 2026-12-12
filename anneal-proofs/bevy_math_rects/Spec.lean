module
prelude
public import Trusted.MirSemantics

@[expose] public section

namespace Spec

open Trusted.MirAst Trusted.MirSemantics

def u32Val (n : Nat) : Val :=
  .scalar ⟨.i32, false, BitVec.ofNat 128 n⟩

def i32Val (bits : Nat) : Val :=
  .scalar ⟨.i32, true, BitVec.ofNat 128 bits⟩

def u32PairOut (a b : Nat) : TerminalOut :=
  .returned ⟨.tuple [u32Val a, u32Val b], ⟨[]⟩⟩

def i32PairOut (a b : Nat) : TerminalOut :=
  .returned ⟨.tuple [i32Val a, i32Val b], ⟨[]⟩⟩

def i32Out (bits : Nat) : TerminalOut :=
  .returned ⟨i32Val bits, ⟨[]⟩⟩

def boolOut (b : Bool) : TerminalOut :=
  .returned ⟨.bool b, ⟨[]⟩⟩

def mkQuery (args : List Val) : Query :=
  { args := args, callerMem := ⟨[]⟩ }

-- Two's complement bit encodings for signed 32-bit constants
def i32MinBits : Nat := 0x8000_0000 -- -2147483648 (i32::MIN)
def i32Neg1Bits : Nat := 0xFFFF_FFFF -- -1
def i32Neg2Bits : Nat := 0xFFFF_FFFE -- -2

-- Bug 1 (`urect.rs:333-348`): URect::inflate(i32::MIN) wraps `-i32::MIN == i32::MIN`
-- in release mode, shifting `[u32::MAX - 10, u32::MAX]` to a non-empty `[2147483637, 2147483647]`.
def qUrectInflateMin : Query :=
  mkQuery [u32Val 4294967285, u32Val 4294967295, i32Val i32MinBits]

def outUrectInflateMinBug : TerminalOut :=
  u32PairOut 2147483637 2147483647

-- Bug 2a (`urect.rs:316,346`): URect::inflate(-2) on [4, 6] returns (4, 4) instead of
-- documented `URect::EMPTY = (u32::MAX, 0)`, which then corrupts `union` with [10, 20].
def qUrectInflateCollapse : Query :=
  mkQuery [u32Val 4, u32Val 6, i32Val i32Neg2Bits]

def outUrectInflateCollapseBug : TerminalOut :=
  u32PairOut 4 4

def qUrectUnionWithCollapsed : Query :=
  mkQuery [u32Val 10, u32Val 20, u32Val 4, u32Val 4]

def outUrectUnionCorrupted : TerminalOut :=
  u32PairOut 4 20

def qUrectUnionWithRealEmpty : Query :=
  mkQuery [u32Val 10, u32Val 20, u32Val 4294967295, u32Val 0]

def outUrectUnionPreserved : TerminalOut :=
  u32PairOut 10 20

-- Bug 2b (`irect.rs:319,343`): IRect::inflate(-2) on [4, 6] returns (4, 4) instead of
-- documented `IRect::EMPTY = (i32::MAX, i32::MIN)`.
def qIrectInflateCollapse : Query :=
  mkQuery [i32Val 4, i32Val 6, i32Val i32Neg2Bits]

def outIrectInflateCollapseBug : TerminalOut :=
  i32PairOut 4 4

-- Bug 3 (`irect.rs:90-107`): IRect::from_center_size(_, -1) computes `half_size = -1 / 2 = 0`,
-- so `assert!(half_size >= 0)` evaluates to `true` in release mode (violating `# Panics` doc),
-- whereas `size = -2` evaluates to `false` (triggers the panic).
def qIrectFromCenterNeg1 : Query :=
  mkQuery [i32Val i32Neg1Bits]

def qIrectFromCenterNeg2 : Query :=
  mkQuery [i32Val i32Neg2Bits]

-- Bug 4a (`irect.rs:213-225`): IRect::center on [-2, -1] rounds UP to -1 instead of
-- documented rounding down to -2.
def qIrectCenterNegOdd : Query :=
  mkQuery [i32Val i32Neg2Bits, i32Val i32Neg1Bits]

def outIrectCenterNegOddBug : TerminalOut :=
  i32Out i32Neg1Bits

-- Bug 4b (`irect.rs:223-225`): IRect::center on [i32::MAX - 2, i32::MAX] overflows
-- `(min + max)` and wraps to -2, outside the rectangle!
def qIrectCenterOverflow : Query :=
  mkQuery [i32Val 2147483645, i32Val 2147483647]

def outIrectCenterOverflowBug : TerminalOut :=
  i32Out i32Neg2Bits

/-- Combined formal refutation of 4 unreported bugs in Bevy's `URect` and `IRect`
(`crates/bevy_math/src/rects/urect.rs` and `crates/bevy_math/src/rects/irect.rs`),
paired with full UB-freedom (`WellFormedV2`) across all valid inputs of all 5 bodies. -/
noncomputable def rectBugWitnesses (program : Program) : Prop :=
  -- Bug 1: URect::inflate(i32::MIN) produces a non-empty shifted rect instead of EMPTY
  (BehaviorV2 (entryProgForBody program 0) qUrectInflateMin outUrectInflateMinBug ∧
    ¬ DivergesV2 (entryProgForBody program 0) qUrectInflateMin) ∧
  -- Bug 2a: URect::inflate(-2) returns (4, 4) != EMPTY, corrupting union with [10, 20]
  (BehaviorV2 (entryProgForBody program 0) qUrectInflateCollapse outUrectInflateCollapseBug ∧
    BehaviorV2 (entryProgForBody program 1) qUrectUnionWithCollapsed outUrectUnionCorrupted ∧
    BehaviorV2 (entryProgForBody program 1) qUrectUnionWithRealEmpty outUrectUnionPreserved) ∧
  -- Bug 2b: IRect::inflate(-2) returns (4, 4) != EMPTY
  (BehaviorV2 (entryProgForBody program 2) qIrectInflateCollapse outIrectInflateCollapseBug) ∧
  -- Bug 3: IRect::from_center_size(_, -1) passes `assert!(half_size >= 0)` (`true`) in release mode,
  -- whereas `size = -2` fails it (`false`)
  (BehaviorV2 (entryProgForBody program 3) qIrectFromCenterNeg1 (boolOut true) ∧
    BehaviorV2 (entryProgForBody program 3) qIrectFromCenterNeg2 (boolOut false)) ∧
  -- Bug 4a & 4b: IRect::center rounds toward zero on [-2, -1] (returning -1, not -2)
  -- and wraps to -2 on [i32::MAX - 2, i32::MAX]
  (BehaviorV2 (entryProgForBody program 4) qIrectCenterNegOdd outIrectCenterNegOddBug ∧
    BehaviorV2 (entryProgForBody program 4) qIrectCenterOverflow outIrectCenterOverflowBug)

noncomputable def specs : SpecsV2 :=
  { safety := fun _ _ => True
    property := rectBugWitnesses }

end Spec

end
