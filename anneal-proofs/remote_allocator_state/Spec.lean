module
prelude
public import Init.Data.BitVec.Basic
public import Trusted.MirSemantics

@[expose] public section

namespace Spec

open Trusted.MirAst Trusted.MirSemantics

def u32Val (n : Nat) : Val :=
  .scalar ⟨.i32, false, BitVec.ofNat 128 n⟩

def u64Val (n : Nat) : Val :=
  .scalar ⟨.i64, false, BitVec.ofNat 128 n⟩

def u32Out (n : Nat) : TerminalOut :=
  .returned ⟨u32Val n, ⟨[]⟩⟩

def u64Out (n : Nat) : TerminalOut :=
  .returned ⟨u64Val n, ⟨[]⟩⟩

def boolOut (b : Bool) : TerminalOut :=
  .returned ⟨.bool b, ⟨[]⟩⟩

def mkQuery (args : List Val) : Query :=
  { args := args, callerMem := ⟨[]⟩ }

def u32Max : Nat := 4294967295
def s0Bits : Nat := 4294967296                -- 0x0000_0001_0000_0000 (LENGTH_0)
def s1Bits : Nat := 18446744056529682433      -- 0xFFFF_FFFC_0000_0001 (pop(s0, u32::MAX))
def s2Bits : Nat := 18446744039349813247      -- 0xFFFF_FFF7_FFFF_FFFF (pop(s1, 2))
def sAfter1Bits : Nat := 18446744060824649727 -- 0xFFFF_FFFC_FFFF_FFFF (pop(s0, 1))
def sAfter1MaxBits : Nat := 18446744039349813248 -- 0xFFFF_FFF8_0000_0000 (pop(sAfter1, u32::MAX))

/-- Formal proof of two critical safe-Rust bugs in Bevy's `EntityAllocator`
(`crates/bevy_ecs/src/entity/remote_allocator.rs`, introduced in `1bd6400e5` / PR #18670):

Body mapping:
- `body 0`: `free_count_new_zero_len() -> u64`
- `body 1`: `free_count_length(raw: u64) -> u32`
- `body 2`: `free_count_is_disabled(raw: u64) -> bool`
- `body 3`: `free_count_pop(raw: u64, num: u32) -> u64`
- `body 4`: `fresh_alloc_many_next(cur_next: u32, count: u32) -> u32`
- `body 5`: `fresh_alloc_many_panics(start_new: u32, count: u32) -> bool`

Bug A (Safe-Rust Null-Pointer Dereference UB & Permanent `RemoteAllocator` Deadlock):
  Starting from an empty allocator (`s0 = LENGTH_0`), two panicking `alloc_many` calls
  (`alloc_many(u32::MAX)` then `alloc_many(2)`) execute `FreeCountState::pop` BEFORE
  `FreshAllocator::alloc_many` checks overflow. After the second pop (`s2`), bit 33
  (`DISABLING_BIT`) silently flips from `0` to `1` (permanently deadlocking any
  `RemoteAllocator::alloc()` spin loop) AND `FreeCountState::length(s2)` jumps from `0`
  to `u32::MAX` (`4294967295`) with zero freed entities, causing the very next safe
  `EntityAllocator::alloc()` to dereference uninitialized null chunk 23 (immediate UB).
  More generally, for ALL `n1, n2 : BitVec 32` with `n1.toNat + n2.toNat > 2^32`,
  `pop(pop(s0, n1), n2)` ALWAYS sets `is_disabled = true` and `length > 0`!

Bug B (Safe-Rust Duplicate `Entity` Allocation):
  After allocating `e0 = Entity(0v0)` (`next_entity_index = 1`, `FreeCountState = sAfter1`),
  calling `alloc_many(u32::MAX)` wraps `next_entity_index` via `fetch_add(u32::MAX)` from `1`
  back to `0` before panicking, while `FreeCountState` remains empty (`length = 0`,
  `is_disabled = false`). The next safe `EntityAllocator::alloc()` hands out `Entity(0v0)`
  a second time without `e0` ever having been freed! -/
noncomputable def remoteAllocatorBugs (program : Program) : Prop :=
  let eNew := entryProgForBody program 0
  let eLen := entryProgForBody program 1
  let eDis := entryProgForBody program 2
  let ePop := entryProgForBody program 3
  let eNext := entryProgForBody program 4
  let ePanic := entryProgForBody program 5
  -- Bug A concrete witness: s0 -> pop(u32::MAX) -> s1 -> pop(2) -> s2
  BehaviorV2 eNew (mkQuery []) (u64Out s0Bits) ∧
  BehaviorV2 eLen (mkQuery [u64Val s0Bits]) (u32Out 0) ∧
  BehaviorV2 eDis (mkQuery [u64Val s0Bits]) (boolOut false) ∧
  BehaviorV2 ePop (mkQuery [u64Val s0Bits, u32Val u32Max]) (u64Out s1Bits) ∧
  BehaviorV2 eLen (mkQuery [u64Val s1Bits]) (u32Out 0) ∧
  BehaviorV2 eDis (mkQuery [u64Val s1Bits]) (boolOut false) ∧
  BehaviorV2 ePanic (mkQuery [u32Val 0, u32Val u32Max]) (boolOut true) ∧
  BehaviorV2 ePop (mkQuery [u64Val s1Bits, u32Val 2]) (u64Out s2Bits) ∧
  BehaviorV2 ePanic (mkQuery [u32Val u32Max, u32Val 2]) (boolOut true) ∧
  BehaviorV2 eDis (mkQuery [u64Val s2Bits]) (boolOut true) ∧
  BehaviorV2 eLen (mkQuery [u64Val s2Bits]) (u32Out u32Max) ∧
  -- Bug A universal threshold: ANY two pops exceeding 2^32 corrupt DISABLING_BIT and length
  (∀ n1 n2 : BitVec 32,
    4294967296 < n1.toNat + n2.toNat →
    ∃ s1 s2 len2 : Nat,
      BehaviorV2 ePop (mkQuery [u64Val s0Bits, u32Val n1.toNat]) (u64Out s1) ∧
      BehaviorV2 ePop (mkQuery [u64Val s1, u32Val n2.toNat]) (u64Out s2) ∧
      BehaviorV2 eDis (mkQuery [u64Val s2]) (boolOut true) ∧
      BehaviorV2 eLen (mkQuery [u64Val s2]) (u32Out len2) ∧
      0 < len2) ∧
  -- Bug B witness: alloc e0 (next=1) -> alloc_many(u32::MAX) panics after wrapping next to 0
  BehaviorV2 ePop (mkQuery [u64Val s0Bits, u32Val 1]) (u64Out sAfter1Bits) ∧
  BehaviorV2 ePop (mkQuery [u64Val sAfter1Bits, u32Val u32Max]) (u64Out sAfter1MaxBits) ∧
  BehaviorV2 eLen (mkQuery [u64Val sAfter1MaxBits]) (u32Out 0) ∧
  BehaviorV2 eDis (mkQuery [u64Val sAfter1MaxBits]) (boolOut false) ∧
  BehaviorV2 eNext (mkQuery [u32Val 1, u32Val u32Max]) (u32Out 0) ∧
  BehaviorV2 ePanic (mkQuery [u32Val 1, u32Val u32Max]) (boolOut true)

noncomputable def specs : SpecsV2 :=
  ⟨fun _ _ => True, remoteAllocatorBugs⟩

end Spec

end
