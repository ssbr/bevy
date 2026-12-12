module
prelude
public import Init.Data.BitVec.Basic
public import Trusted.MirSemantics

@[expose] public section

namespace Spec

open Trusted.MirAst Trusted.MirSemantics

def u32Val (n : Nat) : Val :=
  .scalar ⟨.i32, false, BitVec.ofNat 128 n⟩

def u32Out (n : Nat) : TerminalOut :=
  .returned ⟨u32Val n, ⟨[]⟩⟩

def tuple3U32Out (a b c : Nat) : TerminalOut :=
  .returned ⟨.tuple [u32Val a, u32Val b, u32Val c], ⟨[]⟩⟩

def mkQuery (args : List Val) : Query :=
  { args := args, callerMem := ⟨[]⟩ }

/-- Mathematical capacity of chunk `c` (`0 ≤ c < 24`):
    chunk 0 has capacity `2^9 = 512`; chunk `c ≥ 1` has capacity `2^(c + 8)`. -/
def chunkCap (c : Nat) : Nat :=
  Nat.pow 2 ((if c == 0 then 1 else c) + 8)

/-- Cumulative starting `full_index` of chunk `c`:
    chunk 0 covers `[0, 512)`; chunk `c ≥ 1` covers `[2^(c + 8), 2^(c + 9))`. -/
def chunkBase (c : Nat) : Nat :=
  if c == 0 then 0 else chunkCap c

/-- Full correctness specification for `FreeBuffer::capacity_of_chunk` (`body_0`)
    and `FreeBuffer::index_info` (`body_1`) from
    `crates/bevy_ecs/src/entity/remote_allocator.rs:246-281`.

    Together with universal `WellFormedV2` (`safetyPre := fun _ _ => True`),
    this discharges the `// SAFETY: The index_info is correct.` obligations
    guarding `self.0.get_unchecked(chunk_index as usize)` and
    `head.add(index_in_chunk as usize)` across all `2^32` possible `full_index`
    values:

    1. **Exact chunk capacities**: for every `c < 24`,
       `capacity_of_chunk(c) == chunkCap c` (`512` for `c = 0`, `2^(c+8)` for `1 ≤ c < 24`).
    2. **Universal bounds safety, consistency, and exact reconstruction**:
       for every `i : BitVec 32`, `index_info(i)` returns `(c, off, cap)` with:
       - `c < 24` (in-bounds for the `[Chunk; 24]` array),
       - `off < cap` (in-bounds for the allocated chunk buffer),
       - `cap = chunkCap c` and `0 < cap`,
       - `chunkBase c + off = i.toNat` (exact partition address).
    3. **Full injectivity (no slot aliasing)**:
       distinct `i, j : BitVec 32` never map to the same `(chunk_index, index_in_chunk, chunk_capacity)`.
    4. **Full surjectivity (exact bijection)**:
       every `(c, off)` with `c < 24` and `off < chunkCap c` is hit by some `i : BitVec 32`. -/
noncomputable def remoteAllocatorChunksCorrect (p : Program) : Prop :=
  let eCap := entryProgForBody p 0
  let eInfo := entryProgForBody p 1
  -- 1. Exact capacity for every valid chunk index `c < 24`
  (∀ c : Nat, c < 24 →
    BehaviorV2 eCap (mkQuery [u32Val c]) (u32Out (chunkCap c))) ∧
  -- 2. Universal bounds safety, consistency, and exact reconstruction for all 2^32 indices
  (∀ i : BitVec 32,
    ∃ c off cap : Nat,
      BehaviorV2 eInfo (mkQuery [u32Val i.toNat]) (tuple3U32Out c off cap) ∧
      c < 24 ∧
      off < cap ∧
      cap = chunkCap c ∧
      0 < cap ∧
      chunkBase c + off = i.toNat) ∧
  -- 3. Full injectivity (no slot aliasing between distinct full_index values)
  (∀ i j : BitVec 32, ∀ out : TerminalOut,
    BehaviorV2 eInfo (mkQuery [u32Val i.toNat]) out →
    BehaviorV2 eInfo (mkQuery [u32Val j.toNat]) out →
    i = j) ∧
  -- 4. Full surjectivity (exact partition of all 2^32 indices across the 24 chunks)
  (∀ c : Nat, c < 24 → ∀ off : Nat, off < chunkCap c →
    ∃ i : BitVec 32,
      BehaviorV2 eInfo (mkQuery [u32Val i.toNat]) (tuple3U32Out c off (chunkCap c)))

noncomputable def specs : SpecsV2 :=
  ⟨fun _ _ => True, remoteAllocatorChunksCorrect⟩

end Spec

end
