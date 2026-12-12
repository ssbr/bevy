# Bevy Formal Verification Report (Google Anneal)

**Target repository:** `bevyengine/bevy` (`main` @ `a9abe93e5`; no Bevy production code modified — only `#[cfg(test)]` regression tests added on branch `ssbr-fv`)  
**Verifier:** Google Anneal (`cargo-anneal 0.2.0-alpha.18`, omnibus toolchain: pinned `rustc 1.98.0-nightly 2026-05-30`, Lean 4)  
**Execution environment:** Local WSL2 Ubuntu (`x86_64`), **ExecSeal Tier 1 (`linux_bwrap`)** enabled on all **8 / 8** verification units (`taint_reasons = []`, `0` `sorry`)

> [!IMPORTANT]
> **Verification Scope & TCB Caveats**
> - Every Anneal receipt in this report has `status = "selected_unit_verified"` (`[SCOPED]`): proofs cover the explicitly selected root functions, not whole-crate soundness.
> - **Profile v1** (`UnitTheorem`, pointer-free scalar MIR) and **experimental Profile v2** (`UnitTheoremV2`, references, raw pointers, structs, enums) both rely on Anneal's pinned MIR capture, Lean MIR operational semantics, and Lean kernel replay (`ndjson_comparator`).
> - **No Bevy bugs were fixed and no Bevy production code was modified.** Two Anneal units verify **completely unmodified Bevy source files directly** (`entity_hash`, `memory_size`); six units use minimal, line-for-line faithful Rust extractions under `anneal-proofs/` where Anneal does not yet model a specific wrapper type, atomic wrapper, or std intrinsic (every extraction delta is documented below). Failing `#[cfg(test)]` regression tests (and Miri UB tests) for every discovered bug are added on branch `ssbr-fv` (see Section 7).
> - **Three companion static findings** discovered while auditing neighboring unsafe/parsing code are listed in a **strictly separate section** and are explicitly **not** claimed as Anneal-mechanized proofs.
> - All bugs reported below were checked against Bevy comments, tests, and open GitHub issues on `bevyengine/bevy`; known/documented issues were discarded.

---

## 1. Master Summary

### 1.1 Kernel-Replayed Anneal Verification Units (8 / 8 Untainted)

| Unit | Bevy Target | Outcome | Profile | Source Mode | Kernel Root | Decls | Axioms | Receipt |
| :--- | :--- | :--- | :---: | :--- | :--- | ---: | :--- | :--- |
| [`entity_hash`](entity_hash/) | [`crates/bevy_ecs/src/entity/hash.rs`](../crates/bevy_ecs/src/entity/hash.rs) | **VERIFIED CORRECT** (full bijection on $2^{64}$ inputs) | v1 | **Unmodified** | `UnitTheorem` | 3,958 | `Quot.sound`, `propext` | [`receipt.json`](entity_hash/receipt.json) |
| [`change_detection_tick`](change_detection_tick/) | [`crates/bevy_ecs/src/change_detection/tick.rs`](../crates/bevy_ecs/src/change_detection/tick.rs) | **VERIFIED CORRECT** (6 wraparound & zero-false-negative invariants) | v1 | Minimal extraction | `UnitTheorem` | 4,397 | `Classical.choice`, `Quot.sound`, `propext` | [`receipt.json`](change_detection_tick/receipt.json) |
| [`memory_size`](memory_size/) | [`crates/bevy_utils/src/memory_size.rs`](../crates/bevy_utils/src/memory_size.rs) | **VERIFIED CORRECT** (roundtrip + exact $1024^u$ maximality & monotonicity) | v2 | **Unmodified** | `UnitTheoremV2` | 5,721 | `Quot.sound`, `propext` | [`receipt.json`](memory_size/receipt.json) |
| [`remote_allocator_chunks`](remote_allocator_chunks/) | [`crates/bevy_ecs/src/entity/remote_allocator.rs:246-281`](../crates/bevy_ecs/src/entity/remote_allocator.rs#L246-L281) | **VERIFIED CORRECT** (unsafe chunk bounds + exact bijection on all $2^{32}$ indices) | v2 | Verbatim extraction | `UnitTheoremV2` | 6,164 | `Classical.choice`, `Quot.sound`, `propext` | [`receipt.json`](remote_allocator_chunks/receipt.json) |
| [`thin_array_ptr`](thin_array_ptr/) | [`crates/bevy_ecs/src/storage/thin_array_ptr.rs:298-300`](../crates/bevy_ecs/src/storage/thin_array_ptr.rs#L298-L300) | **BUG 1 PROVED (UB)**: `last_element` immediate UB on len 0 | v2 | Minimal extraction | `UnitTheoremV2` | 4,058 | `propext` | [`receipt.json`](thin_array_ptr/receipt.json) |
| [`entity_sparse_set_index`](entity_sparse_set_index/) | [`crates/bevy_ecs/src/entity/mod.rs:226-236`](../crates/bevy_ecs/src/entity/mod.rs#L226-L236) | **BUG 2 PROVED (Universal)**: `SparseSetIndex` 100% broken on all $2^{32}-1$ entities | v1 | Minimal extraction | `UnitTheorem` | 4,674 | `Classical.choice`, `Quot.sound`, `propext` | [`receipt.json`](entity_sparse_set_index/receipt.json) |
| [`bevy_math_rects`](bevy_math_rects/) | [`crates/bevy_math/src/rects/urect.rs`](../crates/bevy_math/src/rects/urect.rs), [`irect.rs`](../crates/bevy_math/src/rects/irect.rs) | **BUGS 3–6 PROVED** (4 distinct doc/contract violations + UB-freedom) | v2 | Minimal 1D extraction | `UnitTheoremV2` | 6,279 | `Quot.sound`, `propext` | [`receipt.json`](bevy_math_rects/receipt.json) |
| [`remote_allocator_state`](remote_allocator_state/) | [`crates/bevy_ecs/src/entity/remote_allocator.rs:455-507,786-796`](../crates/bevy_ecs/src/entity/remote_allocator.rs#L455-L507) | **BUGS 7–8 PROVED (Safe-Rust UB + Duplicate Entity)**: `EntityAllocator::alloc_many` underflow UB/deadlock + wraparound duplicate `Entity` | v2 | Minimal extraction | `UnitTheoremV2` | 6,089 | `Classical.choice`, `Quot.sound`, `propext` | [`receipt.json`](remote_allocator_state/receipt.json) |

### 1.2 Bug Triage & Age Priority Table (Sorted by Severity & Recency as of 2026-12-11)

| Priority | Bug | Crate | Proof Method | Severity | Introduced Commit | Date | Age | Introducing PR / Commit Title |
| :---: | :--- | :--- | :--- | :--- | :--- | :---: | :--- | :--- |
| **P0** | **Static S1** (`BlobArray::swap_remove_*` unwind double-free) | `bevy_ecs` | Static + **Miri UB** | **Critical (Safe-Rust UB)** | `159e67d74` | 2026-12-09 | **2 days** | *Simplify Column::swap_remove_unchecked (#25629)* |
| **P0** | **Bug 7** (`EntityAllocator::alloc_many` underflow null-deref + deadlock) | `bevy_ecs` | **Anneal (v2)** + **Miri UB** | **Critical (Safe-Rust UB)** | `1bd6400e5` | 2026-01-22 | ~10.5 mos | *Remote entity reservation v9 (#18670)* |
| **P1** | **Bug 8** (`EntityAllocator::alloc_many` wraparound duplicate `Entity`) | `bevy_ecs` | **Anneal (v2)** | **High (Safe-Rust Soundness/Integrity)** | `1bd6400e5` | 2026-01-22 | ~10.5 mos | *Remote entity reservation v9 (#18670)* |
| **P1** | **Bug 1** (`ThinArrayPtr::last_element(0)` eager `ptr::add(usize::MAX)`) | `bevy_ecs` | **Anneal (v2)** + **Miri UB** | **High (Unsafe UB)** | `9bda913e3` | 2024-09-16 | ~2 yrs 3 mos | *Remove redundent information and optimize dynamic allocations in `Table` (#12929)* |
| **P1** | **Static S2** (`ThinArrayPtr::drop` ZST `dealloc(dangling, 0)`) | `bevy_ecs` | Static + **Miri UB** | **High (Unsafe UB)** | `9bda913e3` | 2024-09-16 | ~2 yrs 3 mos | *Remove redundent information and optimize dynamic allocations in `Table` (#12929)* |
| **P1** | **Bug 2** (`EntityIndex`/`Entity` `SparseSetIndex` 100% broken) | `bevy_ecs` | **Anneal (v1)** | **High (Universal Logic Bug / Panic)** | `0b4858726` | 2025-05-07 | ~1 yr 7 mos | *Make `entity::index` non max (#18704)* |
| **P2** | **Bug 3** (`URect::inflate(i32::MIN)` negation overflow/wrap) | `bevy_math` | **Anneal (v2)** | **Medium (Panic / Wrong Geometry)** | `942766c48` | 2023-06-13 | ~3 yrs 6 mos | *Add integer equivalents for `Rect` (#7984)* |
| **P2** | **Bug 4** (`URect`/`IRect::inflate` degenerate point breaks `union`) | `bevy_math` | **Anneal (v2)** | **Medium (Doc Violation / Corrupt Union)** | `942766c48` | 2023-06-13 | ~3 yrs 6 mos | *Add integer equivalents for `Rect` (#7984)* |
| **P2** | **Bug 5** (`IRect::from_center_size(-1)` skips panic in release) | `bevy_math` | **Anneal (v2)** | **Medium (`# Panics` Contract Violation)** | `942766c48` | 2023-06-13 | ~3 yrs 6 mos | *Add integer equivalents for `Rect` (#7984)* |
| **P2** | **Bug 6** (`IRect::center` neg-odd rounds up + coord overflow) | `bevy_math` | **Anneal (v2)** | **Medium (Rounding + Overflow)** | `942766c48` | 2023-06-13 | ~3 yrs 6 mos | *Add integer equivalents for `Rect` (#7984)* |
| **P3** | **Static S3** (`Srgba::from_hex` / `hex` accepts leading `'+'`) | `bevy_color` | Static | **Low (Parsing Bug)** | `bc2ddce43` | 2024-02-25 | ~2 yrs 9.5 mos | *Simplified `bevy_color` `Srgba` hex string parsing (#12082)* |

---

## 2. Unreported Bugs Formally Proved / Refuted in Anneal

### Bug 1: Immediate Undefined Behavior in `ThinArrayPtr::last_element` on Empty Arrays

- **Location:** [`crates/bevy_ecs/src/storage/thin_array_ptr.rs:298-300`](../crates/bevy_ecs/src/storage/thin_array_ptr.rs#L298-L300)
- **Introduced:** `9bda913e36dcc80e3aff675badcf23dc81a64c6e` (2024-09-16, PR #12929 — ~2 years 3 months old)
- **Proof unit:** [`anneal-proofs/thin_array_ptr/`](thin_array_ptr/) ([`last_element_probe.rs`](thin_array_ptr/last_element_probe.rs), [`Spec.lean`](thin_array_ptr/Spec.lean), [`Proof.lean`](thin_array_ptr/Proof.lean), [`receipt.json`](thin_array_ptr/receipt.json))
- **Inferred intent:** The doc comment immediately above `last_element` specifies that it returns the last element, or `None` when `current_len == 0`:
  ```rust
  unsafe fn last_element(&mut self, current_len: usize) -> Option<*mut T> {
      (current_len != 0).then_some(self.data.as_ptr().add(current_len - 1))
  }
  ```
- **Root cause:** `bool::then_some(expr)` evaluates its argument **eagerly** (unlike `bool::then(|| expr)`). When `current_len == 0`:
  1. In debug builds, `current_len - 1` panics with integer underflow before `then_some` is even called.
  2. In release builds (the semantics modeled by Anneal), `current_len - 1` wraps to `usize::MAX`, and `ptr::add(usize::MAX)` triggers **immediate Undefined Behavior** even though the boolean receiver is `false`. This is also unconditionally hit on termination of `ThinArrayPtr::clear_elements` / `ThinArrayPtr::drop` for any `T` with `needs_drop::<T>()`.
- **Extraction delta (minimal):** Because Anneal Profile v2 refuses `NonNull<T>` struct fields and does not model `bool::then_some`, [`last_element_probe.rs`](thin_array_ptr/last_element_probe.rs) extracts `NonNull<u8>::as_ptr()` to `data: *mut u8` and preserves the exact eager evaluation order.
- **What Anneal proved (`Spec.lastElementUbWitness`):**
  - `queryZeroLen` (`current_len = 0`, valid 4-byte live allocation `allocId = 1`) satisfies `ValidEntryArgsV2`.
  - Proved `ReachesResultV2 (entryProgForBody program 0) queryZeroLen (.fault .undefined)` and `¬ WellFormedV2 (entryProgForBody program 0) queryZeroLen`.
  - Contrast witness `queryOneLen` (`current_len = 1`) satisfies `WellFormedV2` and returns `Some(validPtr)` cleanly.

---

### Bug 2: `impl SparseSetIndex for EntityIndex` (and `Entity`) Is 100% Broken Across All $2^{32} - 1$ Valid Entities

- **Location:** [`crates/bevy_ecs/src/entity/mod.rs:151-236`](../crates/bevy_ecs/src/entity/mod.rs#L151-L236) (`EntityIndex`), transitively breaking `impl SparseSetIndex for Entity` at [`crates/bevy_ecs/src/entity/mod.rs:763-773`](../crates/bevy_ecs/src/entity/mod.rs#L763-L773) and `SparseArray<EntityIndex, V>::iter()` at [`crates/bevy_ecs/src/storage/sparse_set.rs:143-149`](../crates/bevy_ecs/src/storage/sparse_set.rs#L143-L149)
- **Introduced:** `0b4858726c75c80d7aee66c8cd44d7970be3867d` (2025-05-07, PR #18704 — ~1 year 7 months old; later renamed `EntityRow` → `EntityIndex` in `279a8678d` on 2025-11-03)
- **Proof unit:** [`anneal-proofs/entity_sparse_set_index/`](entity_sparse_set_index/) ([`subject.rs`](entity_sparse_set_index/subject.rs), [`Spec.lean`](entity_sparse_set_index/Spec.lean), [`Proof.lean`](entity_sparse_set_index/Proof.lean), [`receipt.json`](entity_sparse_set_index/receipt.json))
- **Root cause:** `EntityIndex(NonMaxU32)` stores its niche-optimized inner value as **bitwise-inverted** `index ^ u32::MAX`. `sparse_set_index` returns the un-inverted logical `self.index()`, while `get_sparse_set_index` calls `EntityIndex::from_bits(value as u32)` without inverting:
  - Entity index `0` panics (`NonZero::new(0) == None`).
  - Every other valid entity index `1 <= x < u32::MAX` silently corrupts to `!x != x` (e.g., `EntityIndex(1)` → `EntityIndex(4294967294)`).
- **What Anneal proved (`Spec.sparseSetIndexAlwaysBroken`):**
  - Full `WellFormed` across all $2^{32}$ `u32` inputs; `roundtrip_try(0) == u64::MAX` (panic); and `∀ x : BitVec 32, 1 ≤ x.toNat → x.toNat < 2^32 - 1 → roundtrip_try(x) = (~~~x).toNat ∧ (~~~x) ≠ x`. Literally **0 out of $2^{32} - 1$** valid `EntityIndex` values round-trip correctly.

---

### Bugs 3–6: Four Unreported Bugs in `bevy_math` Integer Rectangles (`URect` & `IRect`)

- **Locations:** [`crates/bevy_math/src/rects/urect.rs`](../crates/bevy_math/src/rects/urect.rs) and [`crates/bevy_math/src/rects/irect.rs`](../crates/bevy_math/src/rects/irect.rs)
- **Introduced:** `942766c485d132087e26c244b99bc6e2a7f2c4a5` (2023-06-13, PR #7984 — ~3 years 6 months old; `inset` later renamed `inflate` in `f9da5eecf` on 2024-05-21)
- **Proof unit:** [`anneal-proofs/bevy_math_rects/`](bevy_math_rects/) ([`subject.rs`](bevy_math_rects/subject.rs), [`Spec.lean`](bevy_math_rects/Spec.lean), [`Proof.lean`](bevy_math_rects/Proof.lean), [`receipt.json`](bevy_math_rects/receipt.json))
- **Bug 3 (`URect::inflate(i32::MIN)`):** `self.min.saturating_add_signed(IVec2::splat(-expansion))` panics in debug and wraps `-i32::MIN == i32::MIN` in release; Anneal proved `[u32::MAX - 10, u32::MAX].inflate(i32::MIN)` returns non-empty `[2147483637, 2147483647]` instead of `URect::EMPTY`.
- **Bug 4 (`URect::inflate` & `IRect::inflate` `EMPTY` contract):** Despite docs promising `URect::EMPTY` / `IRect::EMPTY` when shrinking past zero width, both return a degenerate point `(min, min)`, which silently expands subsequent `union([10, 20], (4, 4))` to `[4, 20]`.
- **Bug 5 (`IRect::from_center_size` release `# Panics`):** Only `debug_assert!` checks `size >= 0`; `from_center_half_size` checks `assert!(size / 2 >= 0)`. Since `-1 / 2 == 0`, `size = -1` silently succeeds in release mode without panicking.
- **Bug 6 (`IRect::center`):** `(self.max + self.min) / 2` truncates toward zero instead of down (`[-2, -1]` → `-1` instead of `-2`) and overflows `i32` on large coordinates (`[i32::MAX - 2, i32::MAX]` → `-2`, outside the rectangle).

---

### Bugs 7–8: Two Critical Safe-Rust Bugs in `bevy_ecs` `EntityAllocator::alloc_many`

- **Location:** [`crates/bevy_ecs/src/entity/remote_allocator.rs:455-507, 786-796`](../crates/bevy_ecs/src/entity/remote_allocator.rs#L455-L507)
- **Introduced:** `1bd6400e51c45237d8dcb9815e41a1b1de222633` (2026-01-22, *"Remote entity reservation v9 (#18670)"* — ~10.5 months old)
- **Proof unit:** [`anneal-proofs/remote_allocator_state/`](remote_allocator_state/) ([`subject.rs`](remote_allocator_state/subject.rs), [`Spec.lean`](remote_allocator_state/Spec.lean), [`Proof.lean`](remote_allocator_state/Proof.lean), [`receipt.json`](remote_allocator_state/receipt.json))
- **Extraction delta (minimal):** `FreeCount` wraps `FreeCountState(u64)` in an `AtomicU64` (`fetch_sub`), and `FreshAllocator` wraps `u32` in an `AtomicU32` (`fetch_add`). [`subject.rs`](remote_allocator_state/subject.rs) extracts the exact single-threaded atomic arithmetic (`wrapping_sub`, `wrapping_add`, `checked_add`, `saturating_sub`, bitmasks) verbatim from `FreeCountState` and `FreshAllocator::alloc_many`.

#### Bug 7: 100% Safe-Rust Null-Pointer Dereference UB & Permanent `RemoteAllocator` Deadlock
- **Root cause:** `FreeCountState` packs a 33-bit biased length (`LENGTH_MASK = (1 << 33) - 1`, `LENGTH_ZERO = 1 << 32`), `DISABLING_BIT = 1 << 33`, and a 30-bit generation (`GENERATION_BIT = 1 << 34`) into a single `u64`. On every `EntityAllocator::alloc_many(num)`:
  1. `FreeCount::pop(num)` unconditionally executes `fetch_sub(num as u64 | GENERATION_BIT)` **before** `FreshAllocator::alloc_many` checks for entity-index overflow.
  2. If `alloc_many` panics (caught by `catch_unwind` or on another thread), the decremented `FreeCountState` is **never rolled back**.
  3. Calling `alloc_many(u32::MAX)` (caught panic) followed by `alloc_many(2)` (caught panic) subtracts `2^32 + 1` from `LENGTH_ZERO = 2^32`, borrowing across bit 32 into **bit 33 (`DISABLING_BIT`)** AND wrapping the 33-bit length field past `2^32`:
     - `is_disabled()` flips from `false` → `true` (permanently deadlocking any `RemoteAllocator::alloc()` spin loop).
     - `length()` wraps from `0` → **`u32::MAX` (`4294967295`)** even though **zero entities were ever freed** and zero chunks were ever allocated!
  4. The very next **100% safe** `allocator.alloc()` sees `length() == u32::MAX > 0`, takes the free-list fast path, and reads index `u32::MAX - 1` from uninitialized chunk 23 (`first == null`) in `Chunk::get` (`remote_allocator.rs:148`) — **immediate null-pointer dereference UB under Miri**.
- **What Anneal proved (`Spec.remoteAllocatorBugs`):**
  - Universal `WellFormedV2` across all 6 extracted state-transition functions.
  - Concrete witness trace: `s0 (0x1_0000_0000)` → `pop(u32::MAX)` → `s1 (0xFFFF_FFFC_0000_0001)` (`len = 0, disabled = false`) → `pop(2)` → `s2 (0xFFFF_FFF7_FFFF_FFFF)` with **`is_disabled(s2) == true` and `length(s2) == u32::MAX`**, while both calls satisfy `fresh_alloc_many_panics == true`.
  - **Universal threshold theorem:** For **EVERY** pair `n1, n2 : BitVec 32` with `n1.toNat + n2.toNat > 2^32`, two consecutive `pop`s from empty state `s0` ALWAYS flip `is_disabled = true` and produce a positive phantom `length > 0`.

#### Bug 8: 100% Safe-Rust Duplicate Live `Entity` Allocation
- **Root cause:** In `FreshAllocator::alloc_many(count)` (`remote_allocator.rs:786-796`), `let start_new = self.next_entity_index.fetch_add(count, Ordering::Relaxed);` wraps `next_entity_index` modulo $2^{32}$ **before** checking `start_new.checked_add(count)` and panicking.
- **Safe-Rust trigger & Anneal witness (`Spec.remoteAllocatorBugs`):**
  1. `let e0 = allocator.alloc();` allocates `Entity(0v0)` (`next_entity_index = 1`).
  2. `catch_unwind(|| allocator.alloc_many(u32::MAX))` wraps `next_entity_index` from `1` back to `(1 + u32::MAX) % 2^32 = 0` and then panics, while `FreeCountState` stays empty (`length = 0`, `is_disabled = false`).
  3. `let e1 = allocator.alloc();` returns **`Entity(0v0)` a second time (`e1 == e0`)** without `e0` ever being freed!

---

## 3. Companion Static Findings (Audit Findings — Not Mechanized in Anneal)

While inspecting `bevy_ecs::storage` and `bevy_color` for candidate Anneal targets, we found three additional unreported bugs that depend on unwinding, `GlobalAlloc` / ZST contracts, or `str::parse` (currently outside Anneal's MIR profile). They are reported here strictly as **static/manual findings**, not Anneal-proved theorems.

### Static Finding S1: Safe-Rust Double-Drop / Double-Free UB in `BlobArray::swap_remove_*` on Panic Unwind
- **Location:** [`crates/bevy_ecs/src/storage/blob_array.rs:517-572`](../crates/bevy_ecs/src/storage/blob_array.rs#L517-L572), reachable via [`Table::swap_remove_unchecked`](../crates/bevy_ecs/src/storage/table/mod.rs#L234-L268) and [`ComponentSparseSet::remove_and_drop`](../crates/bevy_ecs/src/storage/sparse_set.rs#L441-L462).
- **Introduced:** `159e67d741d04c7efb0f7229982630b495ec8004` (**2026-12-09**, *"Simplify Column::swap_remove_unchecked (#25629)"* — **only 2 days old!** Previously `swap_remove_and_drop_unchecked` called `swap_remove_unchecked` first and dropped the returned `OwningPtr` after moving the tail element).
- **Mechanism:** Both `swap_remove_unchecked` and `swap_remove_and_drop_unchecked_nonoverlapping` keep `self.drop = Some(drop)` while calling `drop(to_remove)` **before** moving the last element into the vacated slot or decrementing length. If `Drop::drop` panics on `World::despawn`, `World::drop` drops the already-dropped row a **second time — immediate double-free UB in 100% safe Rust**.

### Static Finding S2: ZST `GlobalAlloc::dealloc` UB in `ThinArrayPtr::drop`
- **Location:** [`crates/bevy_ecs/src/storage/thin_array_ptr.rs:322-331`](../crates/bevy_ecs/src/storage/thin_array_ptr.rs#L322-L331)
- **Introduced:** `9bda913e36dcc80e3aff675badcf23dc81a64c6e` (2024-09-16, PR #12929 — ~2 years 3 months old)
- **Mechanism:** `ThinArrayPtr::drop` checks only `current_capacity != 0` and omits `size_of::<T>() != 0`, calling `alloc::alloc::dealloc(NonNull::dangling(), zero_sized_layout)` — immediate UB per `GlobalAlloc::dealloc`.

### Static Finding S3: `Srgba::from_hex` / `Srgba::hex` Accepts Leading `'+'` Signs
- **Location:** [`crates/bevy_color/src/srgba.rs:158-209`](../crates/bevy_color/src/srgba.rs#L158-L209)
- **Introduced:** `bc2ddce432bb9f2eec351360b38b95571028f7eb` (2024-02-25, PR #12082 — ~2 years 9.5 months old; extracted as `const fn from_hex` in `be6785514` on 2026-12-08)
- **Mechanism:** Delegates directly to `u16`/`u32::from_str_radix`, accepting `"+FF"`, `"#+FF"`, `"+FFF"`, `"+FFFFF"` as `Ok(...)`.

---

## 4. Formally Verified Correct Code

### 4.1 `EntityHasher::{hash_for_64_bit, hash_for_32_bit}` (UNMODIFIED Bevy Source — Profile v1)
- **Target:** [`crates/bevy_ecs/src/entity/hash.rs`](../crates/bevy_ecs/src/entity/hash.rs) (verified **directly with zero edits**)
- **Proof unit:** [`anneal-proofs/entity_hash/`](entity_hash/) ([`Spec.lean`](entity_hash/Spec.lean), [`Proof.lean`](entity_hash/Proof.lean), [`receipt.json`](entity_hash/receipt.json))
- **Properties proved (`Spec.entityHashBijection`):** Universal `WellFormed`, low-32 / upper-32 preservation, and **full mathematical bijectivity (injectivity and surjectivity)** across all $2^{64}$ inputs via modular inverse `0x61c8_8647_0000_0001` mod $2^{64}$.

### 4.2 `Tick` & `SummaryTick` Change-Detection Arithmetic (Minimal Extraction — Profile v1)
- **Target:** [`crates/bevy_ecs/src/change_detection/tick.rs:57-224`](../crates/bevy_ecs/src/change_detection/tick.rs#L57-L224) & [`mod.rs:21-32`](../crates/bevy_ecs/src/change_detection/mod.rs#L21-L32)
- **Proof unit:** [`anneal-proofs/change_detection_tick/`](change_detection_tick/) ([`subject.rs`](change_detection_tick/subject.rs), [`Spec.lean`](change_detection_tick/Spec.lean), [`Proof.lean`](change_detection_tick/Proof.lean), [`receipt.json`](change_detection_tick/receipt.json))
- **Properties proved (`Spec.changeDetectionInvariants`):** Modular translation/wraparound invariance, unconditional conservatism, **zero-false-negative soundness** across all $2^{128}$ tick quadruples, `check_tick` age bounds, idempotence, and age monotonicity.

### 4.3 `MemorySize::{new, as_bytes, appropriate_unit}` (UNMODIFIED Bevy Source — Profile v2)
- **Target:** [`crates/bevy_utils/src/memory_size.rs`](../crates/bevy_utils/src/memory_size.rs) (verified **directly with zero edits**)
- **Proof unit:** [`anneal-proofs/memory_size/`](memory_size/) ([`Spec.lean`](memory_size/Spec.lean), [`Proof.lean`](memory_size/Proof.lean), [`receipt.json`](memory_size/receipt.json))
- **Properties proved (`Spec.memorySizeSpec`):** Universal `WellFormedV2`, roundtrip `as_bytes(&MemorySize::new(n)) == n`, exact $1024^u$ maximality, and monotonicity across all $2^{64}$ `usize` values.

### 4.4 `FreeBuffer::{capacity_of_chunk, index_info}` Chunk-Addressing Safety & Bijection (`bevy_ecs` — Profile v2)
- **Target:** [`crates/bevy_ecs/src/entity/remote_allocator.rs:246-281`](../crates/bevy_ecs/src/entity/remote_allocator.rs#L246-L281)
- **Proof unit:** [`anneal-proofs/remote_allocator_chunks/`](remote_allocator_chunks/) ([`subject.rs`](remote_allocator_chunks/subject.rs), [`Spec.lean`](remote_allocator_chunks/Spec.lean), [`Proof.lean`](remote_allocator_chunks/Proof.lean), [`receipt.json`](remote_allocator_chunks/receipt.json))
- **Extraction delta:** Verbatim copy of the two `const fn`s (`capacity_of_chunk` and `index_info`) and constants `NUM_CHUNKS = 24`, `NUM_SKIPPED = 8` into a standalone `#![no_std]` unit.
- **Why this matters for `bevy_ecs`:** Both `FreeBuffer::index_in_chunk` (`unsafe { self.0.get_unchecked(chunk_index as usize) }` at `:288`) and `Chunk::{get, set}` (`unsafe { &*head.add(index_in_chunk as usize) }` at `:148, :202`) rely on the comment `// SAFETY: The index_info is correct.`.
- **Properties proved (`Spec.remoteAllocatorChunksCorrect`) across all $2^{32}$ `full_index : u32` values:**
  1. Universal `WellFormedV2` (totality and UB-freedom) for both `capacity_of_chunk` and `index_info`.
  2. **Exact chunk capacities:** `capacity_of_chunk(0) == 512` and `capacity_of_chunk(c) == 2^(c + 8)` for all `1 ≤ c < 24`.
  3. **Unsafe bounds safety:** For every `i : u32`, `index_info(i) = (c, off, cap)` satisfies **`c < 24`** (array-bounds safety), **`off < cap`** (chunk pointer-offset safety), `cap = chunkCap c > 0`, and exact partition address `chunkBase c + off = i`.
  4. **Full injectivity (no slot aliasing):** Distinct `i, j : u32` never map to the same `(chunk_index, index_in_chunk, chunk_capacity)`.
  5. **Full surjectivity (exact bijection):** Every `(c, off)` with `c < 24` and `off < chunkCap c` is hit by a unique `i : u32`.

---

## 5. Zero-Dependency Crate Probes & Anneal Coverage / Friction Notes

We also probed Bevy's zero-dependency crates directly before expanding to self-contained modules inside larger crates:

- **`crates/bevy_ptr` (`rust-version = "1.100.0"`):** Blocked at `rustc` compilation by `E0658: use of unstable library feature drop_guard` because Anneal's pinned compiler is `rustc 1.98.0-nightly (2026-05-30)`, predating `core::mem::DropGuard` stabilization.
- **`crates/bevy_fuzzy`:** Fails capture on default `panic=unwind` and hits Profile v2's fail-closed type boundary (`unsupported type: core::slice::Iter<'{erased}, char>`) under `panic=abort`.
- **`crates/bevy_annotations`:** Data-only reflection attribute structs with no non-trivial integer/pointer logic beyond `f64` getters.

---

## 6. Receipt Digests & Reproducibility

All **8 / 8** receipts were generated with **ExecSeal Tier 1 (`linux_bwrap`)**, `taint_reasons = []`, `0` `sorry`, and shared model manifest SHA-256 `543beb42b392d67ced06287980df24793006cfa4fc851e118706df2fc02379ab`:

| Unit | `specificationManifestSha256` | `captureSha256` | `requestSha256` |
| :--- | :--- | :--- | :--- |
| `entity_hash` | `267bd1be8149a9a50c3309e5f36648e881656e121f30a7932f739f7b5bb6f0e8` | `0d29cc09d0560b0cb3a79a9ccc6a8663a7e9d0c0d17646268335fb7b1bc3d505` | `e89a8c702e24e25801932b0efd1905b58fa9ba5339c2b978046db24732ce05a5` |
| `change_detection_tick` | `dbc474fd6e2b7b19b52794345639106428e0d84240b6cfbaaf42bb79d89c9bde` | `af3c87e0bf84c3244eb7d6f6a2b78c107eb6acadc9647140a6293a815b3f4d23` | `e51a00c38d18e3b8604d1ff2db89d1743417c66cd20217391cbb37fb749b3e78` |
| `memory_size` | `b3a2a1ec51b7a65a87b40aa8719bbe642728ebb422ad585083da23ee4af323d4` | `57591367a4a74bd7b8c97852455aaa9437be7b181da4bd0a9b8fce60cb81bac2` | `a93659d69db1cd526ed2572c9f24c8b3629dbc550da153d0a1b3558b3c2d67a9` |
| `remote_allocator_chunks` | `018736c74bea762c2b9acbdd26114ba960aea3d88e8b5f54e8bdedb970402f97` | `a226e55fbd54d6dce9f0e75fb36521fc5c5ea69007d3a4c25ff9647d07928666` | `a4d4f34e3a7312bff2d122799c33bb580043597bb6993b97472840dde2ca687a` |
| `thin_array_ptr` | `6ce1b06f2e9d774f8da9af7ce5456f0c456518f9c78d6b3abf01bd4140101011` | `70f1f49d59e0fd5af4d527edefa1d90e63cbe7d7aa8f94eb8a6f54eb6cab28b0` | `6eff1b4be8f953d5a267142c18f007682a8f7a7a4b1843bab5c44c8f37676e99` |
| `entity_sparse_set_index` | `03d9747dfb41e8a3d8cb7abe553bf852fdaa4e34820aedef947e9000d64d6ab7` | `d22720d7f0482dc45b735b1ad010735617aac7e38edac0077a3999ebf76fd68f` | `d31e8ceb5b47c1aee86a970218094cd0417b342b6ab8a1aea158e745dd73d3b2` |
| `bevy_math_rects` | `dc2260be7ca1ccebefe3451d77962ae27a2e20830b3ed40cb4fb0e9e1f51a5d6` | `48601eb5dfd291d3ea25fce51dbf7af24fdceedde7fa525a68d051ce0848d231` | `00c4928cc6518bd787c367bd1a1cc1b563a59c80310285e736f588eda9142ec4` |
| `remote_allocator_state` | `4d5d46067761658651ad9572a327f90d9e8450725b41afe0f08eff5caeea44b5` | `de5321618b356bda7edd56a441282d587d42739f866a139bb097d6da0f8c6c3a` | `79c4f85cd55395e65639f187574d53c1fa6c8927de02b1511bf6072a74281315` |

To re-verify all 8 units locally in WSL2:

```bash
for unit in entity_hash change_detection_tick memory_size remote_allocator_chunks thin_array_ptr entity_sparse_set_index bevy_math_rects remote_allocator_state; do
  /home/ssbr/.local/bin/anneal-verify \
    --request "anneal-proofs/${unit}/request.json" \
    --receipt-out "anneal-proofs/${unit}/receipt.json"
done
```

---

## 7. Regression & Miri UB Test Cases (Branch `ssbr-fv`)

All **16 failing regression tests** live in the existing `#[cfg(test)] mod tests` blocks of the affected Bevy modules, with doc comments detailing how each bug was found and the exact introducing commit, date, and age. Every UB test (6 tests across 4 UB bugs) was confirmed to fail with an explicit **Miri Undefined Behavior** diagnostic under stock `cargo +nightly miri test`:

| Bug | Introduced | Test Case | File | How to Run | Observed Failure |
| :--- | :---: | :--- | :--- | :--- | :--- |
| **Static S1 (UB, safe Rust)** | `159e67d74` (2026-12-09) | `swap_remove_unwind_double_drop_table_ub` | [`blob_array.rs`](../crates/bevy_ecs/src/storage/blob_array.rs) | `cargo +nightly miri test -p bevy_ecs --lib storage::blob_array::tests::swap_remove_unwind_double_drop_table_ub` | **Miri UB:** `dangling reference (use-after-free)` during `World::drop` → `Table::drop` → `BlobArray::clear` |
| **Static S1 (UB, safe Rust)** | `159e67d74` (2026-12-09) | `swap_remove_unwind_double_drop_sparse_set_ub` | [`blob_array.rs`](../crates/bevy_ecs/src/storage/blob_array.rs) | `cargo +nightly miri test -p bevy_ecs --lib storage::blob_array::tests::swap_remove_unwind_double_drop_sparse_set_ub` | **Miri UB:** `dangling reference (use-after-free)` during `World::drop` → `ComponentSparseSet::drop` → `BlobArray::clear` |
| **Bug 7 (UB, safe Rust)** | `1bd6400e5` (2026-01-22) | `entity_allocator_alloc_many_underflow_null_deref_ub` | [`entity/mod.rs`](../crates/bevy_ecs/src/entity/mod.rs) | `cargo +nightly miri test -p bevy_ecs --lib entity::tests::entity_allocator_alloc_many_underflow_null_deref_ub` | **Miri UB:** `in-bounds pointer arithmetic failed: attempting to offset pointer by 17179869168 bytes, but got null pointer` at `remote_allocator.rs:148` (`Chunk::get`) |
| **Bug 8 (safe Rust)** | `1bd6400e5` (2026-01-22) | `entity_allocator_alloc_many_wraparound_duplicate_entity` | [`entity/mod.rs`](../crates/bevy_ecs/src/entity/mod.rs) | `cargo +nightly test -p bevy_ecs --lib entity::tests::entity_allocator_alloc_many_wraparound_duplicate_entity` | `assertion left != right failed: EntityAllocator returned duplicate live entity 0v0` |
| **Bug 1 (UB)** | `9bda913e3` (2024-09-16) | `last_element_zero_len_ub` | [`thin_array_ptr.rs`](../crates/bevy_ecs/src/storage/thin_array_ptr.rs) | `cargo +nightly miri test --release -p bevy_ecs --lib storage::thin_array_ptr::tests::last_element_zero_len_ub` | **Miri UB:** `overflowing pointer arithmetic: the total offset in bytes does not fit in an isize` |
| **Bug 1 (UB, public API)** | `9bda913e3` (2024-09-16) | `clear_elements_triggers_last_element_zero_len_ub` | [`thin_array_ptr.rs`](../crates/bevy_ecs/src/storage/thin_array_ptr.rs) | `cargo +nightly miri test --release -p bevy_ecs --lib storage::thin_array_ptr::tests::clear_elements_triggers_last_element_zero_len_ub` | **Miri UB:** `overflowing pointer arithmetic` via `drop` → `clear_elements` → `last_element(0)` |
| **Static S2 (UB)** | `9bda913e3` (2024-09-16) | `drop_zst_with_nonzero_capacity_ub` | [`thin_array_ptr.rs`](../crates/bevy_ecs/src/storage/thin_array_ptr.rs) | `cargo +nightly miri test -p bevy_ecs --lib storage::thin_array_ptr::tests::drop_zst_with_nonzero_capacity_ub` | **Miri UB:** `pointer not dereferenceable: ... got 0x1[noalloc] which is a dangling pointer` |
| **Bug 2** | `0b4858726` (2025-05-07) | `entity_index_sparse_set_index_roundtrip` | [`entity/mod.rs`](../crates/bevy_ecs/src/entity/mod.rs) | `cargo +nightly test -p bevy_ecs --lib entity::tests::entity_index_sparse_set_index_roundtrip` | `left: EntityIndex(4294967294), right: EntityIndex(1)` |
| **Bug 2** | `0b4858726` (2025-05-07) | `entity_index_zero_sparse_set_index_roundtrip` | [`entity/mod.rs`](../crates/bevy_ecs/src/entity/mod.rs) | `cargo +nightly test -p bevy_ecs --lib entity::tests::entity_index_zero_sparse_set_index_roundtrip` | Panics: `Attempted to initialize invalid bits as an entity index` |
| **Bug 3** | `942766c48` (2023-06-13) | `rect_inflate_i32_min_returns_empty` | [`urect.rs`](../crates/bevy_math/src/rects/urect.rs) | `cargo test --release -p bevy_math --lib rects::urect::tests::rect_inflate_i32_min_returns_empty` | Debug panic; release: `URect { min: (2147483637, 2147483637), max: (2147483647, 2147483647) } != URect::EMPTY` |
| **Bug 4** | `942766c48` (2023-06-13) | `rect_inflate_negative_returns_empty` | [`urect.rs`](../crates/bevy_math/src/rects/urect.rs) | `cargo test -p bevy_math --lib rects::urect::tests::rect_inflate_negative_returns_empty` | `URect { min: (4, 4), max: (4, 4) } != URect::EMPTY` |
| **Bug 4** | `942766c48` (2023-06-13) | `rect_inflate_negative_returns_empty` | [`irect.rs`](../crates/bevy_math/src/rects/irect.rs) | `cargo test -p bevy_math --lib rects::irect::tests::rect_inflate_negative_returns_empty` | `IRect { min: (4, 4), max: (4, 4) } != IRect::EMPTY` |
| **Bug 5** | `942766c48` (2023-06-13) | `rect_from_center_size_negative_one_panics` | [`irect.rs`](../crates/bevy_math/src/rects/irect.rs) | `cargo test --release -p bevy_math --lib rects::irect::tests::rect_from_center_size_negative_one_panics` | Fails in `--release`: `test did not panic as expected` |
| **Bug 6** | `942766c48` (2023-06-13) | `rect_center_negative_odd_rounds_down` | [`irect.rs`](../crates/bevy_math/src/rects/irect.rs) | `cargo test -p bevy_math --lib rects::irect::tests::rect_center_negative_odd_rounds_down` | `left: IVec2(-1, -1), right: IVec2(-2, -2)` |
| **Bug 6** | `942766c48` (2023-06-13) | `rect_center_large_coords_no_overflow` | [`irect.rs`](../crates/bevy_math/src/rects/irect.rs) | `cargo test --release -p bevy_math --lib rects::irect::tests::rect_center_large_coords_no_overflow` | Debug overflow panic; release: `left: IVec2(-2, -2), right: IVec2(2147483646, 2147483646)` |
| **Static S3** | `bc2ddce43` (2024-02-25) | `hex_color_rejects_leading_plus` | [`srgba.rs`](../crates/bevy_color/src/srgba.rs) | `cargo +nightly test -p bevy_color --lib srgba::tests::hex_color_rejects_leading_plus` | `expected Parse error for "+FF", got Ok(Srgba { red: 0.0, green: 1.0, blue: 1.0, alpha: 1.0 })` |
