# Bevy Formal Verification Report (Google Anneal)

**Target repository:** `bevyengine/bevy` (`main` @ `a9abe93e5`; no Bevy production code modified — only `#[cfg(test)]` regression tests added on branch `ssbr-fv`)  
**Verifier:** Google Anneal (`cargo-anneal 0.2.0-alpha.18`, omnibus toolchain: pinned `rustc 1.98.0-nightly 2026-05-30`, Lean 4)  
**Execution environment:** Local WSL2 Ubuntu (`x86_64`), **ExecSeal Tier 1 (`linux_bwrap`)** enabled on all 6 verification units (`taint_reasons = []`, `0` `sorry`)

> [!IMPORTANT]
> **Verification Scope & TCB Caveats**
> - Every Anneal receipt in this report has `status = "selected_unit_verified"` (`[SCOPED]`): proofs cover the explicitly selected root functions, not whole-crate soundness.
> - **Profile v1** (`UnitTheorem`, pointer-free scalar MIR) and **experimental Profile v2** (`UnitTheoremV2`, references, raw pointers, structs, enums) both rely on Anneal's pinned MIR capture, Lean MIR operational semantics, and Lean kernel replay (`ndjson_comparator`).
> - **No Bevy bugs were fixed and no Bevy production code was modified.** Two Anneal units verify **completely unmodified Bevy source files directly** (`entity_hash`, `memory_size`); four units use minimal, line-for-line faithful Rust extractions under `anneal-proofs/` where Anneal does not yet model a specific wrapper type or std intrinsic (every extraction delta is documented below). Failing `#[cfg(test)]` regression tests (and Miri UB tests) for every discovered bug are added on branch `ssbr-fv` (see Section 7).
> - **Three companion static findings** discovered while auditing neighboring unsafe/parsing code are listed in a **strictly separate section** and are explicitly **not** claimed as Anneal-mechanized proofs.
> - All bugs reported below were checked against Bevy comments, tests, and open GitHub issues on `bevyengine/bevy`; known/documented issues were discarded.

---

## 1. Master Summary

### 1.1 Kernel-Replayed Anneal Verification Units (6 / 6 Untainted)

| Unit | Bevy Target | Outcome | Profile | Source Mode | Kernel Root | Decls | Axioms | Receipt |
| :--- | :--- | :--- | :---: | :--- | :--- | ---: | :--- | :--- |
| [`entity_hash`](entity_hash/) | [`crates/bevy_ecs/src/entity/hash.rs`](../crates/bevy_ecs/src/entity/hash.rs) | **VERIFIED CORRECT** (full bijection on $2^{64}$ inputs) | v1 | **Unmodified** | `UnitTheorem` | 3,958 | `Quot.sound`, `propext` | [`receipt.json`](entity_hash/receipt.json) |
| [`change_detection_tick`](change_detection_tick/) | [`crates/bevy_ecs/src/change_detection/tick.rs`](../crates/bevy_ecs/src/change_detection/tick.rs) | **VERIFIED CORRECT** (6 wraparound & zero-false-negative invariants) | v1 | Minimal extraction | `UnitTheorem` | 4,397 | `Classical.choice`, `Quot.sound`, `propext` | [`receipt.json`](change_detection_tick/receipt.json) |
| [`memory_size`](memory_size/) | [`crates/bevy_utils/src/memory_size.rs`](../crates/bevy_utils/src/memory_size.rs) | **VERIFIED CORRECT** (roundtrip + exact $1024^u$ maximality & monotonicity) | v2 | **Unmodified** | `UnitTheoremV2` | 5,721 | `Quot.sound`, `propext` | [`receipt.json`](memory_size/receipt.json) |
| [`thin_array_ptr`](thin_array_ptr/) | [`crates/bevy_ecs/src/storage/thin_array_ptr.rs:298-300`](../crates/bevy_ecs/src/storage/thin_array_ptr.rs#L298-L300) | **BUG 1 PROVED (UB)**: `last_element` immediate UB on len 0 | v2 | Minimal extraction | `UnitTheoremV2` | 4,058 | `propext` | [`receipt.json`](thin_array_ptr/receipt.json) |
| [`entity_sparse_set_index`](entity_sparse_set_index/) | [`crates/bevy_ecs/src/entity/mod.rs:226-236`](../crates/bevy_ecs/src/entity/mod.rs#L226-L236) | **BUG 2 PROVED (Universal)**: `SparseSetIndex` 100% broken on all $2^{32}-1$ entities | v1 | Minimal extraction | `UnitTheorem` | 4,674 | `Classical.choice`, `Quot.sound`, `propext` | [`receipt.json`](entity_sparse_set_index/receipt.json) |
| [`bevy_math_rects`](bevy_math_rects/) | [`crates/bevy_math/src/rects/urect.rs`](../crates/bevy_math/src/rects/urect.rs), [`irect.rs`](../crates/bevy_math/src/rects/irect.rs) | **BUGS 3–6 PROVED** (4 distinct doc/contract violations + UB-freedom) | v2 | Minimal 1D extraction | `UnitTheoremV2` | 6,279 | `Quot.sound`, `propext` | [`receipt.json`](bevy_math_rects/receipt.json) |

### 1.2 Companion Static Findings (Manual Audit — Not Mechanized in Anneal)

| # | Bevy Target | Severity | Summary |
| :-: | :--- | :--- | :--- |
| **S1** | [`crates/bevy_ecs/src/storage/blob_array.rs:517-572`](../crates/bevy_ecs/src/storage/blob_array.rs#L517-L572) | **Critical (Safe-Rust UB)** | `BlobArray::swap_remove_unchecked` & `swap_remove_and_drop_unchecked_nonoverlapping` cause **double-drop / double-free UB** on unwind, reachable in 5 lines of 100% safe Rust via `World::despawn`. |
| **S2** | [`crates/bevy_ecs/src/storage/thin_array_ptr.rs:322-331`](../crates/bevy_ecs/src/storage/thin_array_ptr.rs#L322-L331) | **High (Unsafe UB)** | `ThinArrayPtr::drop` lacks `if size_of::<T>() != 0`, calling `GlobalAlloc::dealloc` with a zero-sized `Layout` and `NonNull::dangling()` on any ZST with `current_capacity != 0`. |
| **S3** | [`crates/bevy_color/src/srgba.rs:158-209`](../crates/bevy_color/src/srgba.rs#L158-L209) | **Low (Parsing Bug)** | `Srgba::from_hex` / `Srgba::hex` accepts leading `'+'` (`"+FF"` → `Ok(rgb_u8(0, 255, 255))`, `"#+FF"` → `Ok(...)`) via `u16`/`u32::from_str_radix`. |

---

## 2. Unreported Bugs Formally Proved / Refuted in Anneal

### Bug 1: Immediate Undefined Behavior in `ThinArrayPtr::last_element` on Empty Arrays

- **Location:** [`crates/bevy_ecs/src/storage/thin_array_ptr.rs:298-300`](../crates/bevy_ecs/src/storage/thin_array_ptr.rs#L298-L300) (introduced in commit `9bda913e3` / PR #12929)
- **Proof unit:** [`anneal-proofs/thin_array_ptr/`](thin_array_ptr/) ([`last_element_probe.rs`](thin_array_ptr/last_element_probe.rs), [`Spec.lean`](thin_array_ptr/Spec.lean), [`Proof.lean`](thin_array_ptr/Proof.lean), [`receipt.json`](thin_array_ptr/receipt.json))
- **Inferred intent:** The doc comment immediately above `last_element` specifies that it returns the last element, or `None` when `current_len == 0`:
  ```rust
  pub unsafe fn last_element(&self, current_len: usize) -> Option<&T> {
      (current_len != 0).then_some(unsafe { self.as_slice(current_len).get_unchecked(current_len - 1) })
  }
  ```
- **Root cause:** `bool::then_some(expr)` evaluates its argument **eagerly** (unlike `bool::then(|| expr)`). When `current_len == 0`:
  1. In debug builds, `current_len - 1` panics with integer underflow before `then_some` is even called.
  2. In release builds (the semantics modeled by Anneal), `current_len - 1` wraps to `usize::MAX`, and `get_unchecked(usize::MAX)` executes `ptr::add(usize::MAX)` (in-bounds GEP with signed offset `-1`), triggering **immediate Undefined Behavior** even though the boolean receiver is `false`.
- **Extraction delta (minimal):** Because Anneal Profile v2 refuses `NonNull<T>` struct fields and does not model `bool::then_some`, [`last_element_probe.rs`](thin_array_ptr/last_element_probe.rs) extracts `NonNull<u8>::as_ptr()` to `data: *mut u8` and preserves the exact eager evaluation order (`let elem = unsafe { data.add(current_len.wrapping_sub(1)) }; if current_len != 0 { Some(elem) } else { None }`).
- **What Anneal proved (`Spec.lastElementUbWitness`):**
  - `queryZeroLen` (`current_len = 0`, valid 4-byte live allocation `allocId = 1`) satisfies `ValidEntryArgsV2`.
  - Proved `ReachesResultV2 (entryProgForBody program 0) queryZeroLen (.fault .undefined)` and `¬ WellFormedV2 (entryProgForBody program 0) queryZeroLen`.
  - Contrast witness `queryOneLen` (`current_len = 1`) satisfies `WellFormedV2` and returns `Some(validPtr)` cleanly.

---

### Bug 2: `impl SparseSetIndex for EntityIndex` (and `Entity`) Is 100% Broken Across All $2^{32} - 1$ Valid Entities

- **Location:** [`crates/bevy_ecs/src/entity/mod.rs:151-236`](../crates/bevy_ecs/src/entity/mod.rs#L151-L236) (`EntityIndex`), transitively breaking `impl SparseSetIndex for Entity` at [`crates/bevy_ecs/src/entity/mod.rs:763-773`](../crates/bevy_ecs/src/entity/mod.rs#L763-L773) and `SparseArray<EntityIndex, V>::iter()` at [`crates/bevy_ecs/src/storage/sparse_set.rs:143-149`](../crates/bevy_ecs/src/storage/sparse_set.rs#L143-L149) (introduced in commit `0b4858726` / PR #18704)
- **Proof unit:** [`anneal-proofs/entity_sparse_set_index/`](entity_sparse_set_index/) ([`subject.rs`](entity_sparse_set_index/subject.rs), [`Spec.lean`](entity_sparse_set_index/Spec.lean), [`Proof.lean`](entity_sparse_set_index/Proof.lean), [`receipt.json`](entity_sparse_set_index/receipt.json))
- **Inferred intent:** `SparseSetIndex` defines a lossless bijection between index type `I` and `usize`: `I::get_sparse_set_index(x.sparse_set_index()) == x`, relied on whenever `SparseArray` / `SparseSet` reconstructs keys from dense/sparse array positions (e.g., `SparseArray::iter()`).
- **Root cause:** `EntityIndex(NonMaxU32)` stores its niche-optimized inner value as **bitwise-inverted** `index ^ u32::MAX` (so `index == 0` is stored as `0xFFFF_FFFF` and `u32::MAX` is forbidden as `0`). However:
  - `EntityIndex::sparse_set_index(&self)` returns the **logical** index `self.index() as usize` (un-inverted).
  - `EntityIndex::get_sparse_set_index(value: usize)` calls `EntityIndex::from_bits(value as u32)` — which constructs `NonMaxU32` directly from **raw inverted bits** without inverting!
  - Consequently:
    - For entity index `0`: `from_bits(0)` calls `NonZero::<u32>::new(0)` → `None` → **panics** (`unwrap()`).
    - For every other valid entity index `1 <= x < u32::MAX`: `from_bits(x)` stores raw `x`, whose `.index()` reads back `x ^ u32::MAX` (`!x`), **silently corrupting every single entity index** (e.g. `EntityIndex(1)` round-trips to `EntityIndex(4294967294)`).
- **Extraction delta (minimal):** [`subject.rs`](entity_sparse_set_index/subject.rs) translates `NonMaxU32` into its exact `u32` XOR representation (`index ^ u32::MAX`, returning `u64::MAX` sentinel on the `None`/panic path of `NonZero::new(0)`).
- **What Anneal proved (`Spec.sparseSetIndexAlwaysBroken`):**
  - Full `WellFormed` across all $2^{32}$ `u32` inputs.
  - `roundtrip_try(0) == u64::MAX` (always panics on entity index 0).
  - **Universal refutation:** `∀ x : BitVec 32, 1 ≤ x.toNat → x.toNat < 2^32 - 1 → roundtrip_try(x) = (~~~x).toNat ∧ (~~~x) ≠ x`. Literally **0 out of $2^{32} - 1$** valid `EntityIndex` values round-trip correctly.

---

### Bugs 3–6: Four Unreported Bugs in `bevy_math` Integer Rectangles (`URect` & `IRect`)

- **Locations:** [`crates/bevy_math/src/rects/urect.rs`](../crates/bevy_math/src/rects/urect.rs) and [`crates/bevy_math/src/rects/irect.rs`](../crates/bevy_math/src/rects/irect.rs)
- **Proof unit:** [`anneal-proofs/bevy_math_rects/`](bevy_math_rects/) ([`subject.rs`](bevy_math_rects/subject.rs), [`Spec.lean`](bevy_math_rects/Spec.lean), [`Proof.lean`](bevy_math_rects/Proof.lean), [`receipt.json`](bevy_math_rects/receipt.json))
- **Extraction delta (minimal):** `URect` and `IRect` operate identically and independently on `x` and `y` coordinates via `glam::{UVec2, IVec2}`. [`subject.rs`](bevy_math_rects/subject.rs) faithfully extracts the 1D componentwise operations (`(u32, u32)` / `(i32, i32)`) and lowers `u32::saturating_add_signed` and `assert!` condition evaluation into Profile v2 MIR.

#### Bug 3: `URect::inflate(i32::MIN)` Overflow / Wraparound Produces a Non-Empty Shifted Rectangle
- **Location:** [`crates/bevy_math/src/rects/urect.rs:333-348`](../crates/bevy_math/src/rects/urect.rs#L333-L348)
- **Inferred intent:** Negative `expansion` shrinks the rectangle; shrinking past zero width must yield an empty rectangle (`URect::EMPTY`).
- **Root cause:** Line 339 computes `self.min.saturating_add_signed(IVec2::splat(-expansion))`. Negating `i32::MIN` overflows in debug builds (panic) and wraps to `-i32::MIN == i32::MIN` in release builds, shifting `min` **downward** by `2^31` instead of clamping upward toward `u32::MAX`.
- **Anneal witness (`qUrectInflateMin`):** For `[u32::MAX - 10, u32::MAX]` with `expansion = i32::MIN`, Anneal proves the release MIR returns `(2147483637, 2147483647)` — a **non-empty rectangle of width 10** shifted by $2^{31}$, instead of `URect::EMPTY` (`(u32::MAX, 0)`).

#### Bug 4: `URect::inflate` & `IRect::inflate` Violate Documented `EMPTY` Contract, Corrupting `union`
- **Locations:** [`crates/bevy_math/src/rects/urect.rs:316, 346`](../crates/bevy_math/src/rects/urect.rs#L316) and [`crates/bevy_math/src/rects/irect.rs:319, 343`](../crates/bevy_math/src/rects/irect.rs#L319)
- **Inferred intent:** Both docstrings explicitly promise: *"If the rectangle shrinks to a negative size, `URect::EMPTY` / `IRect::EMPTY` is returned."* `URect::EMPTY` is `{ min: u32::MAX, max: 0 }`, which is the identity element for `URect::union` (`min = min.min(other.min)`, `max = max.max(other.max)`).
- **Root cause:** When `min >= max` after shrinking, the code returns `Self { min, max: min }` (a degenerate point `(4, 4)` at an arbitrary coordinate) rather than `Self::EMPTY` (`(u32::MAX, 0)` / `(i32::MAX, i32::MIN)`).
- **Anneal witnesses (`qUrectInflateCollapse`, `qUrectUnionWithCollapsed`, `qUrectUnionWithRealEmpty`, `qIrectInflateCollapse`):**
  - `urect_inflate_1d(4, 6, -2)` returns `(4, 4)` (and `irect_inflate_1d(4, 6, -2)` returns `(4, 4)`), not `EMPTY`.
  - Taking `union([10, 20], (4, 4))` yields `[4, 20]` (silently expanding the union to include `[4, 10)`!), whereas `union([10, 20], URect::EMPTY)` yields `[10, 20]`.

#### Bug 5: `IRect::from_center_size` Silently Accepts `size = -1` in Release Mode, Violating `# Panics`
- **Location:** [`crates/bevy_math/src/rects/irect.rs:90-107`](../crates/bevy_math/src/rects/irect.rs#L90-L107)
- **Inferred intent:** `# Panics` docstring states: *"Panics if any of the components of the size is negative."*
- **Root cause:** Line 101 computes `let half_size = size / 2;` first, then checks `assert!(half_size.cmpge(IVec2::ZERO).all())` (only a `debug_assert!` exists on `size` via `from_center_half_size` or none at all in release). For `size = -1`, truncating integer division gives `-1 / 2 == 0 >= 0`, so the runtime `assert!` passes silently!
- **Anneal witnesses (`qIrectFromCenterNeg1`, `qIrectFromCenterNeg2`):** Proved `irect_from_center_size_passes_assert_1d(-1) == true` (does not panic), contrasting with `irect_from_center_size_passes_assert_1d(-2) == false` (panics as documented).

#### Bug 6: `IRect::center` Rounds Negative Odd Sums Upward & Overflows Outside the Rectangle
- **Location:** [`crates/bevy_math/src/rects/irect.rs:213-225`](../crates/bevy_math/src/rects/irect.rs#L213-L225)
- **Inferred intent:** Docstring states *"The center of the rectangle... rounded down if the size is odd"* (and naturally `r.contains(r.center())` for any non-empty rect).
- **Root cause:** Line 224 computes `(self.max + self.min) / 2`.
  1. Rust integer division `/` truncates **toward zero**, not toward $-\infty$. For `[-2, -1]`, `(-1 + -2) / 2 = -3 / 2 = -1`, rounding **up** instead of down to `-2`.
  2. `self.max + self.min` overflows `i32` whenever `min + max > i32::MAX` (or `< i32::MIN`): in debug mode it panics; in release mode it wraps to a negative value completely outside the rectangle.
- **Anneal witnesses (`qIrectCenterNegOdd`, `qIrectCenterOverflow`):**
  - `irect_center_1d(-2, -1) == -1` (documented floor is `-2`).
  - `irect_center_1d(i32::MAX - 2, i32::MAX) == -2` (outside `[2147483645, 2147483647]`).
- **Bonus proof:** Anneal also verified universal UB-freedom (`WellFormedV2`) across all valid inputs of all 5 extracted functions in `bevy_math_rects`.

---

## 3. Companion Static Findings (Audit Findings — Not Mechanized in Anneal)

While inspecting `bevy_ecs::storage` and `bevy_color` for candidate Anneal targets, we found three additional unreported bugs that depend on unwinding, `GlobalAlloc` / ZST contracts, or `str::parse` (currently outside Anneal's MIR profile). They are reported here strictly as **static/manual findings**, not Anneal-proved theorems.

### Static Finding S1: Safe-Rust Double-Drop / Double-Free UB in `BlobArray::swap_remove_*` on Panic Unwind
- **Location:** [`crates/bevy_ecs/src/storage/blob_array.rs:517-572`](../crates/bevy_ecs/src/storage/blob_array.rs#L517-L572), reachable via [`Table::swap_remove_unchecked`](../crates/bevy_ecs/src/storage/table/mod.rs#L234-L268) and [`ComponentSparseSet::remove_and_drop`](../crates/bevy_ecs/src/storage/sparse_set.rs#L441-L462).
- **Mechanism:** Unlike `BlobArray::replace_unchecked` (`:429-454`), `clear`, and `drop_last_element` — all of which carefully clear `self.drop = None` (or use a drop guard) before invoking `drop(ptr)` — both `swap_remove_unchecked` and `swap_remove_and_drop_unchecked_nonoverlapping` keep `self.drop = Some(drop)` while calling `drop(to_remove)` **before** moving the last element into the vacated slot.
- **Safe-Rust trigger:** Spawn two entities carrying a component whose `Drop` implementation owns heap memory (e.g., `Box<u32>`) and panics on drop. Despawn the first entity inside `catch_unwind` (or let the panic unwind through `World::drop`): `drop(row 0)` frees the `Box` and panics before `copy_nonoverlapping` overwrites row 0 and before the table length is decremented. When `World` drops during unwinding, `BlobArray::clear` calls `drop(row 0)` a **second time — immediate double-free UB in 5 lines of 100% safe Rust**.

### Static Finding S2: ZST `GlobalAlloc::dealloc` UB in `ThinArrayPtr::drop`
- **Location:** [`crates/bevy_ecs/src/storage/thin_array_ptr.rs:322-331`](../crates/bevy_ecs/src/storage/thin_array_ptr.rs#L322-L331) (commits `9bda913e3` / `d70595b66`)
- **Mechanism:** `ThinArrayPtr::alloc` (`:66`) and `ThinArrayPtr::realloc` (`:90`) guard allocations with `size_of::<T>() != 0` (storing `NonNull::dangling()` for ZSTs), just like `BlobArray::drop`. However, `ThinArrayPtr::drop` checks only `current_capacity != 0` and omits `size_of::<T>() != 0`, calling `alloc::alloc::dealloc(self.data.as_ptr().cast(), layout)` with a zero-sized `Layout` and an unallocated dangling pointer — immediate UB per `GlobalAlloc::dealloc`'s safety contract.

### Static Finding S3: `Srgba::from_hex` / `Srgba::hex` Accepts Leading `'+'` Signs
- **Location:** [`crates/bevy_color/src/srgba.rs:158-209`](../crates/bevy_color/src/srgba.rs#L158-L209)
- **Mechanism:** After stripping an optional `'#'` and checking byte length (3, 4, 6, or 8), `from_hex` delegates directly to `u16::from_str_radix` / `u32::from_str_radix`, which permit a leading `'+'` sign. Consequently, `Srgba::from_hex("+FF")` and `"#+FF"` succeed as `Srgba::rgb_u8(0, 255, 255)`, `"+FFF"` succeeds as `rgba_u8(0, 255, 255, 255)`, and `"+FFFFF"` succeeds as `rgb_u8(15, 255, 255)` instead of returning `Err(HexColorError::Parse(_))`.

---

## 4. Formally Verified Correct Code

### 4.1 `EntityHasher::{hash_for_64_bit, hash_for_32_bit}` (UNMODIFIED Bevy Source — Profile v1)
- **Target:** [`crates/bevy_ecs/src/entity/hash.rs`](../crates/bevy_ecs/src/entity/hash.rs) (verified **directly with zero edits**)
- **Proof unit:** [`anneal-proofs/entity_hash/`](entity_hash/) ([`Spec.lean`](entity_hash/Spec.lean), [`Proof.lean`](entity_hash/Proof.lean), [`receipt.json`](entity_hash/receipt.json))
- **Properties proved (`Spec.entityHashBijection`):**
  1. Universal `WellFormed` (totality and UB-freedom) across all $2^{64}$ `u64` inputs for both `hash_for_64_bit` and `hash_for_32_bit`.
  2. **Low-32 pass-through** of `hash_for_64_bit` (preserves low 32 bits unchanged) and **upper-32 preservation** of `hash_for_32_bit`.
  3. **Full mathematical bijectivity (injectivity and surjectivity)** of both hash functions on `u64`, proved via the exact modular inverse `0x61c8_8647_0000_0001` mod $2^{64}$ and involution of the 32-bit H2 XOR mix.

### 4.2 `Tick` & `SummaryTick` Change-Detection Arithmetic (Minimal Extraction — Profile v1)
- **Target:** [`crates/bevy_ecs/src/change_detection/tick.rs:57-224`](../crates/bevy_ecs/src/change_detection/tick.rs#L57-L224) & [`mod.rs:21-32`](../crates/bevy_ecs/src/change_detection/mod.rs#L21-L32) (`CHECK_TICK_THRESHOLD`, `MAX_CHANGE_AGE`, `MAX_SUMMARY_AGE`)
- **Proof unit:** [`anneal-proofs/change_detection_tick/`](change_detection_tick/) ([`subject.rs`](change_detection_tick/subject.rs), [`Spec.lean`](change_detection_tick/Spec.lean), [`Proof.lean`](change_detection_tick/Proof.lean), [`receipt.json`](change_detection_tick/receipt.json))
- **Extraction delta:** Transparent `#[repr(transparent)]` newtypes `Tick(u32)` / `SummaryTick(u32)` unwrapped to scalar `u32` parameters for Profile v1.
- **Properties proved (`Spec.changeDetectionInvariants`) across all $2^{128}$ tick quadruples:**
  1. Exact modular translation / wraparound invariance of `Tick::is_newer_than` for all `(c, last_run, this_run, δ)`.
  2. Exact modular translation / wraparound invariance of `SummaryTick::may_have_changed` for all `(s, last_run, this_run, δ)`.
  3. Unconditional conservatism of `SummaryTick::conservative(this_run)` across all `(last_run, this_run)` (including `u32::MAX` wraparound and empty windows).
  4. **Zero-false-negative soundness:** whenever `age(s) >= 2^31 ∨ age(s) <= age(c)`, `Tick::is_newer_than(c, last_run, this_run) = true → SummaryTick::may_have_changed(s, last_run, this_run) = true`.
  5. `Tick::check_tick` bounds relative age `≤ MAX_CHANGE_AGE` and is idempotent.
  6. `AtomicSummaryTick::check_tick` bounds relative age `≤ MAX_SUMMARY_AGE`, is idempotent, and never increases the age of any past summary tick (`age(s) < 2^31 → age(s') ≤ age(s)`).

### 4.3 `MemorySize::{new, as_bytes, appropriate_unit}` (UNMODIFIED Bevy Source — Profile v2)
- **Target:** [`crates/bevy_utils/src/memory_size.rs`](../crates/bevy_utils/src/memory_size.rs) (verified **directly with zero edits**)
- **Proof unit:** [`anneal-proofs/memory_size/`](memory_size/) ([`Spec.lean`](memory_size/Spec.lean), [`Proof.lean`](memory_size/Proof.lean), [`receipt.json`](memory_size/receipt.json))
- **Properties proved (`Spec.memorySizeSpec`) across all $2^{64}$ `usize` values and all valid caller memory:**
  1. Universal `WellFormedV2` across all valid `&MemorySize` references and all $2^{64}$ `usize` values.
  2. `MemorySize::new(n)` faithfully constructs `MemorySize(n)` without UB or divergence.
  3. `MemorySize::as_bytes(&MemorySize(n))` recovers `n` verbatim without mutating caller allocations.
  4. `MemorySize::appropriate_unit(&MemorySize(n))` satisfies the exact power-of-1024 maximality contract (`u ≤ 4`, `u > 0 → 1024^u ≤ n`, `u < 4 → n < 1024^(u+1)`) and is monotone across all $2^{64}$ inputs.

---

## 5. Zero-Dependency Crate Probes & Anneal Coverage / Friction Notes

We also probed Bevy's zero-dependency crates directly before expanding to self-contained modules inside larger crates:

- **`crates/bevy_ptr` (`rust-version = "1.100.0"`):** Blocked at `rustc` compilation by `E0658: use of unstable library feature drop_guard` because Anneal's pinned compiler is `rustc 1.98.0-nightly (2026-05-30)`, predating `core::mem::DropGuard` stabilization. (Also requires including `README.md` in `source_files` for `#![doc = include_str!("../README.md")]`.)
- **`crates/bevy_fuzzy`:** Fails capture on default `panic=unwind` (unwind cleanup blocks + std types). Re-probing `Haystack::align` with `"panic": "abort"` eliminates unwind blocks and immediately hits Profile v2's fail-closed type boundary: `unsupported type: core::slice::Iter<'{erased}, char>`.
- **`crates/bevy_annotations`:** Data-only reflection attribute structs (`ValueRange`, `Step`, `Unit`, `Tooltip`, `DisplayName`, `ReadOnly`, `SerializedAs`) with no non-trivial integer/pointer logic beyond `f64` getters.

### Practical Anneal Engineering Observations
1. **Workspace Cargo manifests:** Anneal refuses workspace manifests containing `[workspace.lints]` or `[profile.*]` fail-closed; standalone `request.json` files targeting individual source files worked cleanly without touching `Cargo.toml`.
2. **Profile v2 capture boundaries encountered:** `NonNull<T>` struct fields, `core::slice::Iter`, `bool::then_some`, `u32::saturating_add_signed`, and `assert!` (which lowers to `TerminatorKind.unsupported`) are rejected fail-closed.
3. **Profile v2 `deref + field` symbolic execution:** `symExecTreeV2` does not yet handle `ProjectionElem.deref` followed by `.field`; stepping through `evalStepV2` + `readDerefProjectedV2` (as in [`memory_size/Proof.lean`](memory_size/Proof.lean)) verifies unmodified `&Struct` methods cleanly.
4. **Lean audit & kernel-replay engineering tips:**
   - Importing `Anneal.MirSymExec.SymTree` triggered a kernel audit failure (`sysroot-named constant List.foldr.eq_def in proof_full differs from clean sysroot definition`); building a tiny local `MySymTree` + `forceSymProg` (from `Anneal.MirSymExecCall`) passed cleanly.
   - On large multi-branch Profile v2 proofs (`memory_size`), importing broad umbrella modules (`Anneal.MirSymExec.V2`, `Anneal.MirWp`) hit `excessive memory consumption detected at 'interpreter'` during `[6/6]` kernel replay; pruning imports to exact leaf modules (`MirWp.Core`, `MirWp.Scalars`, `MirWp.V2Memory.Refs`, `MirWp.V2StepShield`, `MirWp.LeBytesBridge`, `MirTotal.Ops`, reducing 83 → 58 modules) and factoring per-block stepping lemmas resolved it cleanly.

---

## 6. Receipt Digests & Reproducibility

All 6 receipts were generated with **ExecSeal Tier 1 (`linux_bwrap`)**, `taint_reasons = []`, and shared model manifest SHA-256 `543beb42b392d67ced06287980df24793006cfa4fc851e118706df2fc02379ab`:

| Unit | `specificationManifestSha256` | `captureSha256` | `requestSha256` |
| :--- | :--- | :--- | :--- |
| `entity_hash` | `267bd1be8149a9a50c3309e5f36648e881656e121f30a7932f739f7b5bb6f0e8` | `0d29cc09d0560b0cb3a79a9ccc6a8663a7e9d0c0d17646268335fb7b1bc3d505` | `e89a8c702e24e25801932b0efd1905b58fa9ba5339c2b978046db24732ce05a5` |
| `change_detection_tick` | `dbc474fd6e2b7b19b52794345639106428e0d84240b6cfbaaf42bb79d89c9bde` | `af3c87e0bf84c3244eb7d6f6a2b78c107eb6acadc9647140a6293a815b3f4d23` | `e51a00c38d18e3b8604d1ff2db89d1743417c66cd20217391cbb37fb749b3e78` |
| `memory_size` | `b3a2a1ec51b7a65a87b40aa8719bbe642728ebb422ad585083da23ee4af323d4` | `57591367a4a74bd7b8c97852455aaa9437be7b181da4bd0a9b8fce60cb81bac2` | `a93659d69db1cd526ed2572c9f24c8b3629dbc550da153d0a1b3558b3c2d67a9` |
| `thin_array_ptr` | `6ce1b06f2e9d774f8da9af7ce5456f0c456518f9c78d6b3abf01bd4140101011` | `70f1f49d59e0fd5af4d527edefa1d90e63cbe7d7aa8f94eb8a6f54eb6cab28b0` | `6eff1b4be8f953d5a267142c18f007682a8f7a7a4b1843bab5c44c8f37676e99` |
| `entity_sparse_set_index` | `03d9747dfb41e8a3d8cb7abe553bf852fdaa4e34820aedef947e9000d64d6ab7` | `d22720d7f0482dc45b735b1ad010735617aac7e38edac0077a3999ebf76fd68f` | `d31e8ceb5b47c1aee86a970218094cd0417b342b6ab8a1aea158e745dd73d3b2` |
| `bevy_math_rects` | `dc2260be7ca1ccebefe3451d77962ae27a2e20830b3ed40cb4fb0e9e1f51a5d6` | `48601eb5dfd291d3ea25fce51dbf7af24fdceedde7fa525a68d051ce0848d231` | `00c4928cc6518bd787c367bd1a1cc1b563a59c80310285e736f588eda9142ec4` |

To re-verify any unit locally in WSL2:

```bash
for unit in entity_hash change_detection_tick memory_size thin_array_ptr entity_sparse_set_index bevy_math_rects; do
  /home/ssbr/.local/bin/anneal-verify \
    --request "anneal-proofs/${unit}/request.json" \
    --receipt-out "anneal-proofs/${unit}/receipt.json"
done
```

---

## 7. Regression & Miri UB Test Cases (Branch `ssbr-fv`)

All 14 failing regression tests live in the existing `#[cfg(test)] mod tests` blocks of the affected Bevy modules, with doc comments detailing how each bug was found. Every UB test was confirmed to fail with an explicit **Miri Undefined Behavior** diagnostic under `cargo +nightly miri test`:

| Bug | Test Case | File | How to Run | Observed Failure |
| :--- | :--- | :--- | :--- | :--- |
| **Bug 1 (UB)** | `last_element_zero_len_ub` | [`thin_array_ptr.rs`](../crates/bevy_ecs/src/storage/thin_array_ptr.rs) | `cargo +nightly miri test --release -p bevy_ecs --lib storage::thin_array_ptr::tests::last_element_zero_len_ub` | **Miri UB:** `overflowing pointer arithmetic: the total offset in bytes does not fit in an isize` |
| **Bug 1 (UB, public API)** | `clear_elements_triggers_last_element_zero_len_ub` | [`thin_array_ptr.rs`](../crates/bevy_ecs/src/storage/thin_array_ptr.rs) | `cargo +nightly miri test --release -p bevy_ecs --lib storage::thin_array_ptr::tests::clear_elements_triggers_last_element_zero_len_ub` | **Miri UB:** `overflowing pointer arithmetic` via `drop` → `clear_elements` → `last_element(0)` |
| **Bug 2** | `entity_index_sparse_set_index_roundtrip` | [`entity/mod.rs`](../crates/bevy_ecs/src/entity/mod.rs) | `cargo +nightly test -p bevy_ecs --lib entity::tests::entity_index_sparse_set_index_roundtrip` | `left: EntityIndex(4294967294), right: EntityIndex(1)` |
| **Bug 2** | `entity_index_zero_sparse_set_index_roundtrip` | [`entity/mod.rs`](../crates/bevy_ecs/src/entity/mod.rs) | `cargo +nightly test -p bevy_ecs --lib entity::tests::entity_index_zero_sparse_set_index_roundtrip` | Panics: `Attempted to initialize invalid bits as an entity index` |
| **Bug 3** | `rect_inflate_i32_min_returns_empty` | [`urect.rs`](../crates/bevy_math/src/rects/urect.rs) | `cargo test --release -p bevy_math --lib rects::urect::tests::rect_inflate_i32_min_returns_empty` | Debug panic; release: `URect { min: (2147483637, 2147483637), max: (2147483647, 2147483647) } != URect::EMPTY` |
| **Bug 4** | `rect_inflate_negative_returns_empty` | [`urect.rs`](../crates/bevy_math/src/rects/urect.rs) | `cargo test -p bevy_math --lib rects::urect::tests::rect_inflate_negative_returns_empty` | `URect { min: (4, 4), max: (4, 4) } != URect::EMPTY` |
| **Bug 4** | `rect_inflate_negative_returns_empty` | [`irect.rs`](../crates/bevy_math/src/rects/irect.rs) | `cargo test -p bevy_math --lib rects::irect::tests::rect_inflate_negative_returns_empty` | `IRect { min: (4, 4), max: (4, 4) } != IRect::EMPTY` |
| **Bug 5** | `rect_from_center_size_negative_one_panics` | [`irect.rs`](../crates/bevy_math/src/rects/irect.rs) | `cargo test --release -p bevy_math --lib rects::irect::tests::rect_from_center_size_negative_one_panics` | Fails in `--release`: `test did not panic as expected` |
| **Bug 6** | `rect_center_negative_odd_rounds_down` | [`irect.rs`](../crates/bevy_math/src/rects/irect.rs) | `cargo test -p bevy_math --lib rects::irect::tests::rect_center_negative_odd_rounds_down` | `left: IVec2(-1, -1), right: IVec2(-2, -2)` |
| **Bug 6** | `rect_center_large_coords_no_overflow` | [`irect.rs`](../crates/bevy_math/src/rects/irect.rs) | `cargo test --release -p bevy_math --lib rects::irect::tests::rect_center_large_coords_no_overflow` | Debug overflow panic; release: `left: IVec2(-2, -2), right: IVec2(2147483646, 2147483646)` |
| **Static S1 (UB, safe Rust)** | `swap_remove_unwind_double_drop_table_ub` | [`blob_array.rs`](../crates/bevy_ecs/src/storage/blob_array.rs) | `cargo +nightly miri test -p bevy_ecs --lib storage::blob_array::tests::swap_remove_unwind_double_drop_table_ub` | **Miri UB:** `dangling reference (use-after-free)` during `World::drop` → `Table::drop` → `BlobArray::clear` |
| **Static S1 (UB, safe Rust)** | `swap_remove_unwind_double_drop_sparse_set_ub` | [`blob_array.rs`](../crates/bevy_ecs/src/storage/blob_array.rs) | `cargo +nightly miri test -p bevy_ecs --lib storage::blob_array::tests::swap_remove_unwind_double_drop_sparse_set_ub` | **Miri UB:** `dangling reference (use-after-free)` during `World::drop` → `ComponentSparseSet::drop` → `BlobArray::clear` |
| **Static S2 (UB)** | `drop_zst_with_nonzero_capacity_ub` | [`thin_array_ptr.rs`](../crates/bevy_ecs/src/storage/thin_array_ptr.rs) | `cargo +nightly miri test -p bevy_ecs --lib storage::thin_array_ptr::tests::drop_zst_with_nonzero_capacity_ub` | **Miri UB:** `pointer not dereferenceable: ... got 0x1[noalloc] which is a dangling pointer` |
| **Static S3** | `hex_color_rejects_leading_plus` | [`srgba.rs`](../crates/bevy_color/src/srgba.rs) | `cargo +nightly test -p bevy_color --lib srgba::tests::hex_color_rejects_leading_plus` | `expected Parse error for "+FF", got Ok(Srgba { red: 0.0, green: 1.0, blue: 1.0, alpha: 1.0 })` |
