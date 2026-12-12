# Bevy Formal Verification Plan (Google Anneal `main`)

## 1. Objective & Ground Rules

- **Goal:** Find subtle, unreported bugs in Bevy (`main` @ `a9abe93e5`) and identify code that can be cleanly, formally verified using Google's **Anneal** (`google/anneal` `main`).
- **Anneal config:** Build/use `google/anneal` `main` (ahead of crates.io); `--allow-unsandboxed-elaboration` is explicitly permitted.
- **Profiles:** Use both **Profile v1** (pointer-free scalar Rust) and **experimental Profile v2** (borrowed slices, arrays, raw pointers, `Vec`/`Box`, structs, payload enums), clearly recording the profile and receipt assumptions for every proof.
- **Scope:** Target both **zero-dependency crates** (`bevy_ptr`, `bevy_fuzzy`, `bevy_annotations`) and **self-contained modules/files** from larger crates (`bevy_ecs`, `bevy_math`, `bevy_utils`, `bevy_color`, `bevy_image`).
- **Minimality:** Only minor non-behavioral tweaks are allowed (no invasive refactoring). Keep proofs directly mappable to the original Bevy source.
- **Bug handling:** **Do NOT fix bugs.** Keep both passing proofs and failing proofs (with counterexamples/receipts) under `anneal-proofs/` in the repo, and summarize everything in `anneal-proofs/REPORT.md`. Discard any bug already described in comments/tests or with an open issue on `bevyengine/bevy`.

---

## 2. Local Windows Blocker (Why Resuming in a Linux Cloud Session)

Checked on Windows 11 Home (`Build 26300`):
- `IsAdmin: False` (non-elevated shell).
- `HKLM:\SOFTWARE\Microsoft\Windows\CurrentVersion\Lxss` does not exist; `wsl --version`, `wsl -l -v`, `wsl --install -d Ubuntu --no-launch`, and `wsl --install --no-distribution` all exit with code 1:
  > `The Windows Subsystem for Linux is not installed. You can install by running 'wsl.exe --install'.`
- Installing WSL2 requires Administrator elevation to enable Windows optional features (`VirtualMachinePlatform` / `Microsoft-Windows-Subsystem-Linux`) plus a system reboot. Neither `docker`, `podman`, `nix`, nor `lean` is installed on the Windows host.
- `google/anneal` `main` targets **`x86_64-unknown-linux-gnu` (glibc)**—its prebuilt omnibus toolchain (`anneal-toolchain-linux-x86_64.tar.zst`) and `trusted/rustc-capture` / `trusted/cargo-anneal` rely on Linux/Unix APIs.

---

## 3. Cloud Session Bootstrap Runbook (`x86_64` Linux, glibc)

### Step 3.1: Install Anneal `main`

Check whether Nix with flakes is available; if not, install `cargo-anneal` from `google/anneal` `main` and fetch the pinned toolchain archive.

**Option A — Nix flakes available (recommended by `google/anneal` `docs/README.md`):**
```bash
git clone --depth 1 https://github.com/google/anneal.git /tmp/anneal
cd /tmp/anneal
mkdir -p target
nix build .#omnibus-archive --max-jobs 1 --cores 2 --out-link target/omnibus-link
export XDG_CACHE_HOME="${HOME}/.cache/anneal"
mkdir -p "$XDG_CACHE_HOME"
cargo install --locked --path trusted/cargo-anneal
cargo anneal setup --local-archive /tmp/anneal/target/omnibus-link --clear-old < /dev/null
```

**Option B — No Nix (Cargo + GitHub release toolchain archive):**
```bash
git clone --depth 1 https://github.com/google/anneal.git /tmp/anneal
cd /tmp/anneal
cargo install --locked --path trusted/cargo-anneal
export XDG_CACHE_HOME="${HOME}/.cache/anneal"
mkdir -p "$XDG_CACHE_HOME"
cargo anneal setup --clear-old < /dev/null
# If `main` is ahead of the published toolchain tag, either pass `--local-archive`
# using the latest `anneal-toolchain-*.tar.zst` release from github.com/google/anneal/releases,
# or build the pinned rustc-capture + Lean v4.35.0 and pass `--capture`, `--sysroot`, `--lean`.
```

### Step 3.2: Read Bundled Anneal Skills Before Authoring Specs
```bash
cargo anneal --version
cargo anneal skill list
cargo anneal skill spec-authoring
cargo anneal skill proof-scaling
```

### Step 3.3: Critical Bevy Workspace Gotcha (`request.json` vs `--manifest-path`)
Per `google/anneal`'s `docs/alpha.md`, `cargo anneal verify --manifest-path` **fails closed** if the package or workspace `Cargo.toml` contains `[profile.*]` or `[workspace.lints]`—both of which Bevy's root `Cargo.toml` defines.

**Workaround (zero invasive changes):** Always drive verification via explicit **`request.json`** files inside `anneal-proofs/<unit>/request.json` pointing at Bevy's source root (`../../crates/<crate>/src` or a minimal thin wrapper file only when external crate types like `glam::IVec2` / `nonmax::NonMaxU32` must be decoupled) and pass:
```bash
cargo anneal verify \
  --request anneal-proofs/<unit>/request.json \
  --allow-unsandboxed-elaboration \
  --artifacts /tmp/anneal-artifacts/<unit> --overwrite-artifacts \
  --receipt-out anneal-proofs/<unit>/receipt.json
```
Keep `--artifacts` and `--olean-cache-dir` **outside** the `bevy-fv` checkout (Anneal refuses caches/artifact roots that collide with input directories).

---

## 4. Prioritized Verification Queue & Preliminary Bug Hypotheses

> Note: The bug hypotheses below come from static code inspection during Windows reconnaissance and have **not yet been machine-checked in Anneal**. Each was checked against `bevyengine/bevy` GitHub issues (`gh issue list`) with no open duplicate found as of 2026-12-11; re-check before finalizing the report.

### Tier 1 — Highest Bug Yield (Attempt Proof → Expect Formal Refutation / Counterexample)

1. **`EntityIndex::get_sparse_set_index` & `Entity::get_sparse_set_index`** (`crates/bevy_ecs/src/entity/mod.rs:226-236`, `763-773` — **Profile v1**):
   - **Suspected Bug (Round-trip violation & panic on index 0):** `sparse_set_index(&self)` returns `self.index() as usize` (logical uninverted `u32`), but `get_sparse_set_index(value)` calls `Self::from_bits(value as u32)`, which transmutes `NonZero<u32>` directly to `NonMaxU32` (expecting bitwise-inverted bits). Introduced in PR #18704 (`0b4858726c75`). Panics on `0` (e.g. `SparseArray::iter` on entity 0) and returns `!i` for all `i > 0`.
   - **Verification Strategy:** Pure scalar `u32` / `NonMaxU32` model. Attempt to prove `get_sparse_set_index(x.sparse_set_index()) == x` and panic-freedom for `0..u32::MAX` — proof fails cleanly with counterexample `x = 0` (panic) and `x = 1` (`4294967294 != 1`).

2. **`ThinArrayPtr::last_element` & `ThinArrayPtr::drop`** (`crates/bevy_ecs/src/storage/thin_array_ptr.rs:298-331` — **Profile v2**):
   - **Suspected Bug 2a (Guaranteed UB / underflow panic in `last_element`):** `(current_len != 0).then_some(self.data.as_ptr().add(current_len - 1))` eagerly evaluates `current_len - 1` and `.add(...)` even when `current_len == 0`. Every call to `clear_elements` / `drop` for any `T: Drop` hits `current_len == 0` (panics in debug; `ptr.add(usize::MAX)` UB in release). Currently hidden only because `Column` only uses `ThinArrayPtr` for `!Drop` ticks/locations.
   - **Suspected Bug 2b (ZST `dealloc` UB in `drop`):** `drop` omits `if size_of::<T>() != 0` before `alloc::alloc::dealloc` (unlike `alloc`, `dealloc`, and `BlobArray::drop`), passing `NonNull::dangling()` + zero-sized `Layout` to `dealloc`.
   - **Verification Strategy:** Verify `last_element` under Profile v2 (`--overflow-checks` and release): proof of UB-freedom / panic-freedom fails at `current_len = 0`. Check whether Profile v2 models `alloc::alloc::dealloc`; if not, verify `last_element` in Anneal and document `drop` alongside it.

3. **`URect::inflate`, `IRect::inflate`, `IRect::from_center_size`, `IRect::center`, `URect::center`** (`crates/bevy_math/src/rects/urect.rs:220-348`, `irect.rs:103-345` — **Profile v1 / v2**):
   - **Suspected Bug 3a (`URect::inflate(i32::MIN)` overflow/wrap):** `-expansion` panics in debug and wraps to `i32::MIN` in release, shifting `min` leftward instead of shrinking (e.g. `[u32::MAX - 10, u32::MAX]` becomes non-empty `[2147483637, 2147483647]`).
   - **Suspected Bug 3b (Doc/contract bug in `URect::inflate` & `IRect::inflate`):** Docs state *"If this would result in zero [or negative] width or height, `URect::EMPTY` / `IRect::EMPTY` is returned instead"*, but code collapses `r.min = r.min.min(r.max)`, returning a degenerate point/segment that corrupts `.union(...)` (unlike `EMPTY`, which is the identity of `union`).
   - **Suspected Bug 3c (`IRect::from_center_size` release-mode `# Panics` violation):** Uses `debug_assert!(size >= 0)` then `size / 2` before `assert!(half_size >= 0)`; in release mode, `size = (-1, -1)` gives `half_size = (0, 0)` and does NOT panic.
   - **Suspected Bug 3d (`IRect::center` / `URect::center`):** `(min + max) / 2` overflows on valid large rects, and `i32` division rounds toward zero instead of rounding down as documented (`min = -2, max = -1` gives `-1`, not `-2`).
   - **Verification Strategy:** Standalone/thin-wrapper `IVec2`/`UVec2` scalar definitions mirroring `glam`, verifying original `irect.rs`/`urect.rs` logic directly in Profile v1/v2.

4. **`Tick`, `SummaryTick`, `AtomicSummaryTick` non-atomic core** (`crates/bevy_ecs/src/change_detection/tick.rs:57-223`, `mod.rs:21-32` — **Profile v1 / v2**):
   - **Suspected Edge Case (`update_clamped`):** If `tick` is ahead of `this_run` (e.g. concurrent system tick `this_run + 1`), `this_run.relative_to(tick)` wraps to `u32::MAX` and clamps to `MAX_SUMMARY_AGE`, turning a *future* tick into an *ancient* tick. Audit all callers of `update_clamped` to determine whether this is reachable or an undocumented precondition.
   - **Verification Strategy:** Pure `u32` wrapping arithmetic. Prove full soundness (no false negatives) of `SummaryTick::may_have_changed` vs `Tick::is_newer_than` under documented age bounds, and characterize the exact precondition failure if `tick` is ahead of `this_run`.

### Tier 2 — Clean Full Formal Verification Targets (Zero-Dep Crates & Self-Contained Modules)

5. **`EntityHasher::hash_for_64_bit` & `hash_for_32_bit`** (`crates/bevy_ecs/src/entity/hash.rs:39-84` — **Profile v1, zero code changes**):
   - Prove bijectivity on `u64` (exact modular inverse of `UPPER_PHI = 0x9e37_79b9_0000_0001`; involution of `hash ^ ((hash >> 25) & 0xFE00_0000)`) and low-32 pass-through in 64-bit hash.

6. **`Tick::is_newer_than`, `Tick::check_tick`, `SummaryTick::conservative`, `SummaryTick::may_have_changed`** (`crates/bevy_ecs/src/change_detection/tick.rs:57-121` — **Profile v1 / v2**):
   - Prove wraparound invariance, idempotence of `check_tick`, unconditional conservatism of `SummaryTick::conservative`, and zero-false-negative soundness of `may_have_changed` w.r.t. `is_newer_than`.

7. **`EntityGeneration`** (`crates/bevy_ecs/src/entity/mod.rs:264-347` — **Profile v1**):
   - Prove `to_bits`/`from_bits` round-trip, overflow/aliasing flag characterization, and exact relation properties of `cmp_approx` (including antipode `diff == 2^31` where both directions return `Ordering::Less`).

8. **`bevy_fuzzy` (zero-dep crate)** (`crates/bevy_fuzzy/src/lib.rs` — **Profile v2**):
   - Target pure integer/slice/Vec core via `selected_unit` scope (skipping `f32` functions): `is_separator`, `char_bonus` bounds (`0 <= char_bonus <= BONUS_BOUNDARY`), `Segments::is_matched` panic-freedom & monotonicity, `Haystack::align` DP safety (no OOB in `trace[i * n + j]`, no overflow, `0 < raw <= max_raw`, strictly increasing matched indices).

9. **`bevy_ptr` (zero-dep crate)** (`crates/bevy_ptr/src/lib.rs` — **Profile v2**):
   - Verify selected `ConstNonNull`, `Ptr`, `PtrMut`, `OwningPtr` pointer wrappers (`new_unchecked`, `to_unaligned`, `as_ptr`, `assert_unique`, `promote`, `byte_add`, `byte_offset`). Document what Anneal Profile v2 captures vs fails-closed (e.g. `slice::from_raw_parts{,_mut}`, `<[T]>::as_ptr`, unmodeled `NonNull` methods).

10. **`bevy_utils` (`MemorySize::appropriate_unit`, `BloomFilter` indexing core)** (`crates/bevy_utils/src/memory_size.rs:72-85`, `bloom_filter.rs:34-74` — **Profile v1 / v2**):
    - Prove `MemorySize::appropriate_unit` monotonicity & threshold exactness over all `u64`; prove `BloomFilter` bit-index bounds (`idx / 64 < N`, `idx % 64 < 64`) and zero-false-negative property given abstract `(h1, h2)`.

### Tier 3 — Expansion Candidates (Bug Hunting After Tiers 1–2)

- `crates/bevy_ecs/src/storage/blob_array.rs` (unwind double-drop in `swap_remove_unchecked` & `swap_remove_and_drop_unchecked_nonoverlapping` vs `clear`/`replace_unchecked`, `index * size` overflow preconditions)
- `crates/bevy_color/src/srgba.rs` (`Srgba::hex` parsing, integer channel conversions)
- `crates/bevy_image` (pixel/stride/buffer index overflows)
- `crates/bevy_math/src/compass.rs` (discrete enum/integer conversions)
- `crates/bevy_ecs/src/entity/unique_slice.rs` & `unique_vec.rs`

---

## 5. Repository Layout & Final Report Format

Store all verification artifacts in `anneal-proofs/` inside `bevy-fv`:

```text
anneal-proofs/
├── PLAN.md                  # This handoff plan
├── REPORT.md                # Final findings report (bugs vs verified-correct code)
├── <unit-name>/
│   ├── request.json         # Anneal verification request
│   ├── Specs.lean           # (or SpecsV2.lean) Formal specification
│   ├── Proof.lean           # Passing proof OR documented failing proof + counterexample
│   ├── receipt.json         # Canonical Receipt Schema v3 output (when passing)
│   └── notes.md             # Exact mapping to Bevy file/lines & how Anneal proved/refuted it
```

### Required Sections in `anneal-proofs/REPORT.md`
1. **Environment & Anneal Revision** (commit hash of `google/anneal`, Lean version, flags used, taint disclosures like `--allow-unsandboxed-elaboration` and Profile v2 status).
2. **Discovered Bugs (Failed Proofs / Formal Refutations)** — exact Bevy file & line range, inferred intent, concrete counterexample & how Anneal refuted the proof, confirmation of no existing comments/tests or open `bevyengine/bevy` issue.
3. **Formally Verified Code (Passing Proofs)** — exact Bevy file & line range, Profile (v1/v2), scope (`UnitTheorem` vs `CrateTheorem`), receipt summary & assumptions, and any minor non-behavioral tweaks.
4. **Blocked / Out-of-Scope Notes** — Anneal limitations encountered (floats, `from_raw_parts`, workspace `[workspace.lints]` refusal under `--manifest-path`, etc.).
