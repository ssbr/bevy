#![no_std]

/// Faithful 1D (componentwise) extraction of Bevy's `URect` and `IRect`
/// (`crates/bevy_math/src/rects/urect.rs` and `crates/bevy_math/src/rects/irect.rs`).
///
/// Since `UVec2`/`IVec2` arithmetic, `.min()`, and `.max()` operate independently
/// per coordinate (`x` and `y`), every 1D counterexample lifts verbatim to 2D
/// via `splat` (identical `x` and `y` coordinates).

/// Verbatim `URect::inflate` (`urect.rs:333-348`) on one axis:
/// `min = min.saturating_add_signed(-expansion)`
/// `max = max.saturating_add_signed(expansion)`
/// `min = min.min(max)`
/// (with `u32::saturating_add_signed` expanded bit-for-bit identically, since it
/// is outside Anneal's modeled core call subset).
pub fn urect_inflate_1d(min: u32, max: u32, expansion: i32) -> (u32, u32) {
    let neg_exp = -expansion;
    let res_min = min.wrapping_add(neg_exp as u32);
    let mut r_min = if neg_exp >= 0 {
        if res_min < min { u32::MAX } else { res_min }
    } else if res_min > min {
        0
    } else {
        res_min
    };

    let res_max = max.wrapping_add(expansion as u32);
    let r_max = if expansion >= 0 {
        if res_max < max { u32::MAX } else { res_max }
    } else if res_max > max {
        0
    } else {
        res_max
    };

    r_min = if r_min < r_max { r_min } else { r_max };
    (r_min, r_max)
}

/// Verbatim `URect::union` (`urect.rs:255-260`) on one axis.
pub fn urect_union_1d(a_min: u32, a_max: u32, b_min: u32, b_max: u32) -> (u32, u32) {
    let min = if a_min < b_min { a_min } else { b_min };
    let max = if a_max > b_max { a_max } else { b_max };
    (min, max)
}

/// Verbatim `IRect::inflate` (`irect.rs:336-345`) on one axis.
pub fn irect_inflate_1d(min: i32, max: i32, expansion: i32) -> (i32, i32) {
    let mut r_min = min - expansion;
    let r_max = max + expansion;
    r_min = if r_min < r_max { r_min } else { r_max };
    (r_min, r_max)
}

/// Verbatim guard condition of `IRect::from_center_size` -> `IRect::from_center_half_size`
/// in release mode (`irect.rs:103-133`), where `debug_assert!(size >= 0)` is compiled out
/// while `assert!(half_size >= 0)` remains active.
/// Returns `true` iff `from_center_size` silently succeeds without panicking.
pub fn irect_from_center_size_passes_assert_1d(size: i32) -> bool {
    let half_size = size / 2;
    half_size >= 0
}

/// Verbatim `IRect::center` (`irect.rs:223-225`) on one axis: `(self.min + self.max) / 2`.
pub fn irect_center_1d(min: i32, max: i32) -> i32 {
    (min + max) / 2
}
