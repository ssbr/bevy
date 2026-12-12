#![no_std]

/// Faithful Profile v1 extraction of `EntityIndex`'s `SparseSetIndex` implementation
/// (`crates/bevy_ecs/src/entity/mod.rs:151-236`).
///
/// In Bevy, `EntityIndex(NonMaxU32)` stores `index ^ u32::MAX` (`NonZero<u32>`):
/// - `EntityIndex::index(self) -> u32` returns `self.0.get()` = `stored ^ u32::MAX`.
/// - `EntityIndex::sparse_set_index(&self) -> usize` returns `self.index() as usize`.
/// - `EntityIndex::try_from_bits(bits: u32) -> Option<EntityIndex>` returns `None` iff `bits == 0`,
///   otherwise transmutes `bits` directly into `NonMaxU32` (expecting inverted bits!).
/// - `EntityIndex::get_sparse_set_index(value: usize) -> Self` calls
///   `Self::from_bits(value as u32)` = `Self::try_from_bits(value as u32).expect(...)`.
///
/// Here `roundtrip_try(idx)` starts from a valid logical index `idx < u32::MAX`
/// (stored as `NonMaxU32` bits `idx ^ u32::MAX`), calls `sparse_set_index`, passes the result
/// to `try_from_bits(ss as u32)`, and returns:
/// - `u64::MAX` if `try_from_bits` returns `None` (which causes `from_bits`/`get_sparse_set_index` to panic),
/// - `reconstructed.index() as u64` if `try_from_bits` returns `Some`.
pub const fn roundtrip_try(idx: u32) -> u64 {
    let stored: u32 = idx ^ u32::MAX;
    let logical: u32 = stored ^ u32::MAX; // EntityIndex::index
    let ss: usize = logical as usize;     // EntityIndex::sparse_set_index
    let bits: u32 = ss as u32;            // get_sparse_set_index -> Self::from_bits(value as u32)
    if bits == 0 {
        u64::MAX // NonZero::<u32>::new(0) == None -> EntityIndex::from_bits PANICS!
    } else {
        let reconstructed_stored: u32 = bits; // transmute::<NonZero<u32>, NonMaxU32>
        (reconstructed_stored ^ u32::MAX) as u64 // reconstructed.index()
    }
}
