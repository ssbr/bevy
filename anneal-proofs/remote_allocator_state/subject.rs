//! Minimal scalar extraction of `FreeCountState` (`remote_allocator.rs:455-507`)
//! and `FreshAllocator::alloc_many` (`remote_allocator.rs:786-796`) from
//! `crates/bevy_ecs/src/entity/remote_allocator.rs`.
//!
//! `FreeCountState(u64)` is unwrapped to `u64` and `AtomicU32::fetch_add` is
//! modeled as its exact wrapping u32 state transition (`wrapping_add`).

#![no_std]

const DISABLING_BIT: u64 = 1 << 33;
const LENGTH_MASK: u64 = (1 << 32) | u32::MAX as u64;
const LENGTH_0: u64 = 1 << 32;
const GENERATION_LEAST_BIT: u64 = 1 << 34;
const MAX_ENTITIES: u32 = u32::MAX;

#[inline(never)]
pub const fn free_count_new_zero_len() -> u64 {
    LENGTH_0
}

#[inline(never)]
pub const fn free_count_length(raw: u64) -> u32 {
    let unsigned_length = raw & LENGTH_MASK;
    unsigned_length.saturating_sub(LENGTH_0) as u32
}

#[inline(never)]
pub const fn free_count_is_disabled(raw: u64) -> bool {
    (raw & DISABLING_BIT) > 0
}

#[inline(never)]
pub const fn free_count_pop(raw: u64, num: u32) -> u64 {
    let subtract_length = num as u64;
    let encoded = subtract_length | GENERATION_LEAST_BIT;
    raw.wrapping_sub(encoded)
}

#[inline(never)]
pub const fn fresh_alloc_many_next(cur_next: u32, count: u32) -> u32 {
    // Exact effect of `self.next_entity_index.fetch_add(count, Ordering::Relaxed)`
    // before the overflow check runs.
    cur_next.wrapping_add(count)
}

#[inline(never)]
pub const fn fresh_alloc_many_panics(start_new: u32, count: u32) -> bool {
    // Exact condition under which `FreshAllocator::alloc_many` calls `Self::on_overflow()`.
    match start_new.checked_add(count) {
        Some(new_next) => new_next >= MAX_ENTITIES,
        None => true,
    }
}
