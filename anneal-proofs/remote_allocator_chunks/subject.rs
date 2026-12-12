//! Verbatim extraction of `FreeBuffer::capacity_of_chunk` and `FreeBuffer::index_info`
//! from `crates/bevy_ecs/src/entity/remote_allocator.rs:246-281`.
//!
//! These two functions directly guard the unsafe chunk indexing in
//! `FreeBuffer::index_in_chunk` (`self.0.get_unchecked(chunk_index as usize)`)
//! and `Chunk::{get, set}` (`head.add(index_in_chunk as usize)`).

#![no_std]

const NUM_CHUNKS: u32 = 24;
const NUM_SKIPPED: u32 = u32::BITS - NUM_CHUNKS;

#[inline(never)]
pub const fn capacity_of_chunk(chunk_index: u32) -> u32 {
    let corrected = if chunk_index == 0 { 1 } else { chunk_index };
    let corrected = corrected + NUM_SKIPPED;
    1u32 << corrected
}

#[inline(never)]
pub const fn index_info(full_index: u32) -> (u32, u32, u32) {
    let chunk_index = (NUM_CHUNKS - 1).saturating_sub(full_index.leading_zeros());
    let chunk_capacity = capacity_of_chunk(chunk_index);
    let index_in_chunk = full_index & !chunk_capacity;
    (chunk_index, index_in_chunk, chunk_capacity)
}
