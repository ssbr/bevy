#![no_std]

/// Faithful Profile v1 extraction of Bevy's change-detection tick & summary-tick
/// wraparound arithmetic (`crates/bevy_ecs/src/change_detection/mod.rs:21-32`
/// and `crates/bevy_ecs/src/change_detection/tick.rs:57-224`).
///
/// Every constant and operation is copied verbatim from Bevy, unwrapping the
/// transparent `struct Tick { tick: u32 }` and `struct SummaryTick(Tick)` newtypes
/// to raw `u32` so the unit verifies cleanly under Anneal Profile v1 (scalar MIR).

/// Verbatim `Tick::is_newer_than` (`tick.rs:57-67`).
#[inline]
pub fn tick_is_newer_than(tick: u32, last_run: u32, this_run: u32) -> bool {
    const CHECK_TICK_THRESHOLD: u32 = 518_400_000;
    const MAX_CHANGE_AGE: u32 = u32::MAX - (2 * CHECK_TICK_THRESHOLD - 1);

    let raw_insert = this_run.wrapping_sub(tick);
    let ticks_since_insert = if raw_insert < MAX_CHANGE_AGE {
        raw_insert
    } else {
        MAX_CHANGE_AGE
    };
    let raw_system = this_run.wrapping_sub(last_run);
    let ticks_since_system = if raw_system < MAX_CHANGE_AGE {
        raw_system
    } else {
        MAX_CHANGE_AGE
    };
    ticks_since_system > ticks_since_insert
}

/// Verbatim `SummaryTick::conservative` (`tick.rs:103-105`).
#[inline]
pub fn summary_conservative(this_run: u32) -> u32 {
    this_run.wrapping_add(1)
}

/// Verbatim `SummaryTick::may_have_changed` (`tick.rs:114-120`).
#[inline]
pub fn summary_may_have_changed(summary: u32, last_run: u32, this_run: u32) -> bool {
    const CHECK_TICK_THRESHOLD: u32 = 518_400_000;
    const MAX_CHANGE_AGE: u32 = u32::MAX - (2 * CHECK_TICK_THRESHOLD - 1);

    let summary_age = this_run.wrapping_sub(summary);
    if (summary_age as i32) < 0 {
        true
    } else {
        let raw_system = this_run.wrapping_sub(last_run);
        let ticks_since_system = if raw_system < MAX_CHANGE_AGE {
            raw_system
        } else {
            MAX_CHANGE_AGE
        };
        ticks_since_system > summary_age
    }
}

/// Verbatim `Tick::check_tick` (`tick.rs:80-90`) returning the updated tick.
#[inline]
pub fn tick_check_tick(tick: u32, present: u32) -> u32 {
    const CHECK_TICK_THRESHOLD: u32 = 518_400_000;
    const MAX_CHANGE_AGE: u32 = u32::MAX - (2 * CHECK_TICK_THRESHOLD - 1);

    let age = present.wrapping_sub(tick);
    if age > MAX_CHANGE_AGE {
        present.wrapping_sub(MAX_CHANGE_AGE)
    } else {
        tick
    }
}

/// Verbatim `AtomicSummaryTick::check_tick` (`tick.rs:214-223`) returning the updated tick.
#[inline]
pub fn summary_check_tick(summary: u32, present: u32) -> u32 {
    const CHECK_TICK_THRESHOLD: u32 = 518_400_000;
    const MAX_SUMMARY_AGE: u32 = u32::MAX / 2 - (2 * CHECK_TICK_THRESHOLD - 1);

    if present.wrapping_sub(summary) > MAX_SUMMARY_AGE {
        present.wrapping_sub(MAX_SUMMARY_AGE)
    } else {
        summary
    }
}
