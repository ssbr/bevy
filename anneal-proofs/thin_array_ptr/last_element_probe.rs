#![no_std]

/// Faithful non-behavioral extraction of
/// `crates/bevy_ecs/src/storage/thin_array_ptr.rs:298-300`:
///   `unsafe fn last_element(&mut self, current_len: usize) -> Option<*mut T> {`
///   `    (current_len != 0).then_some(self.data.as_ptr().add(current_len - 1))`
///   `}`
/// Only `NonNull<u8>::as_ptr()` -> `data: *mut u8` (since `NonNull<T>` struct fields are
/// unsupported in Profile v2) and `bool::then_some` are expanded while preserving the exact
/// eager evaluation of `data.add(current_len - 1)` before checking `current_len != 0`.
pub unsafe fn last_element(data: *mut u8, current_len: usize) -> Option<*mut u8> {
    let cond = current_len != 0;
    let ptr = unsafe { data.add(current_len - 1) };
    if cond { Some(ptr) } else { None }
}
