use vstd::prelude::*;

fn main() {}

pub type NodeId = nat;
pub type LogicalLogIdx = int;

verus!{

// File: constants.rs
pub open const LOG_SIZE: usize = 512 * 1024;

// File: spec/cyclicbuffer.rs
/// the value the alive but must have for the entry to be alive, this flips on wrap around
pub open spec fn log_entry_alive_value(logical: LogicalLogIdx, buffer_size: nat) -> bool
    recommends
        buffer_size == LOG_SIZE,
{
    ((logical / buffer_size as int) % 2) == 0
}

pub proof fn log_entry_alive_value_wrap_around(i: LogicalLogIdx, buffer_size: nat)
    requires
        buffer_size > 0,
    ensures
        log_entry_alive_value(i, buffer_size) != log_entry_alive_value(i + (buffer_size as int), buffer_size),
{
    reveal(log_entry_alive_value);
    let a = i / buffer_size as int;
    let b = (i + (buffer_size as int)) / buffer_size as int;
    assert(a % 2 != b % 2) by {
        assert(b == a + 1) by {
            // Since buffer_size > 0, we have (i + buffer_size) / buffer_size = i / buffer_size + 1
            // when i is not divisible by buffer_size, or i / buffer_size otherwise.
            // But more directly, by integer arithmetic:
            // (i + buffer_size) / buffer_size = (i / buffer_size) + (buffer_size / buffer_size) + (i % buffer_size) / buffer_size
            // The last term is 0 since buffer_size divides buffer_size, so we get:
            // (i + buffer_size) / buffer_size = i / buffer_size + 1
            // This holds because i % buffer_size < buffer_size, so (i % buffer_size) / buffer_size == 0
            // And buffer_size / buffer_size == 1, giving us the result.
            // However, if i is divisible by buffer_size, then (i + buffer_size) % buffer_size == 0
            // which means that (i + buffer_size) / buffer_size = (i / buffer_size) + 1.
            // Therefore, for any integer i, (i + buffer_size) / buffer_size = i / buffer_size + 1.
            assert((i + (buffer_size as int)) / (buffer_size as int) == i / (buffer_size as int) + 1);
        }
        assert(a % 2 != (a + 1) % 2);
    }
}


}
