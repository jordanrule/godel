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
    let lhs = i / buffer_size as int;
    let rhs = (i + buffer_size as int) / buffer_size as int;
    assert(lhs % 2 != rhs % 2) by {
        // We know that (i + buffer_size) / buffer_size == i / buffer_size + 1
        // when i is divisible by buffer_size, or more generally,
        // (i + buffer_size) / buffer_size = i / buffer_size + (i % buffer_size + buffer_size) / buffer_size
        // Since buffer_size > 0, we have (i % buffer_size) < buffer_size, so (i % buffer_size + buffer_size) >= buffer_size
        // Therefore (i % buffer_size + buffer_size) / buffer_size = 1 if i % buffer_size > 0,
        // and 0 if i % buffer_size == 0.
        // So (i + buffer_size) / buffer_size = i / buffer_size + 1 in all cases.
        // Thus, (i + buffer_size) % 2 = (i % 2 + 1) % 2
        let quot1 = i / buffer_size as int;
        let quot2 = (i + buffer_size as int) / buffer_size as int;
        assert(quot2 == quot1 + 1);
        assert(quot2 % 2 != quot1 % 2);
    }
}


}
