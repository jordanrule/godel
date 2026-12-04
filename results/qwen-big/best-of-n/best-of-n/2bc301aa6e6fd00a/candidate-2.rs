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
    let a = i / buffer_size as int;
    let b = (i + buffer_size as int) / buffer_size as int;
    assert(a + 1 == b) by {
        reveal(log_entry_alive_value);
        let q1 = i / buffer_size as int;
        let r1 = i % buffer_size as int;
        let q2 = (i + buffer_size as int) / buffer_size as int;
        let r2 = (i + buffer_size as int) % buffer_size as int;
        assert(i == q1 * buffer_size as int + r1);
        assert(i + buffer_size as int == q2 * buffer_size as int + r2);
        assert(q2 * buffer_size as int + r2 == q1 * buffer_size as int + r1 + buffer_size as int);
        assert(r1 == r2);
        assert(q2 == q1 + 1);
    };
    assert((a % 2) != (b % 2)) by {
        assert(b % 2 == (a + 1) % 2);
        assert((a + 1) % 2 == (a % 2 + 1) % 2);
        assert((a % 2 + 1) % 2 != a % 2);
    };
}


}
