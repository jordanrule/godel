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
    assert(a != b) by {
        assert(b == a + 1) by {
            // We want to show that (i + buffer_size) / buffer_size == i / buffer_size + 1
            // This is true because i / buffer_size == (i + buffer_size) / buffer_size
            // when i >= 0 and buffer_size > 0, and there is no carry.
            // But actually, we are using integer division.
            // Let i = q * buffer_size + r where 0 <= r < buffer_size.
            // Then i + buffer_size = (q + 1) * buffer_size + r.
            // So (i + buffer_size) / buffer_size = q + 1 = i / buffer_size + 1.
            let q = i / buffer_size as int;
            let r = i % buffer_size as int;
            assert(i == q * buffer_size as int + r);
            assert(i + buffer_size as int == (q + 1) * buffer_size as int + r);
            assert((i + buffer_size as int) / buffer_size as int == q + 1);
            assert(a == q);
            assert(b == q + 1);
        }
    }
    assert(((a % 2) != (b % 2))) by {
        // a != b implies a % 2 != b % 2 because b = a + 1
        assert(a % 2 == 0 ==> b % 2 == 1);
        assert(a % 2 == 1 ==> b % 2 == 0);
    }
    assert(log_entry_alive_value(i, buffer_size) != log_entry_alive_value(i + (buffer_size as int), buffer_size));
}


}
