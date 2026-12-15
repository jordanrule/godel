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
    assert((i / buffer_size as int) % 2 != ((i + buffer_size as int) / buffer_size as int) % 2) by {
        let q1 = i / buffer_size as int;
        let r1 = i % buffer_size as int;
        let q2 = (i + buffer_size as int) / buffer_size as int;
        let r2 = (i + buffer_size as int) % buffer_size as int;
        
        // i = q1 * buffer_size + r1, where 0 <= r1 < buffer_size
        // i + buffer_size = q2 * buffer_size + r2, where 0 <= r2 < buffer_size
        
        // Case 1: r1 < buffer_size - 1
        // Then r2 = r1 + 1, so q2 = q1, and thus (q1 % 2) != (q2 % 2) is false.
        // But we also have r2 = r1 + 1 < buffer_size, so the condition holds.
        // Actually, let's just directly show the key property:
        assert(q2 == q1 + 1) by {
            // When i + buffer_size is divided by buffer_size:
            // i + buffer_size = q1 * buffer_size + r1 + buffer_size = (q1 + 1) * buffer_size + r1
            // So q2 = q1 + 1 and r2 = r1.
            // If r1 < buffer_size - 1, then r2 = r1 + 1 < buffer_size.
            // If r1 = buffer_size - 1, then r2 = 0 and q2 = q1 + 1.
            if r1 < buffer_size as int - 1 {
                assert(r2 == r1 + 1);
                assert(q2 == q1 + 1);
            } else {
                assert(r2 == 0);
                assert(q2 == q1 + 1);
            }
        }
        assert((q1 % 2) != (q2 % 2)) by {
            // q2 = q1 + 1, so q2 % 2 = (q1 + 1) % 2 = (q1 % 2) XOR 1
            // Therefore, (q1 % 2) != (q2 % 2).
            assert((q1 % 2) + 1 == (q2 % 2) || (q1 % 2) == 0 && (q2 % 2) == 1);
        }
    }
}


}
