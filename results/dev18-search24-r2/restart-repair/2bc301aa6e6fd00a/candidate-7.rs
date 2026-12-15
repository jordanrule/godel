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
    
    let half_size = buffer_size as int / 2;
    let quotient_i = i / buffer_size as int;
    let remainder_i = i % buffer_size as int;
    let quotient_i_plus_size = (i + buffer_size as int) / buffer_size as int;
    let remainder_i_plus_size = (i + buffer_size as int) % buffer_size as int;
    
    assert(quotient_i_plus_size == quotient_i + 1) by {
        // Since (i + buffer_size) / buffer_size = i / buffer_size + 1 when i % buffer_size < buffer_size
        // This is because adding buffer_size increases the quotient by 1
        assert((i + buffer_size as int) / buffer_size as int == i / buffer_size as int + 1);
    };
    
    assert(remainder_i_plus_size == remainder_i) by {
        // Adding buffer_size does not change the remainder
        assert((i + buffer_size as int) % buffer_size as int == i % buffer_size as int);
    };

    // The alive value depends only on whether the quotient is even or odd
    let alive_i = (quotient_i % 2) == 0;
    let alive_i_plus_size = (quotient_i_plus_size % 2) == 0;
    
    assert(alive_i != alive_i_plus_size) by {
        // quotient_i_plus_size = quotient_i + 1
        // So parity flips
        assert(quotient_i_plus_size % 2 == (quotient_i + 1) % 2);
        assert(quotient_i % 2 == quotient_i % 2);
        if quotient_i % 2 == 0 {
            assert(quotient_i_plus_size % 2 == 1);
        } else {
            assert(quotient_i_plus_size % 2 == 0);
        }
    };

    assert(log_entry_alive_value(i, buffer_size) != log_entry_alive_value(i + (buffer_size as int), buffer_size));
}


}
