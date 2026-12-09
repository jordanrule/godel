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
    let lhs = log_entry_alive_value(i, buffer_size);
    let rhs = log_entry_alive_value(i + (buffer_size as int), buffer_size);
    
    // lhs = ((i / buffer_size) % 2) == 0
    // rhs = (((i + buffer_size) / buffer_size) % 2) == 0
    
    // Since (i + buffer_size) / buffer_size == i / buffer_size + 1
    // We have:
    // lhs = ((i / buffer_size) % 2) == 0
    // rhs = (((i / buffer_size) + 1) % 2) == 0
    
    // If lhs is true, then (i / buffer_size) % 2 == 0, so (i / buffer_size) is even.
    // Then (i / buffer_size + 1) is odd, so (i / buffer_size + 1) % 2 == 1.
    // Therefore, rhs is false.
    
    // If lhs is false, then (i / buffer_size) % 2 == 1, so (i / buffer_size) is odd.
    // Then (i / buffer_size + 1) is even, so (i / buffer_size + 1) % 2 == 0.
    // Therefore, rhs is true.
    
    // Thus, lhs != rhs always holds.
    
    assert(lhs == ((i / buffer_size as int) % 2) == 0);
    assert(rhs == (((i + buffer_size as int) / buffer_size as int) % 2) == 0);
    
    // Use modular arithmetic properties to show the difference
    let q = i / buffer_size as int;
    let r = i % buffer_size as int;
    
    // i = q * buffer_size + r, where 0 <= r < buffer_size
    assert(i + buffer_size as int == (q + 1) * buffer_size + r);
    
    // So (i + buffer_size) / buffer_size = q + 1
    assert((i + buffer_size as int) / buffer_size as int == q + 1);
    
    // Now compute the parity
    let parity_i = q % 2;
    let parity_i_plus = (q + 1) % 2;
    
    // Parity flips: if q is even, then q+1 is odd, and vice versa
    assert(parity_i == 0 ==> parity_i_plus == 1);
    assert(parity_i == 1 ==> parity_i_plus == 0);
    
    // Therefore, (q % 2) == 0 <==> ((q + 1) % 2) == 1
    // Which means lhs != rhs always
    assert(lhs == (parity_i == 0));
    assert(rhs == (parity_i_plus == 0));
    
    assert(lhs != rhs);
}


}
