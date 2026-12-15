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
    
    let logical1 = i;
    let logical2 = i + (buffer_size as int);
    
    let quotient1 = logical1 / buffer_size as int;
    let quotient2 = logical2 / buffer_size as int;
    
    let remainder1 = logical1 % buffer_size as int;
    let remainder2 = logical2 % buffer_size as int;
    
    assert(quotient2 == quotient1 + 1) by {
        // We know that logical2 = logical1 + buffer_size
        // So quotient2 = (logical1 + buffer_size) / buffer_size = quotient1 + 1
        // This is true because division truncates toward zero, and we're adding exactly one buffer size
        assert(logical2 == logical1 + buffer_size as int);
        assert(quotient2 == (logical1 + buffer_size as int) / (buffer_size as int));
        assert(quotient2 == quotient1 + 1);
    };
    
    let bit1 = (quotient1 % 2) == 0;
    let bit2 = (quotient2 % 2) == 0;
    
    assert(bit1 != bit2) by {
        // quotient1 and quotient2 differ by 1, so their parities are different
        // if quotient1 is even, quotient2 is odd, and vice versa
        assert(quotient2 == quotient1 + 1);
        assert(quotient1 % 2 == 0 ==> quotient2 % 2 == 1);
        assert(quotient1 % 2 == 1 ==> quotient2 % 2 == 0);
        assert(quotient1 % 2 == quotient2 % 2 <==> quotient1 % 2 == 0 && quotient2 % 2 == 0 || quotient1 % 2 == 1 && quotient2 % 2 == 1);
        assert(quotient1 % 2 != quotient2 % 2);
        assert(bit1 != bit2);
    };
    
    assert(log_entry_alive_value(i, buffer_size) != log_entry_alive_value(i + (buffer_size as int), buffer_size));
}


}
