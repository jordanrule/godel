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
    
    let log_i = log(buffer_size as int, i);
    let log_i_plus = log(buffer_size as int, i + (buffer_size as int));
    
    // Case analysis on whether i is divisible by buffer_size
    if i % (buffer_size as int) == 0 {
        // When i is divisible by buffer_size, we have:
        // i = k * buffer_size for some integer k
        // So i + buffer_size = (k+1) * buffer_size
        // The quotient changes from k to k+1
        // Therefore, the parity of the quotient changes
        
        assert(log_i == log(buffer_size as int, i));
        assert(log_i_plus == log(buffer_size as int, i + (buffer_size as int)));
        
        // Use lemma_log_s to show that log(base, pow) = 1 + log(base, pow/base)
        // when pow >= base
        lemma_log_s(buffer_size as int, i + (buffer_size as int));
        
        // By the definition of log, we know that:
        // log(buffer_size, i + buffer_size) = 1 + log(buffer_size, i)
        // This means the two logs differ by 1
        
        // The parity of (i / buffer_size) and ((i + buffer_size) / buffer_size)
        // are different since the second is just the first plus 1
        
        assert((i / (buffer_size as int)) % 2 != (i + (buffer_size as int)) / (buffer_size as int) % 2);
        
        // Hence, the alive value flips
        assert(log_entry_alive_value(i, buffer_size) != log_entry_alive_value(i + (buffer_size as int), buffer_size));
    } else {
        // General case: i is not divisible by buffer_size
        // We still want to show that adding buffer_size toggles the parity of the quotient
        // which causes the alive value to flip
        
        let q1 = i / (buffer_size as int);
        let q2 = (i + (buffer_size as int)) / (buffer_size as int);
        
        // q2 = q1 + 1 because (i + buffer_size) / buffer_size = i / buffer_size + 1
        assert(q2 == q1 + 1);
        
        // Parity flips when we add one to an integer
        assert(q1 % 2 != q2 % 2);
        
        // Thus, the alive value flips
        assert(log_entry_alive_value(i, buffer_size) != log_entry_alive_value(i + (buffer_size as int), buffer_size));
    }
}


}
