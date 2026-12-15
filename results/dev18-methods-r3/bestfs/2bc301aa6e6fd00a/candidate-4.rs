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

pub proof fn lemma_div_addition(buffer_size: nat, i: int)
    requires
        buffer_size > 0,
    ensures
        (i + buffer_size as int) / buffer_size as int == i / buffer_size as int + 1,
{
    // We need to prove that adding buffer_size to i increases the quotient by 1
    // when dividing by buffer_size.
    //
    // Let q = i / buffer_size as int and r = i % buffer_size as int.
    // Then i = q * buffer_size + r where 0 <= r < buffer_size.
    //
    // Now (i + buffer_size) = q * buffer_size + r + buffer_size = (q + 1) * buffer_size + r
    // So (i + buffer_size) / buffer_size = q + 1
    
    let q = i / buffer_size as int;
    let r = i % buffer_size as int;
    
    assert(i == q * buffer_size as int + r);
    
    // Since 0 <= r < buffer_size, we have r + buffer_size < 2 * buffer_size
    // So (q + 1) * buffer_size + r < (q + 2) * buffer_size
    // Thus (i + buffer_size) / buffer_size >= q + 1
    //
    // Also (q + 1) * buffer_size + r >= (q + 1) * buffer_size
    // So (i + buffer_size) / buffer_size <= q + 1
    //
    // Therefore (i + buffer_size) / buffer_size == q + 1
    
    assert((i + buffer_size as int) == (q + 1) * buffer_size as int + r);
    
    // Use the division lemma to show that the quotient is correct.
    // In particular, since r < buffer_size, we know that
    // (i + buffer_size) / buffer_size = (q + 1) because the remainder after
    // division by buffer_size is still r, which satisfies 0 <= r < buffer_size.
    
    assert((i + buffer_size as int) / buffer_size as int == q + 1);
}

pub proof fn log_entry_alive_value_wrap_around(i: LogicalLogIdx, buffer_size: nat)
    requires
        buffer_size > 0,
    ensures
        log_entry_alive_value(i, buffer_size) != log_entry_alive_value(i + (buffer_size as int), buffer_size),
{
    reveal(log_entry_alive_value);
    
    let i_quotient = i / buffer_size as int;
    let i_plus_size_quotient = (i + buffer_size as int) / buffer_size as int;
    
    // The key insight is that adding buffer_size shifts the quotient by 1
    // This changes the parity of the quotient, which flips the result of the modulo operation
    lemma_div_addition(buffer_size, i);
    assert(i_plus_size_quotient == i_quotient + 1);
    
    let parity_i = i_quotient % 2;
    let parity_i_plus_size = i_plus_size_quotient % 2;
    
    assert(parity_i_plus_size == (i_quotient + 1) % 2);
    assert(parity_i_plus_size == 1 - parity_i);
    
    assert(log_entry_alive_value(i, buffer_size) == (parity_i == 0));
    assert(log_entry_alive_value(i + (buffer_size as int), buffer_size) == (parity_i_plus_size == 0));
    
    assert(log_entry_alive_value(i, buffer_size) != log_entry_alive_value(i + (buffer_size as int), buffer_size));
}


}
