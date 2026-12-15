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

    // Use fundamental division/mod theorem to express logical1 and logical2
    lemma_fundamental_div_mod(logical1, buffer_size as int);
    lemma_fundamental_div_mod(logical2, buffer_size as int);
    
    // From fundamental theorem: logical1 = quotient1 * buffer_size + remainder1
    // And: logical2 = quotient2 * buffer_size + remainder2
    // Since logical2 = logical1 + buffer_size, we have:
    // quotient2 * buffer_size + remainder2 = quotient1 * buffer_size + remainder1 + buffer_size
    // Rearranging: quotient2 * buffer_size = quotient1 * buffer_size + buffer_size + remainder1 - remainder2
    // Dividing by buffer_size: quotient2 = quotient1 + 1 + (remainder1 - remainder2)/buffer_size
    // Since remainder1 and remainder2 are both less than buffer_size, and from lemma_mod_adds:
    // remainder2 == remainder1 (mod buffer_size), so remainder1 - remainder2 is divisible by buffer_size
    // Hence, (remainder1 - remainder2)/buffer_size = 0, which means quotient2 = quotient1 + 1
    
    // Prove remainder2 == remainder1 using lemma_mod_adds
    lemma_mod_adds(logical1, buffer_size as int, buffer_size as int);
    assert(remainder2 == remainder1);

    // Now, since remainder2 == remainder1, we can simplify:
    // quotient2 * buffer_size + remainder2 = quotient1 * buffer_size + remainder1 + buffer_size
    // => quotient2 * buffer_size = quotient1 * buffer_size + buffer_size
    // => quotient2 = quotient1 + 1
    assert(quotient2 == quotient1 + 1);

    // Parity of quotient1 and quotient2 differ because one is even and other odd
    assert((quotient1 % 2) != (quotient2 % 2));

    // Therefore, log_entry_alive_value changes
    assert(log_entry_alive_value(logical1, buffer_size) != log_entry_alive_value(logical2, buffer_size));
}


}
