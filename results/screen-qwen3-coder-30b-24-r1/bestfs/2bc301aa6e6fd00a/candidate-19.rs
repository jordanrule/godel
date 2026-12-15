use vstd::prelude::*;
use vstd::arithmetic::div_mod::lemma_mod_adds;
use vstd::arithmetic::div_mod::lemma_fundamental_div_mod_converse;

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

    // Use lemma_mod_adds to show remainder2 == remainder1
    lemma_mod_adds(logical1, buffer_size as int, buffer_size as int);
    assert(remainder2 == remainder1) by {
        lemma_mod_adds(logical1, buffer_size as int, buffer_size as int);
    }

    // Prove quotient2 == quotient1 + 1 using lemma_fundamental_div_mod_converse
    // We know that logical2 = logical1 + buffer_size
    // And remainder2 == remainder1
    // So we can apply the converse lemma with appropriate triggers
    lemma_fundamental_div_mod_converse(logical2, buffer_size as int, quotient1 + 1, remainder1);
    assert(quotient2 == quotient1 + 1);

    // The parity of quotient1 and quotient2 differ:
    assert((quotient1 % 2) != (quotient2 % 2));

    // Therefore, the result of log_entry_alive_value differs:
    assert(log_entry_alive_value(logical1, buffer_size) != log_entry_alive_value(logical2, buffer_size));
}

}