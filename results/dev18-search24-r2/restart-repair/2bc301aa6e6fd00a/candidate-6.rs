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

    // Since logical2 = logical1 + buffer_size, we have:
    // quotient2 = (logical1 + buffer_size) / buffer_size = quotient1 + 1
    assert(quotient2 == quotient1 + 1) by {
        // Use the division lemma to show that (logical1 + buffer_size) / buffer_size = logical1 / buffer_size + 1
        // First, establish that (logical1 + buffer_size) % buffer_size == logical1 % buffer_size
        vstd::arithmetic::div_mod::lemma_mod_adds(logical1, buffer_size as int, buffer_size as int);
        
        // From the lemma, we get:
        // (logical1 + buffer_size) % buffer_size == logical1 % buffer_size
        // And the relationship between quotients follows from the definition of integer division
        
        // To prove quotient2 == quotient1 + 1, consider the standard division property:
        // For any integers a and b (with b > 0), there exist unique integers q and r such that:
        // a = q*b + r, where 0 <= r < b
        //
        // So for logical1 = q1*buffer_size + r1 and logical1 + buffer_size = q2*buffer_size + r2:
        // logical1 + buffer_size = (q1*buffer_size + r1) + buffer_size = q1*buffer_size + buffer_size + r1
        //                          = (q1+1)*buffer_size + r1
        // Therefore, q2 = q1 + 1 and r2 = r1.
        //
        // We'll directly verify these equalities:
        let q1 = logical1 / buffer_size as int;
        let r1 = logical1 % buffer_size as int;
        let q2 = (logical1 + buffer_size as int) / buffer_size as int;
        let r2 = (logical1 + buffer_size as int) % buffer_size as int;

        // These are true by definition of division:
        assert(q1 * (buffer_size as int) + r1 == logical1) by {
            vstd::arithmetic::div_mod::lemma_fundamental_div_mod_converse(
                logical1, 
                buffer_size as int, 
                q1, 
                r1
            );
        };
        assert(q2 * (buffer_size as int) + r2 == logical1 + buffer_size as int) by {
            vstd::arithmetic::div_mod::lemma_fundamental_div_mod_converse(
                logical1 + buffer_size as int, 
                buffer_size as int, 
                q2, 
                r2
            );
        };

        // The remainder property:
        assert(r2 == r1) by {
            vstd::arithmetic::div_mod::lemma_mod_adds(logical1, buffer_size as int, buffer_size as int);
        };

        // From the equations above:
        assert(q2 * (buffer_size as int) + r1 == q1 * (buffer_size as int) + r1 + buffer_size as int);
        assert(q2 * (buffer_size as int) == q1 * (buffer_size as int) + buffer_size as int);
        assert(q2 == q1 + 1);
    };

    // The parity of (quotient1 % 2) and ((quotient1 + 1) % 2) are different.
    assert((quotient1 % 2) != ((quotient1 + 1) % 2)) by {
        // The parity of any two consecutive integers is different.
        // If quotient1 is even, quotient1 % 2 == 0, so (quotient1 + 1) % 2 == 1
        // If quotient1 is odd, quotient1 % 2 == 1, so (quotient1 + 1) % 2 == 0
        // In both cases, they are unequal.
        assert(quotient1 % 2 == 0 || quotient1 % 2 == 1);
        if quotient1 % 2 == 0 {
            assert((quotient1 + 1) % 2 == 1);
        } else {
            assert((quotient1 + 1) % 2 == 0);
        }
    };

    // Therefore, the result of log_entry_alive_value is different.
    assert(log_entry_alive_value(logical1, buffer_size) != log_entry_alive_value(logical2, buffer_size));
}


}
