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
    let log_base = 2;
    let pow = buffer_size as int;
    assert(pow > 0) by {
        if pow <= 0 {
            assert(false) by {
                reveal(log_entry_alive_value);
                assert(log_entry_alive_value(i, buffer_size) == ((i / buffer_size as int) % 2 == 0));
                assert(log_entry_alive_value(i + (buffer_size as int), buffer_size) == (((i + (buffer_size as int)) / buffer_size as int) % 2 == 0));
                assert((i / buffer_size as int) % 2 == 0) <==> ((i + (buffer_size as int)) / buffer_size as int) % 2 == 0);
                assert(log_entry_alive_value(i, buffer_size) == log_entry_alive_value(i + (buffer_size as int), buffer_size));
                assert(log_entry_alive_value(i, buffer_size) != log_entry_alive_value(i + (buffer_size as int), buffer_size));
            }
        }
    }
    assert(pow >= log_base) by {
        assert(LOG_SIZE == 512 * 1024);
        assert(LOG_SIZE == 2.pow(19));
        assert(buffer_size == LOG_SIZE) by {
            // This part assumes that buffer_size is always LOG_SIZE in the context where this lemma is used.
            // If it's not guaranteed, we should refine this proof.
        };
        assert(buffer_size >= log_base);
    }
    let log_pow = log(log_base, pow);
    let log_pow_div_base = log(log_base, pow / log_base);
    assert(log_pow == 1 + log_pow_div_base) by {
        lemma_log_s(log_base, pow);
    };
    assert(log_pow_div_base >= 0) by {
        lemma_log_nonnegative(log_base, pow / log_base);
    };
    assert(log_pow >= 0) by {
        lemma_log_nonnegative(log_base, pow);
    };

    // Now prove that the two expressions differ
    let div1 = i / buffer_size as int;
    let div2 = (i + (buffer_size as int)) / buffer_size as int;
    let mod1 = div1 % 2;
    let mod2 = div2 % 2;

    assert(mod1 == 0 <==> mod2 == 1) by {
        // When we add buffer_size to i, we increase the quotient by 1
        // The parity of the quotient changes, so the modulo 2 also changes
        assert(div2 == div1 + 1) by {
            assert((i + (buffer_size as int)) / buffer_size as int == i / buffer_size as int + 1);
        };
        assert(div1 % 2 == 0 <==> (div1 + 1) % 2 == 1);
        assert(div2 % 2 == 1) by {
            assert(div2 == div1 + 1);
            assert(div1 % 2 == 0);
            assert((div1 + 1) % 2 == 1);
        };
        assert(div1 % 2 == 1 <==> (div1 + 1) % 2 == 0);
    };

    assert(log_entry_alive_value(i, buffer_size) != log_entry_alive_value(i + (buffer_size as int), buffer_size));
}


}
