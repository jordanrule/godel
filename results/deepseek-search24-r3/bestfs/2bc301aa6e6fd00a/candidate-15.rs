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
let b: int = buffer_size as int;
    let q: int = i / b;
    assert(b > 0);
    vstd::arithmetic::div_mod::lemma_fundamental_div_mod(i, b);
    assert(i == q * b + i % b);
    assert(0 <= i % b && i % b < b);
    assert(i + b == (q + 1) * b + i % b);
    assert((i + b) / b == q + 1) by {
        vstd::arithmetic::div_mod::lemma_fundamental_div_mod_converse(
            i + b, b, q + 1, i % b
        );
    }
    assert(0 <= q % 2 && q % 2 < 2);
    assert((q + 1) % 2 == 1 - q % 2) by {
        vstd::arithmetic::div_mod::lemma_fundamental_div_mod(q, 2);
        if q % 2 == 0 {
            assert(q == 2 * (q / 2) + 0);
            assert(q + 1 == 2 * (q / 2) + 1);
            vstd::arithmetic::div_mod::lemma_fundamental_div_mod_converse_mod(
                q + 1, 2, q / 2, 1
            );
        } else {
            assert(q % 2 == 1);
            assert(q == 2 * (q / 2) + 1);
            assert(q + 1 == 2 * (q / 2 + 1) + 0);
            vstd::arithmetic::div_mod::lemma_fundamental_div_mod_converse_mod(
                q + 1, 2, q / 2 + 1, 0
            );
        }
    }
    if q % 2 == 0 {
        assert((q + 1) % 2 == 1);
        assert((q % 2 == 0) != ((q + 1) % 2 == 0));
    } else {
        assert(q % 2 == 1);
        assert((q + 1) % 2 == 0);
        assert((q % 2 == 0) != ((q + 1) % 2 == 0));
    }
    assert(log_entry_alive_value(i, buffer_size) == (q % 2 == 0));
    assert(log_entry_alive_value(i + b, buffer_size) == ((q + 1) % 2 == 0));
    assert(log_entry_alive_value(i, buffer_size) != log_entry_alive_value(i + b, buffer_size));
}


}
