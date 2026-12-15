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
    let q0: int = i / b;
    let r: int = i % b;

    assert(b > 0);
    assert(i == q0 * b + r);
    assert(0 <= r && r < b);

    vstd::arithmetic::div_mod::lemma_fundamental_div_mod_converse_div(
        i + b, b, q0 + 1, r,
    );
    assert((i + b) / b == q0 + 1);

    let q: int = q0;
    assert(q == (q / 2) * 2 + q % 2);
    assert(0 <= q % 2 && q % 2 < 2);

    assert(log_entry_alive_value(i, buffer_size)
        != log_entry_alive_value(i + b, buffer_size)) by {
        if q % 2 == 0 {
            assert(q + 1 == (q / 2) * 2 + 1);
            vstd::arithmetic::div_mod::lemma_fundamental_div_mod_converse_mod(
                q + 1, 2, q / 2, 1,
            );
            assert((q + 1) % 2 == 1);
            assert(log_entry_alive_value(i, buffer_size));
            assert(!log_entry_alive_value(i + b, buffer_size));
        } else {
            assert(q % 2 == 1);
            assert(q + 1 == (q / 2 + 1) * 2 + 0);
            vstd::arithmetic::div_mod::lemma_fundamental_div_mod_converse_mod(
                q + 1, 2, q / 2 + 1, 0,
            );
            assert((q + 1) % 2 == 0);
            assert(!log_entry_alive_value(i, buffer_size));
            assert(log_entry_alive_value(i + b, buffer_size));
        }
    };

}


}
