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

proof fn div_add_self(i: int, b: int)
    requires
        b > 0,
    ensures
        (i + b) / b == i / b + 1,
    decreases (if i >= 0 { i } else { -i }),
{
    if i >= 0 {
        if i < b {
            vstd::arithmetic::div_mod::lemma_fundamental_div_mod_converse_div(i, b, 0, i);
            vstd::arithmetic::div_mod::lemma_fundamental_div_mod_converse_div(i + b, b, 1, i);
        } else {
            div_add_self(i - b, b);
            assert((i - b) + b == i);
            assert(((i - b) + b) / b == (i - b) / b + 1);
            assert(i / b == (i - b) / b + 1);
            assert((i + b) / b == ((i - b) + b + b) / b);
            assert((i - b) + b + b == ((i - b) + b) + b);
            div_add_self(i - b + b, b);
            assert(((i - b) + b + b) / b == ((i - b) + b) / b + 1);
            assert(((i - b) + b) / b == (i - b) / b + 1);
            assert((i + b) / b == (i - b) / b + 2);
            assert(i / b + 1 == (i - b) / b + 2);
        }
    } else {
        if i + b >= 0 {
            vstd::arithmetic::div_mod::lemma_fundamental_div_mod_converse_div(i + b, b, 0, i + b);
            vstd::arithmetic::div_mod::lemma_fundamental_div_mod_converse_div(i, b, -1, i + b);
        } else {
            div_add_self(i + b, b);
            assert((i + b) + b == i + b + b);
            assert(((i + b) + b) / b == (i + b) / b + 1);
            assert((i + b + b) / b == (i + b) / b + 1);
            assert(i + b + b == i + 2 * b);
            assert((i + 2 * b) / b == (i + b) / b + 1);
            assert(i / b == (i + b) / b - 1);
            assert((i + b) / b == i / b + 1);
            assert((i + 2 * b) / b == i / b + 2);
            assert((i + b) / b + 1 == i / b + 2);
        }
    }
}

pub proof fn log_entry_alive_value_wrap_around(i: LogicalLogIdx, buffer_size: nat)
    requires
        buffer_size > 0,
    ensures
        log_entry_alive_value(i, buffer_size) != log_entry_alive_value(i + (buffer_size as int), buffer_size),
{
    let b: int = buffer_size as int;
    assert(b > 0);
    div_add_self(i, b);
    let q: int = i / b;
    assert((i + b) / b == q + 1);
    assert(0 <= q % 2 && q % 2 < 2);
    if q % 2 == 0 {
        assert((q + 1) % 2 == 1);
    } else {
        assert(q % 2 == 1);
        assert((q + 1) % 2 == 0);
    }
    assert(log_entry_alive_value(i, buffer_size) == (q % 2 == 0));
    assert(log_entry_alive_value(i + b, buffer_size) == ((q + 1) % 2 == 0));
    assert(log_entry_alive_value(i, buffer_size) != log_entry_alive_value(i + b, buffer_size));
}


}
