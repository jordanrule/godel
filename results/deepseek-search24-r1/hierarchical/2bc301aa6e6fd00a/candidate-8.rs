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

proof fn godel_subgoal_0(i: int, b: int)
    requires
        b > 0,
    ensures
        (i + b) / b == i / b + 1,
{
    let q: int = i / b;
    let r: int = i % b;
    assert(0 <= r && r < b);
    vstd::arithmetic::div_mod::lemma_fundamental_div_mod(i, b);
    assert(i == b * q + r);
    assert((q + 1) * b == b * q + b) by (nonlinear_arith);
    assert(i + b == (q + 1) * b + r);
    vstd::arithmetic::div_mod::lemma_fundamental_div_mod_converse_div(i + b, b, q + 1, r);
}

proof fn godel_subgoal_1(x: int)
    ensures
        (x % 2 == 0) != ((x + 1) % 2 == 0),
{
    let q: int = x / 2;
    let r: int = x % 2;
    vstd::arithmetic::div_mod::lemma_fundamental_div_mod(x, 2);
    assert(0 <= r && r < 2);
    assert(x == 2 * q + r);
    if r == 0 {
        assert(x + 1 == q * 2 + 1);
        vstd::arithmetic::div_mod::lemma_fundamental_div_mod_converse_div(x + 1, 2, q, 1);
        vstd::arithmetic::div_mod::lemma_fundamental_div_mod(x + 1, 2);
        assert((x + 1) / 2 == q);
        assert((x + 1) % 2 == 1);
    } else {
        assert(r == 1);
        assert(x + 1 == (q + 1) * 2 + 0);
        vstd::arithmetic::div_mod::lemma_fundamental_div_mod_converse_div(x + 1, 2, q + 1, 0);
        vstd::arithmetic::div_mod::lemma_fundamental_div_mod(x + 1, 2);
        assert((x + 1) / 2 == q + 1);
        assert((x + 1) % 2 == 0);
    }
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
godel_subgoal_0(i, b);
godel_subgoal_1(q);
assert((i + (buffer_size as int)) / b == q + 1);
assert(log_entry_alive_value(i, buffer_size) == ((q % 2) == 0));
assert(log_entry_alive_value(i + (buffer_size as int), buffer_size) == (((q + 1) % 2) == 0));
assert(log_entry_alive_value(i, buffer_size) != log_entry_alive_value(i + (buffer_size as int), buffer_size));
}


}
