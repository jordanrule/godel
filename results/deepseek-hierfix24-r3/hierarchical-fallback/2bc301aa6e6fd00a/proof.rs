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
    let q = i / b;
    let r = i % b;
    assert(0 <= r && r < b);
    assert(i == b * q + r) by {
        vstd::arithmetic::div_mod::lemma_fundamental_div_mod(i, b);
    }
    assert((q + 1) * b == b * q + b) by (nonlinear_arith);
    assert(i + b == (q + 1) * b + r);
    assert((q + 1) * b <= i + b);
    assert((q + 2) * b == (q + 1) * b + b) by (nonlinear_arith);
    assert(i + b < (q + 2) * b);
    assert((i + b) / b == q + 1) by {
        vstd::arithmetic::div_mod::lemma_fundamental_div_mod_converse_div(i + b, b, q + 1, r);
    }
}

proof fn godel_subgoal_1(q: int)
    ensures
        ((q % 2) == 0) != (((q + 1) % 2) == 0),
{
    let r = q % 2;
    assert(0 <= r && r < 2);
    if r == 0 {
        assert(q == 2 * (q / 2)) by {
            vstd::arithmetic::div_mod::lemma_fundamental_div_mod(q, 2);
        }
        let k = q / 2;
        assert(q + 1 == 2 * k + 1);
        assert((q + 1) % 2 == 1);
    } else {
        assert(r == 1);
        assert(q == 2 * (q / 2) + 1) by {
            vstd::arithmetic::div_mod::lemma_fundamental_div_mod(q, 2);
        }
        let k = q / 2;
        assert(q + 1 == 2 * (k + 1));
        assert((q + 1) % 2 == 0);
    }
}

proof fn godel_subgoal_2(i: int, b: nat)
    requires
        b > 0,
    ensures
        log_entry_alive_value(i, b) == (((i / (b as int)) % 2) == 0),
{
    assert(log_entry_alive_value(i, b) == (((i / (b as int)) % 2) == 0));
}

pub proof fn log_entry_alive_value_wrap_around(i: LogicalLogIdx, buffer_size: nat)
    requires
        buffer_size > 0,
    ensures
        log_entry_alive_value(i, buffer_size) != log_entry_alive_value(i + (buffer_size as int), buffer_size),
{

    let b: int = buffer_size as int;
    assert(b > 0);

    godel_subgoal_0(i, b);
    let q: int = i / b;
    godel_subgoal_1(q);

    godel_subgoal_2(i, buffer_size);
    godel_subgoal_2(i + b, buffer_size);

    assert((i + b) / b == q + 1);
    assert(log_entry_alive_value(i, buffer_size) == ((q % 2) == 0));
    assert(log_entry_alive_value(i + b, buffer_size) == (((q + 1) % 2) == 0));
    assert(log_entry_alive_value(i, buffer_size) != log_entry_alive_value(i + b, buffer_size));

}


}
