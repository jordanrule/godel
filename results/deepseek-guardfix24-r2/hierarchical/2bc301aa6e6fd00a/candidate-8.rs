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

proof fn godel_subgoal_0(i: int, b: nat)
    requires
        b > 0,
    ensures
        (i + (b as int)) / (b as int) == i / (b as int) + 1,
{
    let d: int = b as int;
    let q: int = i / d;
    let r: int = i % d;
    assert(d > 0);
    assert(0 <= r && r < d);
    assert(i == d * q + r) by {
        vstd::arithmetic::div_mod::lemma_fundamental_div_mod(i, d);
    }
    assert((q + 1) * d == d * q + d) by (nonlinear_arith);
    assert(i + d == (q + 1) * d + r);
    assert((i + d) / d == q + 1) by {
        vstd::arithmetic::div_mod::lemma_fundamental_div_mod_converse_div(
            i + d, d, q + 1, r,
        );
    }
}

proof fn godel_subgoal_1(q: int)
    ensures
        (((q + 1) % 2 == 0) != (q % 2 == 0)),
{
    let r: int = q % 2;
    assert(0 <= r && r < 2);
    if r == 0 {
        assert(q == 2 * (q / 2) + r) by {
            vstd::arithmetic::div_mod::lemma_fundamental_div_mod(q, 2);
        }
        assert(q + 1 == 2 * (q / 2) + 1);
        assert((q + 1) / 2 == q / 2) by {
            vstd::arithmetic::div_mod::lemma_fundamental_div_mod_converse_div(
                q + 1, 2, q / 2, 1,
            );
        }
        assert(q + 1 == 2 * ((q + 1) / 2) + ((q + 1) % 2)) by {
            vstd::arithmetic::div_mod::lemma_fundamental_div_mod(q + 1, 2);
        }
        assert(0 <= (q + 1) % 2 && (q + 1) % 2 < 2);
        assert((q + 1) % 2 == 1);
        assert(((q + 1) % 2 == 0) != (q % 2 == 0));
    } else {
        assert(r == 1);
        assert(q == 2 * (q / 2) + 1) by {
            vstd::arithmetic::div_mod::lemma_fundamental_div_mod(q, 2);
        }
        assert(q + 1 == 2 * (q / 2 + 1));
        assert((q + 1) / 2 == q / 2 + 1) by {
            vstd::arithmetic::div_mod::lemma_fundamental_div_mod_converse_div(
                q + 1, 2, q / 2 + 1, 0,
            );
        }
        assert(q + 1 == 2 * ((q + 1) / 2) + ((q + 1) % 2)) by {
            vstd::arithmetic::div_mod::lemma_fundamental_div_mod(q + 1, 2);
        }
        assert(0 <= (q + 1) % 2 && (q + 1) % 2 < 2);
        assert((q + 1) % 2 == 0);
        assert(((q + 1) % 2 == 0) != (q % 2 == 0));
    }
}

pub proof fn log_entry_alive_value_wrap_around(i: LogicalLogIdx, buffer_size: nat)
    requires
        buffer_size > 0,
    ensures
        log_entry_alive_value(i, buffer_size) != log_entry_alive_value(i + (buffer_size as int), buffer_size),
{

    let b: int = buffer_size as int;
    godel_subgoal_0(i, buffer_size);
    godel_subgoal_1(i / b);
    assert(log_entry_alive_value(i, buffer_size) == (((i / b) % 2) == 0));
    assert((i + b) / b == i / b + 1);
    assert(log_entry_alive_value(i + b, buffer_size) == ((((i / b + 1) % 2) == 0)));
    assert((((i / b + 1) % 2) == 0) != (((i / b) % 2) == 0));
    assert(log_entry_alive_value(i, buffer_size) != log_entry_alive_value(i + b, buffer_size));

}


}
