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
    let d: int = buffer_size as int;
    reveal(log_entry_alive_value);

    let q: int = i / d;
    let r: int = i % d;

    // Euclidean division facts
    assert(i == d * q + r);
    assert(0 <= r && r < d);

    // d % d == 0
    lemma_mod_self_0(d);
    assert(d % d == 0);

    // (i + d) % d == i % d, since i % d + d % d == r < d
    lemma_mod_adds(i, d, d);
    assert(i % d + d % d == r + 0);
    assert(r + 0 < d);
    assert((i + d) % d == r);

    // Uniqueness of quotient/remainder: i + d == d * (q + 1) + r with 0 <= r < d
    assert(i + d == d * (q + 1) + r) by (nonlinear_arith) { };
    assert((i + d) / d == q + 1) by (nonlinear_arith) { };

    assert(log_entry_alive_value(i, buffer_size) == (q % 2 == 0));
    assert(log_entry_alive_value(i + d, buffer_size) == ((q + 1) % 2 == 0));

    // q % 2 != (q + 1) % 2
    assert(q % 2 != (q + 1) % 2) by (nonlinear_arith) { };

    assert(log_entry_alive_value(i, buffer_size) != log_entry_alive_value(i + (buffer_size as int), buffer_size));
}


}
