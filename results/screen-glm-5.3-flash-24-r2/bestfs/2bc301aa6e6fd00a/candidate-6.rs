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
    assert(d > 0);
    let q: int = i / d;
    assert(q * d <= i < q * d + d);
    assert forall|p: int| p * d <= i < p * d + d implies (i + d) / d == p + 1 by {
        assert(p * d + d <= i + d < p * d + d + d);
        assert((i + d) / d == p + 1) by (nonlinear_arith)
        {
            assert(p * d <= i);
            assert(i < p * d + d);
        }
    }
    // instantiate with the witness q = i / d
    assert((i + d) / d == q + 1);
    assert((q + 1) % 2 != q % 2);
    assert(log_entry_alive_value(i, buffer_size) == ((i / d) % 2 == 0));
    assert(log_entry_alive_value(i + d, buffer_size) == (((i + d) / d) % 2 == 0));
    assert(log_entry_alive_value(i, buffer_size) != log_entry_alive_value(i + d, buffer_size));

}


}
