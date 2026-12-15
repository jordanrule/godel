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
let b = buffer_size as int;

    // Establish the division identity so Z3 can conclude (i + b) / b == i / b + 1.
    assert(i == (i / b) * b + i % b) by (nonlinear_arith)
        requires b > 0;
    assert((i + b) == ((i / b) + 1) * b + i % b) by (nonlinear_arith)
        requires b > 0;
    assert(i % b < b) by (nonlinear_arith)
        requires b > 0;
    assert((i + b) / b == i / b + 1) by (nonlinear_arith)
        requires b > 0;

    let q = i / b;
    assert(q % 2 == 0 || q % 2 == 1) by (nonlinear_arith);
    assert((q + 1) % 2 != q % 2) by (nonlinear_arith);

    if q % 2 == 0 {
        assert(((i + b) / b) % 2 == 1) by (nonlinear_arith);
        assert(log_entry_alive_value(i, buffer_size) == (q % 2 == 0));
        assert(log_entry_alive_value(i + (buffer_size as int), buffer_size) == (((i + b) / b) % 2 == 0));
        assert(!log_entry_alive_value(i, buffer_size));
        assert(log_entry_alive_value(i + (buffer_size as int), buffer_size));
    } else {
        assert(((i + b) / b) % 2 == 0) by (nonlinear_arith);
        assert(log_entry_alive_value(i, buffer_size) == (q % 2 == 0));
        assert(log_entry_alive_value(i + (buffer_size as int), buffer_size) == (((i + b) / b) % 2 == 0));
        assert(log_entry_alive_value(i, buffer_size));
        assert(!log_entry_alive_value(i + (buffer_size as int), buffer_size));
    }
    assert(log_entry_alive_value(i, buffer_size) != log_entry_alive_value(i + (buffer_size as int), buffer_size));
}


}
