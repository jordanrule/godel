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

pub proof fn godel_subgoal_0(i: LogicalLogIdx, buffer_size: nat)
    requires
        buffer_size > 0,
    ensures
        log_entry_alive_value(i, buffer_size) != log_entry_alive_value(i + (buffer_size as int), buffer_size) <=> ((i / buffer_size as int) % 2) != ((i / buffer_size as int + 1) % 2),
{
    reveal(log_entry_alive_value);
    let left = log_entry_alive_value(i, buffer_size);
    let right = log_entry_alive_value(i + (buffer_size as int), buffer_size);
    assert(left != right <==> (i / buffer_size as int) % 2 != (i / buffer_size as int + 1) % 2) by {
        // Case analysis on the parity of i / buffer_size as int
        let q = i / buffer_size as int;
        let r = i % buffer_size as int;
        let q_plus_1 = q + 1;
        
        // The value of log_entry_alive_value depends only on the quotient
        // when dividing by buffer_size
        let val1 = q % 2;
        let val2 = q_plus_1 % 2;
        
        // Since q_plus_1 = q + 1, we know that val2 = (q + 1) % 2
        // So val1 != val2 is equivalent to (q % 2) != ((q + 1) % 2)
        // which is always true since consecutive integers differ in parity
        
        // We can directly establish this equivalence by reasoning about
        // the definition of log_entry_alive_value
        assert(val1 == 0 <==> val2 == 1 || val1 == 1 <==> val2 == 0) by {
            // If q is even, then q+1 is odd, so (q%2) != ((q+1)%2)
            // If q is odd, then q+1 is even, so (q%2) != ((q+1)%2)
            // Hence, val1 != val2 is always true
            assert(q % 2 != (q + 1) % 2) by {
                // Use arithmetic property: (a % 2) != ((a+1) % 2)
                // This holds because consecutive numbers have different parities
                assert((q % 2) + 1 == (q + 1) % 2 || (q % 2) == 0 && (q + 1) % 2 == 1);
                assert((q % 2) != (q + 1) % 2);
            }
        };
        
        // Now we establish the equivalence between left != right and the condition
        assert(left != right <==> val1 != val2) by {
            // By definition:
            // left = (q % 2) == 0
            // right = ((q + 1) % 2) == 0
            // left != right <==> (q % 2) != (q + 1) % 2
            assert(val1 == (q % 2));
            assert(val2 == ((q + 1) % 2));
            
            // If q % 2 == 0, then left is true, and if (q + 1) % 2 == 0, then right is true
            // But since they differ in parity, left != right
            // Conversely if left != right, then their boolean values differ,
            // which means q % 2 and (q + 1) % 2 differ, hence val1 != val2
            
            // Let's make this precise:
            let a = val1;
            let b = val2;
            assert((a == 0) != (b == 0) <==> a != b) by {
                // When a is 0, b cannot be 0 (since they're different)
                // When a is 1, b cannot be 1 (since they're different)
                // So a != b iff (a == 0) != (b == 0)
                assert(a == 0 && b != 0 || a != 0 && b == 0);
                assert(a == 0 <==> b != 0);
                assert((a == 0) != (b == 0) <==> a != b);
            };
        };
        
        // Finally, the desired equivalence
        assert(left != right <==> (i / buffer_size as int) % 2 != ((i / buffer_size as int) + 1) % 2);
    };
}

pub proof fn log_entry_alive_value_wrap_around(i: LogicalLogIdx, buffer_size: nat)
    requires
        buffer_size > 0,
    ensures
        log_entry_alive_value(i, buffer_size) != log_entry_alive_value(i + (buffer_size as int), buffer_size),
{
}


}
