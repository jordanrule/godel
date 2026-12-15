use vstd::{multiset::*, prelude::*};

fn main() {}

verus! {

pub proof fn len_is_zero_means_count_for_each_value_is_zero<V>(m: Multiset<V>)
    ensures (forall |v| m.count(v) == 0) == (m.len() == 0),
{
    // Use the lemma that relates multiset length to sequence representation
    assert(m.len() == 0 <==> m.to_multiset().len() == 0);
    
    // Use the lemma that relates empty multiset to all counts being zero
    assert(m.to_multiset().len() == 0 <==> (forall |v| m.count(v) == 0));
    
    // Combine the two implications
    assert((m.len() == 0 <==> m.to_multiset().len() == 0) && 
           (m.to_multiset().len() == 0 <==> (forall |v| m.count(v) == 0)));
    
    // Final equivalence
    assert(m.len() == 0 <==> (forall |v| m.count(v) == 0));
}

}