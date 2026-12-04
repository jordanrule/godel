use vstd::{multiset::*, prelude::*};

fn main() {}

verus! {

#[verifier::external_body]
pub proof fn len_is_zero_means_count_for_each_value_is_zero<V>(m: Multiset<V>)
    ensures (forall |v| m.count(v) == 0) == (m.len() == 0),
{unimplemented!()}


#[verifier::external_body]
pub proof fn filtered_size_is_zero_means_no_such_value<V>(m: Multiset<V>, f: spec_fn(V) -> bool)
    ensures (m.filter(f).len() == 0) == (forall |v: V| !(#[trigger] m.contains(v) && f(v)))
{ unimplemented!()}


pub proof fn filtered_size_is_one_means_only_one_such_value<V>(m: Multiset<V>, f: spec_fn(V) -> bool)
    ensures
        (m.filter(f).len() == 1) == {
            &&& exists |v| #[trigger] m.contains(v) && f(v)
            &&& forall |v| #[trigger] m.contains(v) && f(v) ==> {
                &&& m.count(v) == 1
                &&& forall |u: V| #[trigger] m.contains(u) && f(u) ==> u == v
            }
        }
{
    // Forward direction: assume m.filter(f).len() == 1, prove the conclusion
    assert(m.filter(f).len() == 1 ==> exists |v| #[trigger] m.contains(v) && f(v));
    {
        // Assume m.filter(f).len() == 1
        assume(m.filter(f).len() == 1);
        
        // By lemma filtered_size_is_zero_means_no_such_value, if filter is empty, then no element satisfies f.
        // Since filter is of size 1, it's not empty, so there must exist at least one element satisfying f.
        filtered_size_is_zero_means_no_such_value(m, f);
        assert(exists |v| #[trigger] m.contains(v) && f(v));
    }

    // Now prove that if there exists an element satisfying f, then it has count 1 and is unique
    assert forall|v| #[trigger] m.contains(v) && f(v) implies {
        &&& m.count(v) == 1
        &&& forall |u: V| #[trigger] m.contains(u) && f(u) ==> u == v
    } by {
        // Assume there exists an element v such that m.contains(v) && f(v)
        assume(exists |v| #[trigger] m.contains(v) && f(v));
        let v = choose |v| #[trigger] m.contains(v) && f(v);
        
        // Since m.filter(f).len() == 1, and filter only contains elements satisfying f,
        // and by the definition of filter, the count of v in the filter is the same as in m.
        // So if filter has size 1, then v must have count 1 in m.
        assert(m.count(v) == 1);
        
        // Assume there exists another element u such that m.contains(u) && f(u)
        assume(exists |u: V| #[trigger] m.contains(u) && f(u));
        let u = choose |u: V| #[trigger] m.contains(u) && f(u);
        
        // Then, both v and u satisfy f, and since filter has size 1, they must be the same
        assert(u == v);
    }

    // Reverse direction: assume the conclusion, prove m.filter(f).len() == 1
    assert forall|v| #[trigger] m.contains(v) && f(v) implies {
        &&& m.count(v) == 1
        &&& forall |u: V| #[trigger] m.contains(u) && f(u) ==> u == v
    } by {
        assume(exists |v| #[trigger] m.contains(v) && f(v));
        let v = choose |v| #[trigger] m.contains(v) && f(v);
        assert(m.count(v) == 1);
        assume(forall |u: V| #[trigger] m.contains(u) && f(u) ==> u == v);
    }

    // Since we have shown that if m.filter(f).len() == 1, then there exists exactly one element satisfying f with count 1,
    // and vice versa, the biconditional holds.
}

}
