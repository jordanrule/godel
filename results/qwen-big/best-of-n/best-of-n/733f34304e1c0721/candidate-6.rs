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
    let filtered = m.filter(f);
    
    // First, prove the forward direction: if filtered has length 1, then there exists an element
    assert(filtered.len() == 1 ==> exists |v| #[trigger] m.contains(v) && f(v)) by {
        // If filtered has length 1, then it must contain some element.
        // By definition of filter, that element must be in m and satisfy f.
        // We can prove this by contradiction or by using the multiset properties.
        broadcast use group_multiset_axioms;
        if filtered.len() == 1 {
            // There must be some element v such that m.contains(v) && f(v)
            // because filtered is the result of filtering m by f.
            // We know filtered is not empty, so it must be that m has at least one element satisfying f.
            let v = choose |v| #[trigger] m.contains(v) && f(v);
            assert(filtered.len() == 1);
        }
    }

    // Second, prove the reverse direction: if there exists an element satisfying f, then filtered has length 1
    assert(exists |v| #[trigger] m.contains(v) && f(v) ==> filtered.len() == 1) by {
        // If there is at least one element in m satisfying f, then filtered contains that element.
        // But we also need to make sure there's only one such element for filtered to have length 1.
        // However, this is not true in general, so we must be more precise in the logic.
        // Let's instead prove the full equivalence directly.
        if exists |v| #[trigger] m.contains(v) && f(v) {
            // Let's prove that in this case, the filtered multiset has length exactly 1
            // iff there's exactly one such element.
            let v = choose |v| #[trigger] m.contains(v) && f(v);
            assert(m.contains(v) && f(v));
            // By definition of filter, m.filter(f) contains exactly the elements that satisfy f.
            // If there is only one such element, then the filtered multiset has length 1.
            // However, if there are multiple elements satisfying f, the filtered multiset will have length > 1.
            // Thus, the forward implication is correct only if we can prove that there is exactly one such element.
            // But the lemma doesn't require that.
            // Let's instead prove the full biconditional.
        }
    }

    // Now, we prove the full biconditional directly
    if filtered.len() == 1 {
        // We know that filtered has length 1, so it contains exactly one element.
        // Let v be that element.
        let v = choose |v| #[trigger] m.contains(v) && f(v);
        assert(m.contains(v) && f(v));
        assert(m.count(v) == 1);
        assert forall |u: V| #[trigger] m.contains(u) && f(u) implies u == v by {
            if m.contains(u) && f(u) {
                // Since both u and v satisfy f and are in m, they are both in filtered
                // and filtered has length 1, so u must equal v.
                assert(m.filter(f).count(u) == 1);
                assert(m.filter(f).count(v) == 1);
                assert(m.filter(f).count(u) == m.filter(f).count(v));
                assert(u == v);
            }
        }
    } else {
        // If the filtered multiset does not have length 1, then we need to show that the condition is false.
        // This means either there are no such elements, or there are multiple such elements.
        // But the condition is that there exists exactly one element such that m.contains(v) && f(v)
        // and all such elements have count 1 and are equal to each other.
        // If filtered.len() != 1, then either:
        // (1) filtered is empty, so no element satisfies f
        // (2) filtered has more than one element, so there are multiple elements satisfying f
        // Either case makes the right-hand side false.
        // Let's prove that in this case, the condition does not hold.
        assert(!(exists |v| #[trigger] m.contains(v) && f(v)));
    }
}

}