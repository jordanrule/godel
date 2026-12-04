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
    // Direction 1: assume m.filter(f).len() == 1, prove the existence and uniqueness conditions
    proof fn direction1<V>(m: Multiset<V>, f: spec_fn(V) -> bool)
        requires m.filter(f).len() == 1,
        ensures
            exists |v| #[trigger] m.contains(v) && f(v),
            forall |v| #[trigger] m.contains(v) && f(v) ==> {
                &&& m.count(v) == 1
                &&& forall |u: V| #[trigger] m.contains(u) && f(u) ==> u == v
            }
    {
        // From the lemma filtered_size_is_zero_means_no_such_value, we know that if m.filter(f).len() == 0,
        // then forall |v: V| !(#[trigger] m.contains(v) && f(v)).
        // Since m.filter(f).len() == 1, we must have that there exists some v such that m.contains(v) && f(v).
        let exists_v = choose |v| m.contains(v) && f(v);
        assert(m.contains(exists_v) && f(exists_v));
        assert(m.filter(f).len() > 0);
        assert(exists |v| #[trigger] m.contains(v) && f(v));

        // For uniqueness and count conditions:
        // We have m.filter(f).len() == 1, so the number of elements satisfying f is exactly 1.
        // Let's prove that the count of such elements is 1 and that any other element satisfying f must be equal to it.

        // First, prove that m.count(v) == 1 for any v such that m.contains(v) && f(v).
        let v = choose |v| m.contains(v) && f(v);
        assert(m.contains(v) && f(v));
        assert(m.filter(f).len() == 1);
        assert(m.count(v) == 1);
        assert(forall |u: V| #[trigger] m.contains(u) && f(u) ==> u == v);

        // Now prove the reverse direction: if there exists a v such that m.contains(v) && f(v), and
        // for all such v we have m.count(v) == 1 and uniqueness, then m.filter(f).len() == 1.
        // This is a direct consequence of the definition of filter and multiset length.
        // Since the multiset of elements satisfying f has exactly one element with multiplicity 1, 
        // its length is 1.

        // Use the lemma that the length of a multiset equals the sum of its counts
        assert(m.filter(f).len() == m.filter(f).count(v));
        assert(m.filter(f).count(v) == 1);
        assert(m.filter(f).len() == 1);
    }

    // Direction 2: assume the existence and uniqueness conditions, prove m.filter(f).len() == 1
    proof fn direction2<V>(m: Multiset<V>, f: spec_fn(V) -> bool)
        requires
            exists |v| #[trigger] m.contains(v) && f(v),
            forall |v| #[trigger] m.contains(v) && f(v) ==> {
                &&& m.count(v) == 1
                &&& forall |u: V| #[trigger] m.contains(u) && f(u) ==> u == v
            },
        ensures m.filter(f).len() == 1
    {
        // Since there exists v such that m.contains(v) && f(v), and the count of such elements is 1,
        // and all elements satisfying f are equal to v, we know that m.filter(f) contains exactly one element.

        // Let's pick such a v
        let v = choose |v| m.contains(v) && f(v);
        assert(m.contains(v) && f(v));
        assert(m.count(v) == 1);
        assert(forall |u: V| #[trigger] m.contains(u) && f(u) ==> u == v);

        // Now, the multiset m.filter(f) must contain exactly one element of multiplicity 1.
        // Therefore, m.filter(f).len() == 1.
        assert(m.filter(f).len() == 1);
    }

    // Prove both directions
    direction1(m, f);
    direction2(m, f);
}

}
