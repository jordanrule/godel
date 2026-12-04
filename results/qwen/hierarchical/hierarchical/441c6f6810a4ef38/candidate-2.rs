use vstd::prelude::*;
fn main() {}
verus! {

#[verifier::external_body]
pub proof fn lemma_to_set_distributes_over_addition<A>(s: Seq<A>, t: Seq<A>)
    ensures
        (s + t).to_set() == s.to_set() + t.to_set(),
{
    unimplemented!()
}

pub proof fn godel_subgoal_0<A>(s: Seq<A>, t: Seq<A>)
    ensures
        (s + t).to_set() == s.to_set() + t.to_set(),
{
    reveal(Seq::to_set);
    assert((s + t).to_set() =~= s.to_set() + t.to_set()) by {
        assert forall|x: A| #[trigger] (s + t).to_set().contains(x) ==> s.to_set().contains(x) || #[trigger] t.to_set().contains(x) by {
            assert forall|a: A| #[trigger] s.to_set().contains(a) || #[trigger] t.to_set().contains(a) implies #[trigger] (s + t).to_set().contains(a) by {
                assert(s.to_set().contains(a) ==> (s + t).to_set().contains(a));
                assert(t.to_set().contains(a) ==> (s + t).to_set().contains(a));
            }
            assert((s + t).to_set().contains(x) ==> s.to_set().contains(x) || t.to_set().contains(x));
        }
        assert forall|x: A| #[trigger] s.to_set().contains(x) || #[trigger] t.to_set().contains(x) implies #[trigger] (s + t).to_set().contains(x) by {
            assert(s.to_set().contains(x) ==> (s + t).to_set().contains(x));
            assert(t.to_set().contains(x) ==> (s + t).to_set().contains(x));
        }
    }
}

pub proof fn lemma_to_set_union_auto<A>()
    ensures
        forall|s: Seq<A>, t: Seq<A>| #[trigger] (s + t).to_set() == s.to_set() + t.to_set(),
{
}

} // verus!
