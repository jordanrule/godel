use vstd::prelude::*;
fn main() {}
verus! {

pub proof fn godel_subgoal_0<A, B>(self: Set<A>, elt: A, f: spec_fn(A) -> B)
    ensures
        #[trigger] self.insert(elt).map(f) == self.map(f).insert(f(elt)),
{
    assert(self.insert(elt).map(f) =~= self.map(f).insert(f(elt))) by {
        reveal(vstd::set_lib::SetSpec::map);
        assert forall|x: A| #[trigger] self.insert(elt).map(f).contains(f(x)) <==> self.map(f).insert(f(elt)).contains(f(x)) by {
            assert(self.insert(elt).contains(x) <==> self.contains(x) || x == elt) by {
                reveal(vstd::set_lib::SetSpec::insert);
            }
            assert(self.insert(elt).map(f).contains(f(x)) <==> self.insert(elt).contains(x) && self.map(f).contains(f(x))) by {
                reveal(vstd::set_lib::SetSpec::map);
            }
            assert(self.map(f).insert(f(elt)).contains(f(x)) <==> self.map(f).contains(f(x)) || f(x) == f(elt)) by {
                reveal(vstd::set_lib::SetSpec::insert);
            }
            if x == elt {
                assert(self.insert(elt).map(f).contains(f(elt)) <==> true);
                assert(self.map(f).insert(f(elt)).contains(f(elt)) <==> true);
            } else {
                assert(self.insert(elt).map(f).contains(f(x)) <==> self.contains(x) && self.map(f).contains(f(x)));
                assert(self.map(f).insert(f(elt)).contains(f(x)) <==> self.map(f).contains(f(x)));
            }
        }
    }
}

pub proof fn lemma_set_map_insert<A, B>(s: Set<A>, f: spec_fn(A) -> B, x: A)
    ensures
        s.insert(x).map(f) == s.map(f).insert(f(x)),
{
}

} // verus!
