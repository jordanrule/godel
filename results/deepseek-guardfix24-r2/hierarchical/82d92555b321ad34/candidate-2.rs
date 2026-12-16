use vstd::bytes::*;
use vstd::prelude::*;
fn main() {}
verus! {

pub trait Marshalable: Sized {
    spec fn is_marshalable(&self) -> bool;

    #[verifier::external_body]
    spec fn ghost_serialize(&self) -> Seq<u8>
        recommends
            self.is_marshalable(),
    {
        unimplemented!()
    }

    spec fn view_equal(&self, other: &Self) -> bool;

    #[verifier::external_body]
    proof fn lemma_view_equal_symmetric(&self, other: &Self)
        ensures
            self.view_equal(other) == other.view_equal(self),
    {
        unimplemented!()
    }

    #[verifier::external_body]
    proof fn lemma_serialization_is_not_a_prefix_of(&self, other: &Self)
        requires
            !self.view_equal(other),
            self.ghost_serialize().len() <= other.ghost_serialize().len(),
        ensures
            self.ghost_serialize() != other.ghost_serialize().subrange(
                0,
                self.ghost_serialize().len() as int,
            ),
    {
        unimplemented!()
    }

    #[verifier::external_body]
    proof fn lemma_same_views_serialize_the_same(&self, other: &Self)
        requires
            self.view_equal(other),
        ensures
            self.is_marshalable() == other.is_marshalable(),
            self.ghost_serialize() == other.ghost_serialize(),
    {
        unimplemented!()
    }
}

impl Marshalable for u64 {
    open spec fn view_equal(&self, other: &Self) -> bool {
        self@ === other@
    }

    #[verifier::external_body]
    proof fn lemma_view_equal_symmetric(&self, other: &Self) {
        unimplemented!()
    }

    open spec fn is_marshalable(&self) -> bool {
        true
    }

    open spec fn ghost_serialize(&self) -> Seq<u8> {
        spec_u64_to_le_bytes(*self)
    }

    #[verifier::external_body]
    proof fn lemma_serialization_is_not_a_prefix_of(&self, other: &Self) {
        unimplemented!()
    }

    #[verifier::external_body]
    proof fn lemma_same_views_serialize_the_same(self: &Self, other: &Self) {
        unimplemented!()
    }
}

impl Marshalable for usize {
    open spec fn view_equal(&self, other: &Self) -> bool {
        self@ === other@
    }

    #[verifier::external_body]
    proof fn lemma_view_equal_symmetric(&self, other: &Self) {
        unimplemented!()
    }

    open spec fn is_marshalable(&self) -> bool {
        &&& *self as int <= u64::MAX
    }

    open spec fn ghost_serialize(&self) -> Seq<u8> {
        (*self as u64).ghost_serialize()
    }

    #[verifier::external_body]
    proof fn lemma_serialization_is_not_a_prefix_of(&self, other: &Self) {
        unimplemented!()
    }

    #[verifier::external_body]
    proof fn lemma_same_views_serialize_the_same(self: &Self, other: &Self) {
        unimplemented!()
    }
}

impl<T: Marshalable, U: Marshalable> Marshalable for (T, U) {
    open spec fn view_equal(&self, other: &Self) -> bool {
        self.0.view_equal(&other.0) && self.1.view_equal(&other.1)
    }

    #[verifier::external_body]
    proof fn lemma_view_equal_symmetric(&self, other: &Self) {
        unimplemented!()
    }

    open spec fn is_marshalable(&self) -> bool {
        &&& self.0.is_marshalable()
        &&& self.1.is_marshalable()
        &&& self.0.ghost_serialize().len() + self.1.ghost_serialize().len() <= usize::MAX
    }

    open spec fn ghost_serialize(&self) -> Seq<u8> {
        self.0.ghost_serialize() + self.1.ghost_serialize()
    }

    #[verifier::external_body]
    proof fn lemma_same_views_serialize_the_same(self: &Self, other: &Self) {
        unimplemented!()
    }

proof fn godel_subgoal_0<T: Marshalable, U: Marshalable>(
    x0: &T,
    x1: &U,
    y0: &T,
    y1: &U,
)
    requires
        x0.ghost_serialize().len() + x1.ghost_serialize().len()
            <= y0.ghost_serialize().len() + y1.ghost_serialize().len(),
    ensures
        (x0.ghost_serialize() + x1.ghost_serialize()
            == (y0.ghost_serialize() + y1.ghost_serialize()).subrange(
                0,
                (x0.ghost_serialize().len() + x1.ghost_serialize().len()) as int,
            )) ==> x0.view_equal(y0),
{
    let a = x0.ghost_serialize();
    let b = x1.ghost_serialize();
    let c = y0.ghost_serialize();
    let d = y1.ghost_serialize();
    let lx = a.len() + b.len();
    let ly = c.len() + d.len();

    if a + b == (c + d).subrange(0, lx as int) {
        if a.len() <= c.len() {
            assert forall|i: int|
                0 <= i < a.len() implies a[i] == c.subrange(0, a.len() as int)[i]
            by {
                assert(i < lx);
                assert((a + b)[i] == ((c + d).subrange(0, lx as int))[i]);
                assert((a + b)[i] == a[i]);
                assert(((c + d).subrange(0, lx as int))[i] == (c + d)[i]);
                assert((c + d)[i] == c[i]);
                assert(c.subrange(0, a.len() as int)[i] == c[i]);
            };
            assert(c.subrange(0, a.len() as int).len() == a.len());
            assert(a =~= c.subrange(0, a.len() as int));

            if !x0.view_equal(y0) {
                x0.lemma_serialization_is_not_a_prefix_of(y0);
                assert(false);
            }
            assert(x0.view_equal(y0));
        } else {
            assert(c.len() <= a.len());
            assert forall|i: int|
                0 <= i < c.len() implies c[i] == a.subrange(0, c.len() as int)[i]
            by {
                assert(i < a.len());
                assert(i < lx);
                assert((a + b)[i] == ((c + d).subrange(0, lx as int))[i]);
                assert((a + b)[i] == a[i]);
                assert(((c + d).subrange(0, lx as int))[i] == (c + d)[i]);
                assert((c + d)[i] == c[i]);
                assert(a.subrange(0, c.len() as int)[i] == a[i]);
            };
            assert(a.subrange(0, c.len() as int).len() == c.len());
            assert(c =~= a.subrange(0, c.len() as int));

            if !y0.view_equal(x0) {
                y0.lemma_serialization_is_not_a_prefix_of(x0);
                assert(false);
            }
            assert(y0.view_equal(x0));
            x0.lemma_view_equal_symmetric(y0);
            assert(x0.view_equal(y0));
        }
    }
}

    proof fn lemma_serialization_is_not_a_prefix_of(&self, other: &Self) {
    }
}

} // verus!
