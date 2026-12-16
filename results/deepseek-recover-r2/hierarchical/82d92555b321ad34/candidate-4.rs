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

proof fn godel_subgoal_1<T: Marshalable, U: Marshalable>(
    x: &T,
    y: &T,
    ux: &U,
    uy: &U,
)
    requires
        !x.view_equal(y),
        x.ghost_serialize().len() + ux.ghost_serialize().len()
            <= y.ghost_serialize().len() + uy.ghost_serialize().len(),
    ensures
        x.ghost_serialize() + ux.ghost_serialize()
            != (y.ghost_serialize() + uy.ghost_serialize()).subrange(
                0,
                (x.ghost_serialize().len() + ux.ghost_serialize().len()) as int,
            ),
{
    let a = x.ghost_serialize();
    let b = y.ghost_serialize();
    let c = ux.ghost_serialize();
    let d = uy.ghost_serialize();

    if a.len() <= b.len() {
        x.lemma_serialization_is_not_a_prefix_of(y);
        assert(a != b.subrange(0, a.len() as int));

        assert(a + c != (b + d).subrange(0, (a.len() + c.len()) as int)) by {
            if a + c == (b + d).subrange(0, (a.len() + c.len()) as int) {
                assert forall|i: int| 0 <= i < a.len() implies
                    a[i] == b.subrange(0, a.len() as int)[i]
                by {
                    assert((a + c)[i] == (b + d).subrange(0, (a.len() + c.len()) as int)[i]);
                    assert((a + c)[i] == a[i]);
                    assert((b + d)[i] == b[i]);
                    assert((b + d).subrange(0, (a.len() + c.len()) as int)[i] == (b + d)[i]);
                    assert(b.subrange(0, a.len() as int)[i] == b[i]);
                }
                assert(a =~= b.subrange(0, a.len() as int));
                assert(false);
            }
        }
    } else {
        y.lemma_view_equal_symmetric(x);
        assert(!y.view_equal(x));
        y.lemma_serialization_is_not_a_prefix_of(x);
        assert(b != a.subrange(0, b.len() as int));

        assert(a + c != (b + d).subrange(0, (a.len() + c.len()) as int)) by {
            if a + c == (b + d).subrange(0, (a.len() + c.len()) as int) {
                assert forall|i: int| 0 <= i < b.len() implies
                    a.subrange(0, b.len() as int)[i] == b[i]
                by {
                    assert((a + c)[i] == (b + d).subrange(0, (a.len() + c.len()) as int)[i]);
                    assert((a + c)[i] == a[i]);
                    assert((b + d)[i] == b[i]);
                    assert((b + d).subrange(0, (a.len() + c.len()) as int)[i] == (b + d)[i]);
                    assert(a.subrange(0, b.len() as int)[i] == a[i]);
                }
                assert(a.subrange(0, b.len() as int) =~= b);
                assert(false);
            }
        }
    }
}

    proof fn lemma_serialization_is_not_a_prefix_of(&self, other: &Self) {
    }
}

} // verus!
