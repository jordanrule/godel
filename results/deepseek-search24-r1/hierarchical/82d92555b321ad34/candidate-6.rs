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

proof fn godel_subgoal_1(
    a: Seq<u8>,
    b: Seq<u8>,
    c: Seq<u8>,
    d: Seq<u8>,
)
    requires
        a.len() <= b.len(),
        a != b.subrange(0, a.len() as int),
        a.len() + c.len() <= b.len() + d.len(),
    ensures
        a + c != (b + d).subrange(0, (a + c).len() as int),
{
    if a + c == (b + d).subrange(0, (a + c).len() as int) {
        assert((a + c).len() == a.len() + c.len());
        assert((b + d).len() == b.len() + d.len());
        assert(a.len() <= (a + c).len());
        assert((a + c).len() <= (b + d).len());

        assert((a + c).subrange(0, a.len() as int) =~= a) by {
            assert((a + c).subrange(0, a.len() as int).len() == a.len());
            assert forall|i: int| 0 <= i < a.len() implies
                (a + c).subrange(0, a.len() as int)[i] == a[i]
            by {
                assert(0 <= i < a.len());
                assert((a + c).subrange(0, a.len() as int)[i] == (a + c)[i]);
                assert((a + c)[i] == a[i]);
            };
        };

        assert(((b + d).subrange(0, (a + c).len() as int)).subrange(0, a.len() as int)
            =~= b.subrange(0, a.len() as int)) by {
            assert(((b + d).subrange(0, (a + c).len() as int)).subrange(0, a.len() as int).len()
                == b.subrange(0, a.len() as int).len());
            assert forall|i: int| 0 <= i < a.len() implies
                ((b + d).subrange(0, (a + c).len() as int)).subrange(0, a.len() as int)[i]
                    == b.subrange(0, a.len() as int)[i]
            by {
                assert(0 <= i < a.len());
                assert(i < (a + c).len());
                assert(i < b.len());
                assert(((b + d).subrange(0, (a + c).len() as int)).subrange(0, a.len() as int)[i]
                    == ((b + d).subrange(0, (a + c).len() as int))[i]);
                assert(((b + d).subrange(0, (a + c).len() as int))[i] == (b + d)[i]);
                assert((b + d)[i] == b[i]);
                assert(b.subrange(0, a.len() as int)[i] == b[i]);
            };
        };

        assert((a + c).subrange(0, a.len() as int)
            == ((b + d).subrange(0, (a + c).len() as int)).subrange(0, a.len() as int));
        assert(a == b.subrange(0, a.len() as int));
        assert(false);
    }
}

    proof fn lemma_serialization_is_not_a_prefix_of(&self, other: &Self) {
    }
}

} // verus!
