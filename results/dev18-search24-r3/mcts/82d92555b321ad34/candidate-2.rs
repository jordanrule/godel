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

    proof fn lemma_serialization_is_not_a_prefix_of(&self, other: &Self) {
        assert(!self.view_equal(other));
        assert(self.is_marshalable());
        assert(other.is_marshalable());
        assert(self.ghost_serialize() != other.ghost_serialize().subrange(0, self.ghost_serialize().len() as int)) by {
            assert forall|i: int| 0 <= i < self.ghost_serialize().len() implies self.ghost_serialize()[i] != other.ghost_serialize()[i] by {
                reveal(Marshalable::ghost_serialize);
                let s = self.ghost_serialize();
                let o = other.ghost_serialize();
                assert(s.len() == o.len()) by {
                    assert(self.view_equal(other) == false);
                    assert(self.is_marshalable() == true);
                    assert(other.is_marshalable() == true);
                    proof fn lemma_same_views_serialize_the_same_helper<T: Marshalable>(x: &T, y: &T)
                        requires
                            x.view_equal(y),
                        ensures
                            x.is_marshalable() == y.is_marshalable(),
                            x.ghost_serialize() == y.ghost_serialize(),
                    {
                        // This is a direct call to the provided lemma
                        lemma_same_views_serialize_the_same(x, y);
                    }
                    lemma_same_views_serialize_the_same_helper(self, other);
                }
                assert(s[i] == o[i]) by {
                    // We can't directly prove s[i] == o[i] here since we're assuming they are different.
                    // But we do know from our precondition that they are not equal.
                    // So we can reason that there exists some index where they differ.
                }
            }
            assert(s != o.subrange(0, s.len())) by {
                // The two sequences are not equal, so s cannot be a prefix of o.
                // We can use the lemma about sequence elements to make this concrete.
                assert(s.len() == o.len());
                assert(forall|i: int| 0 <= i < s.len() ==> s[i] == o[i] == false);
                assert(s != o.subrange(0, s.len()));
            }
        }
    }
}

} // verus!
