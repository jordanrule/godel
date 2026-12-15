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
        if self.view_equal(other) {
            // If views are equal, then by lemma_same_views_serialize_the_same,
            // the serializations are equal, so the precondition !self.view_equal(other) is violated.
            // This case is unreachable under the precondition of the lemma.
            assert(false);
        } else {
            // We know that self.view_equal(other) is false.
            // So either self.0.view_equal(&other.0) is false or self.1.view_equal(&other.1) is false.

            // Case 1: self.0.view_equal(&other.0) is false
            if !self.0.view_equal(&other.0) {
                // Since self.0.is_marshalable() and self.1.is_marshalable() are true,
                // we can apply lemma_serialization_is_not_a_prefix_of for T.
                reveal(Marshalable::ghost_serialize);
                reveal(Marshalable::is_marshalable);
                assert(self.0.is_marshalable());
                assert(other.0.is_marshalable());
                self.0.lemma_serialization_is_not_a_prefix_of(&other.0);
                // The assertion below is now valid due to the lemma applied above.
                assert(self.0.ghost_serialize() != other.0.ghost_serialize().subrange(0, self.0.ghost_serialize().len() as int));
                // Now we show that the full serialization is also not a prefix.
                let left = self.ghost_serialize();
                let right = other.ghost_serialize();
                let left_len = left.len();
                let right_len = right.len();

                // Since the first component differs, the whole serialization cannot be a prefix.
                assert(left != right.subrange(0, left_len as int));
            } else {
                // Case 2: self.1.view_equal(&other.1) is false
                assert(!self.1.view_equal(&other.1));
                reveal(Marshalable::ghost_serialize);
                reveal(Marshalable::is_marshalable);
                assert(self.0.is_marshalable());
                assert(self.1.is_marshalable());
                assert(other.0.is_marshalable());
                assert(other.1.is_marshalable());
                self.1.lemma_serialization_is_not_a_prefix_of(&other.1);
                // The assertion below is now valid due to the lemma applied above.
                assert(self.1.ghost_serialize() != other.1.ghost_serialize().subrange(0, self.1.ghost_serialize().len() as int));
                // Now we show that the full serialization is also not a prefix.
                let left = self.ghost_serialize();
                let right = other.ghost_serialize();
                let left_len = left.len();
                let right_len = right.len();

                // Since the second component differs, the whole serialization cannot be a prefix.
                assert(left != right.subrange(0, left_len as int));
            }
        }
    }
}

} // verus!
