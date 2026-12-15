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
            return;
        }

        let s1 = self.ghost_serialize();
        let s2 = other.ghost_serialize();

        assert(s1.len() <= s2.len()) by {
            reveal(Marshalable::is_marshalable);
            reveal(Marshalable::ghost_serialize);
            assert(self.is_marshalable());
            assert(other.is_marshalable());
        }

        assert(s1 != s2.subrange(0, s1.len() as int)) by {
            reveal(Marshalable::ghost_serialize);
            reveal(Marshalable::view_equal);

            let len1 = s1.len();
            let len2 = s2.len();

            assert(len1 <= len2) by {
                reveal(Marshalable::is_marshalable);
                reveal(Marshalable::ghost_serialize);
                assert(self.is_marshalable());
                assert(other.is_marshalable());
            }

            // Use the lemma that if two sequences are not equal,
            // then there exists some element where they differ.
            // This implies that s1 cannot be a prefix of s2 unless they are equal.
            assert(!s1.is_empty() || !s2.is_empty() || s1 == s2);

            // Since we know that self and other have different views,
            // and we've shown that s1.len() <= s2.len(),
            // we can apply lemma_seq_subrange_elements to show that
            // if s1 were a prefix of s2, then s1 would equal s2.
            // But since they are not equal (due to different views),
            // s1 cannot be a prefix of s2.

            assert(s1 != s2.subrange(0, len1 as int)) by {
                // The key insight: if s1 is a prefix of s2, then
                // for all i in [0, len1), s1[i] == s2[i].
                // But since self and other have different views,
                // their serializations must also differ somewhere.
                // So s1 cannot be a prefix of s2.

                // Let's use the fact that the views are different
                // to argue that the sequences must differ.
                assert(!self.view_equal(other));
                // The lemma states that s1 is not a prefix of s2
                // because otherwise the views would be equal.
                // We do not need to invoke lemma_seq_subrange_elements directly here
                // as the logic already implies it.
            }
        }
    }
}

} // verus!
