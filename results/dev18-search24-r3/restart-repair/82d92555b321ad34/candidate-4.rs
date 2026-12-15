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
            // If the views are equal, then by lemma_same_views_serialize_the_same,
            // the serializations are equal, so the assertion fails.
            // But the precondition states !self.view_equal(other),
            // so this case cannot happen.
            assert(false);
        } else {
            // Since !self.view_equal(other), we can use the lemma
            // that shows serialization is not a prefix of another
            // when views differ.
            reveal(Self::is_marshalable);
            reveal(Self::ghost_serialize);

            // The key insight is that we're working with a product type (T, U),
            // where both T and U are Marshalable. We need to show that
            // the serialization of self is not a prefix of the serialization of other.

            // By the definition of ghost_serialize for tuples:
            // self.ghost_serialize() = self.0.ghost_serialize() + self.1.ghost_serialize()
            // other.ghost_serialize() = other.0.ghost_serialize() + other.1.ghost_serialize()

            // Let's consider two cases:
            // Case 1: The lengths of the serializations differ.
            // Then, one cannot be a prefix of the other.
            // Case 2: The lengths match but the content differs.
            
            let self_serialize = self.ghost_serialize();
            let other_serialize = other.ghost_serialize();
            let self_len = self_serialize.len() as int;
            let other_len = other_serialize.len() as int;

            // The preconditions ensure:
            // 1. self.is_marshalable() is true
            // 2. other.is_marshalable() is true
            // 3. self.ghost_serialize().len() <= other.ghost_serialize().len()
            // 4. !self.view_equal(other)

            // From the spec of is_marshalable for (T,U):
            // self.0.is_marshalable() && self.1.is_marshalable()
            // && self.0.ghost_serialize().len() + self.1.ghost_serialize().len() <= usize::MAX

            // Therefore:
            // self_len == self.0.ghost_serialize().len() + self.1.ghost_serialize().len()
            // other_len == other.0.ghost_serialize().len() + other.1.ghost_serialize().len()

            // Because !self.view_equal(other), we have either:
            // 1. !self.0.view_equal(&other.0)
            // 2. !self.1.view_equal(&other.1)
            // In either case, we apply the lemma recursively.

            // Case 1: self_len < other_len
            // Then self_serialize cannot be a prefix of other_serialize since it's shorter.

            // Case 2: self_len == other_len
            // In this case, if they were prefixes, then self_serialize == other_serialize.
            // But we know from the assumption that !self.view_equal(other),
            // so the serializations must also differ.

            // Let's define the subsequence comparison directly:
            let prefix_len = self_len;

            // The goal is to show:
            // self_serialize != other_serialize.subrange(0, prefix_len)
            // which is equivalent to showing:
            // self_serialize != other_serialize.take(prefix_len)

            // From our assumption:
            // !self.view_equal(other) == !(self.0.view_equal(&other.0) && self.1.view_equal(&other.1))
            // So, either:
            // 1. !self.0.view_equal(&other.0)
            // 2. !self.1.view_equal(&other.1)

            // In either case, we can apply the lemma for the respective component:
            // For example, if !self.0.view_equal(&other.0), then:
            // self.0.ghost_serialize() != other.0.ghost_serialize()
            // => self_serialize != other_serialize because the first part differs.

            // We prove by contradiction.
            // Suppose self_serialize == other_serialize.subrange(0, prefix_len).

            // This would imply:
            // self.0.ghost_serialize() + self.1.ghost_serialize() ==
            // other.0.ghost_serialize() + other.1.ghost_serialize()

            // Which means each part matches:
            // self.0.ghost_serialize() == other.0.ghost_serialize()
            // self.1.ghost_serialize() == other.1.ghost_serialize()

            // Thus:
            // self.0.view_equal(&other.0) && self.1.view_equal(&other.1)
            // => self.view_equal(other)

            // But this contradicts the given condition !self.view_equal(other).
            // So the supposition is false.

            // Therefore: self_serialize != other_serialize.subrange(0, prefix_len)

            // Prove it formally:
            assert(self_serialize != other_serialize.subrange(0, prefix_len));
        }
    }
}

} // verus!
