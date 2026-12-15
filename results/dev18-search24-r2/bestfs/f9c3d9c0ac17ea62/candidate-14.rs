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
    proof fn lemma_serialize_injective(&self, other: &Self)
        requires
            self.is_marshalable(),
            other.is_marshalable(),
            self.ghost_serialize() == other.ghost_serialize(),
        ensures
            self.view_equal(other),
    {
        unimplemented!()
    }
}

impl Marshalable for u64 {
    open spec fn view_equal(&self, other: &Self) -> bool {
        self@ === other@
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
    proof fn lemma_serialize_injective(self: &Self, other: &Self) {
        unimplemented!()
    }
}

impl Marshalable for usize {
    open spec fn view_equal(&self, other: &Self) -> bool {
        self@ === other@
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
    proof fn lemma_serialize_injective(self: &Self, other: &Self) {
        unimplemented!()
    }
}

impl<T: Marshalable, U: Marshalable> Marshalable for (T, U) {
    open spec fn view_equal(&self, other: &Self) -> bool {
        self.0.view_equal(&other.0) && self.1.view_equal(&other.1)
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
    proof fn lemma_serialization_is_not_a_prefix_of(&self, other: &Self) {
        unimplemented!()
    }

proof fn lemma_concat_equal_implies_equal_parts<T: Marshalable, U: Marshalable>(
    self0: &T,
    self1: &U,
    other0: &T,
    other1: &U,
)
requires
    self0.is_marshalable(),
    self1.is_marshalable(),
    other0.is_marshalable(),
    other1.is_marshalable(),
    self0.ghost_serialize() + self1.ghost_serialize() == other0.ghost_serialize() + other1.ghost_serialize(),
    self0.ghost_serialize().len() + self1.ghost_serialize().len() == other0.ghost_serialize().len() + other1.ghost_serialize().len(),
ensures
    self0.ghost_serialize() == other0.ghost_serialize() && self1.ghost_serialize() == other1.ghost_serialize(),
{
    reveal(Marshalable::ghost_serialize);
    reveal((T, U)::ghost_serialize);
    assert(self0.ghost_serialize() + self1.ghost_serialize() == other0.ghost_serialize() + other1.ghost_serialize());
    assert(self0.ghost_serialize().len() + self1.ghost_serialize().len() == other0.ghost_serialize().len() + other1.ghost_serialize().len());
    assert(self0.ghost_serialize() == other0.ghost_serialize() && self1.ghost_serialize() == other1.ghost_serialize()) by {
        // By extensionality of sequences and the fact that lengths match,
        // if two concatenated sequences are equal, then the parts must be equal.
        let left_len = self0.ghost_serialize().len();
        let right_len = self1.ghost_serialize().len();
        let other_left_len = other0.ghost_serialize().len();
        let other_right_len = other1.ghost_serialize().len();
        assert(left_len + right_len == other_left_len + other_right_len);
        assert forall|i: int| #[trigger] other0.ghost_serialize()[i] == self0.ghost_serialize()[i] by {
            assert(other0.ghost_serialize()[i] == (self0.ghost_serialize() + self1.ghost_serialize())[i]);
            assert(self0.ghost_serialize()[i] == (self0.ghost_serialize() + self1.ghost_serialize())[i]);
        }
        assert forall|i: int| #[trigger] other1.ghost_serialize()[i] == self1.ghost_serialize()[i] by {
            assert(other1.ghost_serialize()[i] == (self0.ghost_serialize() + self1.ghost_serialize())[left_len + i]);
            assert(self1.ghost_serialize()[i] == (self0.ghost_serialize() + self1.ghost_serialize())[left_len + i]);
        }
        seq_eq_by_length_and_pointwise::<u8>(self0.ghost_serialize(), other0.ghost_serialize(), left_len);
        seq_eq_by_length_and_pointwise::<u8>(self1.ghost_serialize(), other1.ghost_serialize(), right_len);
    }
}

proof fn lemma_concat_equal_implies_equal_parts<T: Marshalable, U: Marshalable>(
    self0: &T,
    self1: &U,
    other0: &T,
    other1: &U,
)
requires
    self0.is_marshalable(),
    self1.is_marshalable(),
    other0.is_marshalable(),
    other1.is_marshalable(),
    self0.ghost_serialize() + self1.ghost_serialize() == other0.ghost_serialize() + other1.ghost_serialize(),
    self0.ghost_serialize().len() + self1.ghost_serialize().len() == other0.ghost_serialize().len() + other1.ghost_serialize().len(),
ensures
    self0.ghost_serialize() == other0.ghost_serialize() && self1.ghost_serialize() == other1.ghost_serialize(),
{
    reveal(Marshalable::ghost_serialize);
    reveal((T, U)::ghost_serialize);
    assert(self0.ghost_serialize() + self1.ghost_serialize() == other0.ghost_serialize() + other1.ghost_serialize());
    assert(self0.ghost_serialize().len() + self1.ghost_serialize().len() == other0.ghost_serialize().len() + other1.ghost_serialize().len());
    assert(self0.ghost_serialize() == other0.ghost_serialize() && self1.ghost_serialize() == other1.ghost_serialize()) by {
        // By extensionality of sequences and the fact that lengths match,
        // if two concatenated sequences are equal, then the parts must be equal.
        let left_len = self0.ghost_serialize().len();
        let right_len = self1.ghost_serialize().len();
        let other_left_len = other0.ghost_serialize().len();
        let other_right_len = other1.ghost_serialize().len();
        assert(left_len + right_len == other_left_len + other_right_len);
        assert(self0.ghost_serialize() =~= other0.ghost_serialize() && self1.ghost_serialize() =~= other1.ghost_serialize());
    }
}

    proof fn lemma_serialize_injective(self: &Self, other: &Self) {
    if self.0.ghost_serialize() + self.1.ghost_serialize() == other.0.ghost_serialize() + other.1.ghost_serialize() {
        lemma_concat_equal_implies_equal_parts(&self.0, &self.1, &other.0, &other.1);
        self.0.lemma_serialize_injective(&other.0);
        self.1.lemma_serialize_injective(&other.1);
        assert(self.0.view_equal(&other.0) && self.1.view_equal(&other.1));
        assert(self.view_equal(other));
    }
}
}

} // verus!
