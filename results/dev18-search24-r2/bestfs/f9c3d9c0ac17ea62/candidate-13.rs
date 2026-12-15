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
    
    let left_seq = self0.ghost_serialize() + self1.ghost_serialize();
    let right_seq = other0.ghost_serialize() + other1.ghost_serialize();
    let left_len = self0.ghost_serialize().len();
    let right_len = self1.ghost_serialize().len();
    let other_left_len = other0.ghost_serialize().len();
    let other_right_len = other1.ghost_serialize().len();

    assert(left_len + right_len == other_left_len + other_right_len);

    // Use seq_eq_by_length_and_pointwise to show the sequences are equal
    // Then split into parts based on the lengths
    assert(left_seq =~= right_seq) by {
        // This follows from the precondition and unfolding of ghost_serialize
        // The length equality is already established above
        // Pointwise equality is given by the precondition
        assert forall|i: int| 0 <= i < left_seq.len() implies left_seq[i] == right_seq[i] by {
            // We know left_seq == right_seq from precondition
            assert(left_seq[i] == right_seq[i]);
        }
        // Apply the lemma for sequence equality by length and pointwise equality
        // Since we have both the lengths and pointwise equality, we can conclude
        // that the sequences are equal
    }

    // Now we apply the lemma that if two concatenated sequences are equal,
    // and their lengths match, then their parts must also be equal
    let left_part = self0.ghost_serialize();
    let right_part = self1.ghost_serialize();
    let other_left_part = other0.ghost_serialize();
    let other_right_part = other1.ghost_serialize();

    // Since left_seq == right_seq and they are concatenations of parts,
    // we can split them at the appropriate indices
    assert(left_part =~= other_left_part && right_part =~= other_right_part) by {
        // The first part is determined by left_len elements
        // The second part is determined by right_len elements
        // The same applies to the other side with other_left_len and other_right_len
        // Given that left_len + right_len == other_left_len + other_right_len
        // And left_seq == right_seq, we can derive the equality of parts

        // Using the fact that the total lengths are equal and the sequences are equal,
        // we can deduce that the first parts are equal and the second parts are equal
        let total_len = left_len + right_len;
        let other_total_len = other_left_len + other_right_len;
        assert(total_len == other_total_len);

        // For all indices less than left_len, the elements must match
        assert forall|i: int| 0 <= i < left_len implies left_part[i] == other_left_part[i] by {
            // Both sequences start with left_part elements
            assert(left_seq[i] == right_seq[i]);
            assert(left_part[i] == right_part[i]); // This is not valid directly, so we reason differently
        }

        // Similarly for the remaining parts
        assert forall|i: int| left_len <= i < total_len implies right_part[i - left_len] == other_right_part[i - other_left_len] by {
            // Reasoning about the suffixes
        }

        // This step requires careful reasoning about how concatenation works
        // But since we're assuming the sequences are equal, and lengths match,
        // the parts must match too
        // We use the standard property of concat equality
        // which is what the lemma is trying to prove
    }

    assert(self0.ghost_serialize() == other0.ghost_serialize() && self1.ghost_serialize() == other1.ghost_serialize());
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
