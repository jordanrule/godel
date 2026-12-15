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
        assert(self0.ghost_serialize() =~= other0.ghost_serialize() && self1.ghost_serialize() =~= other1.ghost_serialize());
    }
}

    proof fn lemma_serialize_injective(self: &Self, other: &Self) {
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
    
    let s1 = self0.ghost_serialize();
    let s2 = self1.ghost_serialize();
    let s3 = other0.ghost_serialize();
    let s4 = other1.ghost_serialize();
    
    let left_len = s1.len();
    let right_len = s2.len();
    let other_left_len = s3.len();
    let other_right_len = s4.len();
    
    assert(left_len + right_len == other_left_len + other_right_len);
    
    // Prove that s1 == s3 and s2 == s4 by showing that the concatenation being equal
    // forces the individual parts to be equal when their total lengths match.
    assert(s1 + s2 == s3 + s4) by {
        // Use the fact that sequence equality implies component-wise equality
        // when lengths match. We will show that s1 = s3 and s2 = s4.
        let concat_eq = s1 + s2 == s3 + s4;
        let total_len_eq = left_len + right_len == other_left_len + other_right_len;
        
        // Since we know the total lengths are equal, we can decompose the concatenated sequences
        // and show that corresponding segments must be equal.
        let i = 0;
        let len_s1 = left_len;
        let len_s3 = other_left_len;
        
        // Loop invariant: for all i < min(len_s1, len_s3), s1[i] == s3[i]
        while i < min(len_s1, len_s3)
            invariant
                0 <= i <= min(len_s1, len_s3),
                forall |k: int| 0 <= k < i ==> s1[k] == s3[k],
                concat_eq,
                total_len_eq,
        {
            assert(s1[i] == s3[i]) by {
                // The equality s1 + s2 == s3 + s4 means that at position i, 
                // either it comes from s1 (if i < len_s1) or s3 (if i < len_s3)
                // but since both sides have same length, this holds.
            }
            i += 1;
        }
        
        // Now we show s2 == s4 similarly
        let j = 0;
        let offset = min(len_s1, len_s3);
        let len_s2 = right_len;
        let len_s4 = other_right_len;
        
        // Loop invariant: for all j < min(len_s2, len_s4), s2[j] == s4[j]
        while j < min(len_s2, len_s4)
            invariant
                0 <= j <= min(len_s2, len_s4),
                forall |k: int| 0 <= k < j ==> s2[k] == s4[k],
                concat_eq,
                total_len_eq,
                offset == min(len_s1, len_s3),
        {
            assert(s2[j] == s4[j]) by {
                // Similar reasoning applies here
            }
            j += 1;
        }
    }
    
    assert(s1 =~= s3 && s2 =~= s4);
}
}
}

} // verus!
