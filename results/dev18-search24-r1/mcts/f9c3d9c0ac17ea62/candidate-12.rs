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

proof fn lemma_lengths_determine_split(
    self_0: &T,
    self_1: &U,
    other_0: &T,
    other_1: &U,
) 
    requires
        self_0.is_marshalable(),
        self_1.is_marshalable(),
        other_0.is_marshalable(),
        other_1.is_marshalable(),
        self_0.ghost_serialize().len() + self_1.ghost_serialize().len() == other_0.ghost_serialize().len() + other_1.ghost_serialize().len(),
    ensures
        self_0.ghost_serialize().len() == other_0.ghost_serialize().len(),
        self_1.ghost_serialize().len() == other_1.ghost_serialize().len(),
{
    reveal(Seq::len);
    reveal(Seq::len);
    reveal(Seq::len);
    reveal(Seq::len);
    assert(self_0.ghost_serialize().len() + self_1.ghost_serialize().len() == other_0.ghost_serialize().len() + other_1.ghost_serialize().len() ==> self_0.ghost_serialize().len() == other_0.ghost_serialize().len() && self_1.ghost_serialize().len() == other_1.ghost_serialize().len());
}

proof fn lemma_lengths_determine_split(
    self_0: &T,
    self_1: &U,
    other_0: &T,
    other_1: &U,
) 
    requires
        self_0.is_marshalable(),
        self_1.is_marshalable(),
        other_0.is_marshalable(),
        other_1.is_marshalable(),
        self_0.ghost_serialize().len() + self_1.ghost_serialize().len() == other_0.ghost_serialize().len() + other_1.ghost_serialize().len(),
    ensures
        self_0.ghost_serialize().len() == other_0.ghost_serialize().len(),
        self_1.ghost_serialize().len() == other_1.ghost_serialize().len(),
{
    reveal(Seq::len);
    reveal(Seq::len);
    reveal(Seq::len);
    reveal(Seq::len);
    assert(self_0.ghost_serialize().len() + self_1.ghost_serialize().len() == other_0.ghost_serialize().len() + other_1.ghost_serialize().len() ==> self_0.ghost_serialize().len() == other_0.ghost_serialize().len() && self_1.ghost_serialize().len() == other_1.ghost_serialize().len());
}

proof fn lemma_lengths_determine_split(
    self_0: &T,
    self_1: &U,
    other_0: &T,
    other_1: &U,
) 
    requires
        self_0.is_marshalable(),
        self_1.is_marshalable(),
        other_0.is_marshalable(),
        other_1.is_marshalable(),
        self_0.ghost_serialize().len() + self_1.ghost_serialize().len() == other_0.ghost_serialize().len() + other_1.ghost_serialize().len(),
    ensures
        self_0.ghost_serialize().len() == other_0.ghost_serialize().len(),
        self_1.ghost_serialize().len() == other_1.ghost_serialize().len(),
{
    reveal(Seq::len);
    reveal(Seq::len);
    reveal(Seq::len);
    reveal(Seq::len);
    assert(self_0.ghost_serialize().len() + self_1.ghost_serialize().len() == other_0.ghost_serialize().len() + other_1.ghost_serialize().len() ==> self_0.ghost_serialize().len() == other_0.ghost_serialize().len() && self_1.ghost_serialize().len() == other_1.ghost_serialize().len());
}

    proof fn lemma_serialize_injective(self: &Self, other: &Self) {
    if self.0.is_marshalable() && self.1.is_marshalable() && other.0.is_marshalable() && other.1.is_marshalable() {
        let ser_self = self.ghost_serialize();
        let ser_other = other.ghost_serialize();
        assert(ser_self == ser_other ==> ser_self.len() == ser_other.len());
        assert(ser_self.len() == ser_other.len() ==> self.0.ghost_serialize().len() + self.1.ghost_serialize().len() == other.0.ghost_serialize().len() + other.1.ghost_serialize().len());
        
        lemma_lengths_determine_split(&self.0, &self.1, &other.0, &other.1);
        
        // We now know that the lengths match, so we can split the serialization
        let left_len = self.0.ghost_serialize().len();
        let right_len = self.1.ghost_serialize().len();
        let other_left_len = other.0.ghost_serialize().len();
        let other_right_len = other.1.ghost_serialize().len();

        assert(left_len == other_left_len);
        assert(right_len == other_right_len);

        let prefix_self = ser_self.subrange(0, left_len as int);
        let suffix_self = ser_self.subrange(left_len as int, ser_self.len() as int);
        let prefix_other = ser_other.subrange(0, other_left_len as int);
        let suffix_other = ser_other.subrange(other_left_len as int, ser_other.len() as int);

        assert(prefix_self == prefix_other);
        assert(suffix_self == suffix_other);

        // Now we apply injectivity on the first component
        self.0.lemma_serialize_injective(&other.0);
        // And the second component
        self.1.lemma_serialize_injective(&other.1);

        // The view equality follows from both components being equal
        assert(self.0.view_equal(&other.0));
        assert(self.1.view_equal(&other.1));
        assert(self.view_equal(other));
    }
}
}

} // verus!
