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

proof fn godel_subgoal_0<T: Marshalable, U: Marshalable>(a0: &T, a1: &U, b0: &T, b1: &U)
    requires
        a0.is_marshalable(),
        a1.is_marshalable(),
        b0.is_marshalable(),
        b1.is_marshalable(),
        a0.ghost_serialize() + a1.ghost_serialize() == b0.ghost_serialize() + b1.ghost_serialize(),
        a0.ghost_serialize().len() + a1.ghost_serialize().len() <= usize::MAX,
    ensures
        a0.view_equal(b0) && a1.view_equal(b1),
{
    let sa0 = a0.ghost_serialize();
    let sa1 = a1.ghost_serialize();
    let sb0 = b0.ghost_serialize();
    let sb1 = b1.ghost_serialize();

    if sa0.len() <= sb0.len() {
        a0.lemma_serialization_is_not_a_prefix_of(b0);
        assert(sa0 == sb0.subrange(0, sa0.len() as int));
        a0.lemma_serialize_injective(b0);
    } else {
        b0.lemma_serialization_is_not_a_prefix_of(a0);
        assert(sb0 == sa0.subrange(0, sb0.len() as int));
        b0.lemma_serialize_injective(a0);
    }
    assert(a0.view_equal(b0));

    assert(sa0 + sa1 == sb0 + sb1);
    assert(sa1 == sa0 + sa1).subrange(sa0.len() as int, (sa0 + sa1).len() as int));
    assert(sb1 == (sb0 + sb1).subrange(sb0.len() as int, (sb0 + sb1).len() as int));
    assert(sa0.len() == sb0.len());
    assert(sa1 == sb1);
    a1.lemma_serialize_injective(b1);
    assert(a1.view_equal(b1));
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

    proof fn lemma_serialize_injective(self: &Self, other: &Self) {
    }
}

} // verus!
