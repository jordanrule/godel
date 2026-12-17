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

    proof fn lemma_serialize_injective(self: &Self, other: &Self) {
if !self.view_equal(other) {
    assert(self.ghost_serialize().len() == other.ghost_serialize().len());
    assert(self.ghost_serialize().len() <= other.ghost_serialize().len());
    self.lemma_serialization_is_not_a_prefix_of(other);
    godel_subgoal_0(other.ghost_serialize());
    assert(self.ghost_serialize().len() as int == other.ghost_serialize().len() as int);
    assert(other.ghost_serialize().subrange(0, self.ghost_serialize().len() as int)
        == other.ghost_serialize().subrange(0, other.ghost_serialize().len() as int));
    assert(other.ghost_serialize().subrange(0, self.ghost_serialize().len() as int)
        == other.ghost_serialize());
    assert(self.ghost_serialize() != other.ghost_serialize().subrange(
        0,
        self.ghost_serialize().len() as int,
    ));
    assert(false);
}
}
}


proof fn godel_subgoal_0(s: Seq<u8>)
    ensures
        s.subrange(0, s.len() as int) == s,
{
    assert(s.subrange(0, s.len() as int).len() == s.len());
    assert forall|i: int| 0 <= i < s.len() implies s.subrange(0, s.len() as int)[i] == s[i] by {
    }
    assert(s.subrange(0, s.len() as int) =~= s);
}

proof fn godel_subgoal_1<T: Marshalable>(a: &T, b: &T)
    requires
        a.ghost_serialize() == b.ghost_serialize(),
    ensures
        a.view_equal(b),
{
    if !a.view_equal(b) {
        assert(a.ghost_serialize().len() == b.ghost_serialize().len());
        assert(a.ghost_serialize().len() <= b.ghost_serialize().len());
        a.lemma_serialization_is_not_a_prefix_of(b);
        godel_subgoal_0(b.ghost_serialize());
        assert(a.ghost_serialize().len() as int == b.ghost_serialize().len() as int);
        assert(b.ghost_serialize().subrange(0, a.ghost_serialize().len() as int)
            == b.ghost_serialize().subrange(0, b.ghost_serialize().len() as int));
        assert(b.ghost_serialize().subrange(0, a.ghost_serialize().len() as int)
            == b.ghost_serialize());
        assert(a.ghost_serialize() != b.ghost_serialize().subrange(
            0,
            a.ghost_serialize().len() as int,
        ));
        assert(false);
    }
}

proof fn godel_subgoal_2<T: Marshalable, U: Marshalable>(a: &(T, U), b: &(T, U))
    requires
        a.ghost_serialize() == b.ghost_serialize(),
    ensures
        a.view_equal(b),
{
    godel_subgoal_1(a, b);
}
} // verus!
