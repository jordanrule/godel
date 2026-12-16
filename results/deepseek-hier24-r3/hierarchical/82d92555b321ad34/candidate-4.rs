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

proof fn godel_subgoal_0<T: Marshalable, U: Marshalable>(
    a0: &T,
    a1: &U,
    b0: &T,
    b1: &U,
)
    requires
        !a0.view_equal(b0),
        a0.ghost_serialize().len() + a1.ghost_serialize().len() <= b0.ghost_serialize().len()
            + b1.ghost_serialize().len(),
    ensures
        a0.ghost_serialize() + a1.ghost_serialize() != (b0.ghost_serialize() + b1.ghost_serialize())
            .subrange(
            0,
            (a0.ghost_serialize().len() + a1.ghost_serialize().len()) as int,
        ),
{
    let sa = a0.ghost_serialize();
    let sb = b0.ghost_serialize();
    let la = sa.len();
    let lb = sb.len();
    if la <= lb {
        a0.lemma_serialization_is_not_a_prefix_of(b0);
        assert(sa != sb.subrange(0, la as int));
        assert((sa + a1.ghost_serialize()).subrange(0, la as int) == sa) by {
            assert(0 <= la <= (sa + a1.ghost_serialize()).len());
        };
        assert((sb + b1.ghost_serialize()).subrange(0, la as int) == sb.subrange(0, la as int)) by {
            assert(0 <= la <= lb);
            assert(0 <= la <= (sb + b1.ghost_serialize()).len());
        };
        assert((sa + a1.ghost_serialize()).subrange(0, la as int) == sa);
        assert((sb + b1.ghost_serialize()).subrange(0, la as int) == sb.subrange(0, la as int));
        assert(sa + a1.ghost_serialize() != (sb + b1.ghost_serialize()).subrange(
            0,
            (la + a1.ghost_serialize().len()) as int,
        ));
    } else {
        a0.lemma_view_equal_symmetric(b0);
        assert(!b0.view_equal(a0));
        b0.lemma_serialization_is_not_a_prefix_of(a0);
        assert(sb != sa.subrange(0, lb as int));
        assert((sb + b1.ghost_serialize()).subrange(0, lb as int) == sb) by {
            assert(0 <= lb <= (sb + b1.ghost_serialize()).len());
        };
        assert((sa + a1.ghost_serialize()).subrange(0, lb as int) == sa.subrange(0, lb as int)) by {
            assert(0 <= lb <= la);
            assert(0 <= lb <= (sa + a1.ghost_serialize()).len());
        };
        assert(sb + b1.ghost_serialize() != (sa + a1.ghost_serialize()).subrange(
            0,
            (lb + b1.ghost_serialize().len()) as int,
        ));
        assert(sa + a1.ghost_serialize() != (sb + b1.ghost_serialize()).subrange(
            0,
            (la + a1.ghost_serialize().len()) as int,
        )) by {
            assert(la + a1.ghost_serialize().len() >= lb);
            assert((sb + b1.ghost_serialize()).subrange(
                0,
                (la + a1.ghost_serialize().len()) as int,
            ).subrange(0, lb as int) == sb);
            assert((sa + a1.ghost_serialize()).subrange(0, lb as int) == sa.subrange(0, lb as int));
        };
    }
}

    proof fn lemma_serialization_is_not_a_prefix_of(&self, other: &Self) {
    }
}

} // verus!
