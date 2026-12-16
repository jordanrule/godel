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
        a0.ghost_serialize().len() + a1.ghost_serialize().len()
            <= b0.ghost_serialize().len() + b1.ghost_serialize().len(),
    ensures
        a0.ghost_serialize() + a1.ghost_serialize()
            != (b0.ghost_serialize() + b1.ghost_serialize()).subrange(
                0,
                (a0.ghost_serialize().len() + a1.ghost_serialize().len()) as int,
            ),
{
    let x = a0.ghost_serialize();
    let y = a1.ghost_serialize();
    let p = b0.ghost_serialize();
    let q = b1.ghost_serialize();
    let n: int = (x.len() + y.len()) as int;
    let target = (p + q).subrange(0, n);

    if x.len() <= p.len() {
        a0.lemma_serialization_is_not_a_prefix_of(b0);
        if x + y == target {
            assert forall|i: int|
                0 <= i < x.len() implies #[trigger] x[i] == p.subrange(0, x.len() as int)[i]
            by {
                assert((x + y)[i] == x[i]);
                assert((x + y)[i] == target[i]);
                assert(target[i] == (p + q)[i]);
                assert((p + q)[i] == p[i]);
                assert(p.subrange(0, x.len() as int)[i] == p[i]);
            };
            assert(x =~= p.subrange(0, x.len() as int));
            assert(false);
        }
    } else {
        a0.lemma_view_equal_symmetric(b0);
        b0.lemma_serialization_is_not_a_prefix_of(a0);
        if x + y == target {
            assert forall|i: int|
                0 <= i < p.len() implies #[trigger] p[i] == x.subrange(0, p.len() as int)[i]
            by {
                assert((x + y)[i] == x[i]);
                assert((x + y)[i] == target[i]);
                assert(target[i] == (p + q)[i]);
                assert((p + q)[i] == p[i]);
                assert(x.subrange(0, p.len() as int)[i] == x[i]);
            };
            assert(p =~= x.subrange(0, p.len() as int));
            assert(false);
        }
    }
}

    proof fn lemma_serialization_is_not_a_prefix_of(&self, other: &Self) {
    }
}

} // verus!
