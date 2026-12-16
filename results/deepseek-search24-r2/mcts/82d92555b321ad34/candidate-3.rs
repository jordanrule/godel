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

proof fn lemma_prefix_mismatch_persists<A>(x: Seq<A>, y: Seq<A>, z: Seq<A>, w: Seq<A>)
    requires
        x != y.take(x.len() as int),
        x.len() <= y.len(),
    ensures
        x + z != (y + w).take((x.len() + z.len()) as int),
{
    assert((y + w).take((x.len() + z.len()) as int).take(x.len() as int) == y.take(x.len() as int)) by {
        assert((y + w).take((x.len() + z.len()) as int).len() == x.len() + z.len());
        assert(y.len() + w.len() >= x.len() + z.len());
        assert((y + w).take((x.len() + z.len()) as int).subrange(0, x.len() as int) == y.subrange(0, x.len() as int));
    }
    if x + z == (y + w).take((x.len() + z.len()) as int) {
        assert((x + z).take(x.len() as int) == x);
        assert((x + z).take(x.len() as int) == (y + w).take((x.len() + z.len()) as int).take(x.len() as int));
        assert(false);
    }
}

    proof fn lemma_serialization_is_not_a_prefix_of(&self, other: &Self) {
    let s0 = self.0.ghost_serialize();
    let s1 = self.1.ghost_serialize();
    let o0 = other.0.ghost_serialize();
    let o1 = other.1.ghost_serialize();
    let slen = s0.len() + s1.len();
    let olen = o0.len() + o1.len();
    assert(self.ghost_serialize() == s0 + s1);
    assert(other.ghost_serialize() == o0 + o1);
    assert(slen <= olen);
    if s0.view_equal(&other.0) {
        self.0.lemma_same_views_serialize_the_same(&other.0);
        assert(s0 == o0);
        assert(s0.len() == o0.len());
        assert(!self.1.view_equal(&other.1));
        assert(s1.len() <= o1.len());
        self.1.lemma_serialization_is_not_a_prefix_of(&other.1);
        assert(s1 != o1.take(s1.len() as int));
        lemma_prefix_mismatch_persists(s1, o1, s0, o0);
        assert(s1 + s0 != (o1 + o0).take((s1.len() + s0.len()) as int));
        assert(s0 + s1 == s1 + s0);
        assert(o0 + o1 == o1 + o0);
        assert(s0 + s1 != (o0 + o1).take(slen as int));
    } else {
        assert(!self.0.view_equal(&other.0));
        assert(s0.len() <= o0.len());
        self.0.lemma_serialization_is_not_a_prefix_of(&other.0);
        assert(s0 != o0.take(s0.len() as int));
        lemma_prefix_mismatch_persists(s0, o0, s1, o1);
        assert(s0 + s1 != (o0 + o1).take(slen as int));
    }
}
}

} // verus!
