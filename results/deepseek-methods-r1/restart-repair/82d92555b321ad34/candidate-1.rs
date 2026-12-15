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
let s0 = self.0.ghost_serialize();
    let s1 = self.1.ghost_serialize();
    let t0 = other.0.ghost_serialize();
    let t1 = other.1.ghost_serialize();
    let total = (s0 + s1).len() as int;

    if !self.0.view_equal(&other.0) {
        if s0.len() <= t0.len() {
            self.0.lemma_serialization_is_not_a_prefix_of(&other.0);
            let k = s0.len() as int;
            assert(s0 != t0.subrange(0, k));
            if (s0 + s1) == (t0 + t1).subrange(0, total) {
                assert((s0 + s1).subrange(0, k) == (t0 + t1).subrange(0, total).subrange(0, k));
                assert((s0 + s1).subrange(0, k) =~= s0);
                assert((t0 + t1).subrange(0, total).subrange(0, k) =~= (t0 + t1).subrange(0, k));
                assert((t0 + t1).subrange(0, k) =~= t0.subrange(0, k));
                assert(false);
            }
        } else {
            self.0.lemma_view_equal_symmetric(&other.0);
            assert(!other.0.view_equal(&self.0));
            other.0.lemma_serialization_is_not_a_prefix_of(&self.0);
            let k = t0.len() as int;
            assert(t0 != s0.subrange(0, k));
            if (s0 + s1) == (t0 + t1).subrange(0, total) {
                assert((s0 + s1).subrange(0, k) == (t0 + t1).subrange(0, total).subrange(0, k));
                assert((s0 + s1).subrange(0, k) =~= s0.subrange(0, k));
                assert((t0 + t1).subrange(0, total).subrange(0, k) =~= (t0 + t1).subrange(0, k));
                assert((t0 + t1).subrange(0, k) =~= t0);
                assert(false);
            }
        }
    } else {
        assert(self.0.view_equal(&other.0));
        assert(!self.1.view_equal(&other.1));
        self.0.lemma_same_views_serialize_the_same(&other.0);
        assert(s0 == t0);
        assert(s1.len() <= t1.len());
        self.1.lemma_serialization_is_not_a_prefix_of(&other.1);
        let k = s0.len() as int;
        let e = s1.len() as int;
        assert(s1 != t1.subrange(0, e));
        if (s0 + s1) == (t0 + t1).subrange(0, total) {
            assert((s0 + s1).subrange(k, total) == (t0 + t1).subrange(0, total).subrange(k, total));
            assert((s0 + s1).subrange(k, total) =~= s1);
            assert((t0 + t1).subrange(0, total).subrange(k, total) =~= (t0 + t1).subrange(k, total));
            assert((t0 + t1).subrange(k, total) =~= t1.subrange(0, e));
            assert(false);
        }
    }

    assert(self.ghost_serialize() != other.ghost_serialize().subrange(
        0,
        self.ghost_serialize().len() as int,
    ));
}
}

} // verus!
