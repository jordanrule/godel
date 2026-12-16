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

proof fn lemma_prefix_cancellation<T>(a: Seq<T>, b: Seq<T>, c: Seq<T>, d: Seq<T>)
    requires
        a + b == (c + d).subrange(0, a.len() + b.len()),
        a.len() <= c.len(),
    ensures
        a == c.subrange(0, a.len()),
{
    let l = a.len();
    assert((c + d).subrange(0, l + b.len()) == (c + d).take(l + b.len()));
    assert((c + d).take(l + b.len()) == c.take(l + b.len()) + d);
    assert(c.take(l + b.len()) == c.take(l) + c.subrange(l, l + b.len()));
    assert(a + b == c.take(l) + (c.subrange(l, l + b.len()) + d));
    assert(a + b == c.take(l) + (c.subrange(l, l + b.len()) + d));
    assert(a == (a + b).take(l));
    assert((a + b).take(l) == (c.take(l) + (c.subrange(l, l + b.len()) + d)).take(l));
    assert((c.take(l) + (c.subrange(l, l + b.len()) + d)).take(l) == c.take(l));
    assert(a == c.take(l));
    assert(c.take(l) == c.subrange(0, l));
}

    proof fn lemma_serialization_is_not_a_prefix_of(&self, other: &Self) {
    let a = self.0.ghost_serialize();
    let b = self.1.ghost_serialize();
    let c = other.0.ghost_serialize();
    let d = other.1.ghost_serialize();
    if !self.0.view_equal(&other.0) {
        if a.len() <= c.len() {
            self.0.lemma_serialization_is_not_a_prefix_of(&other.0);
            lemma_prefix_cancellation(a, b, c, d);
            assert(self.ghost_serialize() != other.ghost_serialize().subrange(0, self.ghost_serialize().len() as int));
        } else {
            assert(self.ghost_serialize().len() > other.ghost_serialize().len() || c.len() < a.len());
            assert(other.ghost_serialize().subrange(0, self.ghost_serialize().len() as int).len() == other.ghost_serialize().len());
            assert(self.ghost_serialize() != other.ghost_serialize().subrange(0, self.ghost_serialize().len() as int));
        }
    } else if !self.1.view_equal(&other.1) {
        self.0.lemma_same_views_serialize_the_same(&other.0);
        assert(a == c);
        if b.len() <= d.len() {
            self.1.lemma_serialization_is_not_a_prefix_of(&other.1);
            assert(b != d.subrange(0, b.len() as int));
            assert(self.ghost_serialize() != other.ghost_serialize().subrange(0, self.ghost_serialize().len() as int));
        } else {
            assert(other.ghost_serialize().subrange(0, self.ghost_serialize().len() as int).len() == other.ghost_serialize().len());
            assert(self.ghost_serialize() != other.ghost_serialize().subrange(0, self.ghost_serialize().len() as int));
        }
    } else {
        assert(self.0.view_equal(&other.0));
        assert(self.1.view_equal(&other.1));
        assert(self.view_equal(other));
        assert(false);
    }
}
}

} // verus!
