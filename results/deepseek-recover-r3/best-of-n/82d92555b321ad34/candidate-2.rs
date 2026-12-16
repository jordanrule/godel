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

proof fn lemma_prefix_cancel<A>(a: Seq<A>, b: Seq<A>, c: Seq<A>, d: Seq<A>)
    requires
        a.len() + b.len() <= (c + d).len(),
        a + b == (c + d).subrange(0, a.len() + b.len()),
    ensures
        a.len() <= c.len() ==> a == c.take(a.len()),
        c.len() <= a.len() ==> c == a.take(c.len()),
        a == c ==> b == d.take(b.len()),
{
    if a.len() <= c.len() {
        assert(a =~= c.take(a.len()));
    }
    if c.len() <= a.len() {
        assert(c =~= a.take(c.len()));
    }
    if a == c {
        assert(b =~= d.take(b.len()));
    }
}

    proof fn lemma_serialization_is_not_a_prefix_of(&self, other: &Self) {
    let a = self.0.ghost_serialize();
    let b = self.1.ghost_serialize();
    let c = other.0.ghost_serialize();
    let d = other.1.ghost_serialize();
    let s = self.ghost_serialize();
    let o = other.ghost_serialize();
    let n = s.len() as int;
    assert(s == a + b);
    assert(o == c + d);
    assert(o.subrange(0, n) == (c + d).subrange(0, n));
    if a.len() <= c.len() {
        if a != c.take(a.len()) {
            self.0.lemma_serialization_is_not_a_prefix_of(&other.0);
        }
        assert(a == c.take(a.len()));
    } else {
        if c != a.take(c.len()) {
            other.0.lemma_serialization_is_not_a_prefix_of(&self.0);
        }
        assert(c == a.take(c.len()));
    }
    if a == c {
        if b.len() <= d.len() {
            if b != d.take(b.len()) {
                self.1.lemma_serialization_is_not_a_prefix_of(&other.1);
            }
            assert(b == d.take(b.len()));
        } else {
            if d != b.take(d.len()) {
                other.1.lemma_serialization_is_not_a_prefix_of(&self.1);
            }
            assert(d == b.take(d.len()));
        }
    }
    lemma_prefix_cancel(a, b, c, d);
    assert(s != o.subrange(0, n));
}
}

} // verus!
