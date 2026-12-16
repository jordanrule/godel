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

proof fn godel_subgoal_1<A>(
    a: Seq<A>,
    b: Seq<A>,
    c: Seq<A>,
    d: Seq<A>,
)
    requires
        a.len() + b.len() <= c.len() + d.len(),
        a + b == (c + d).subrange(0, a.len() + b.len()),
    ensures
        (a.len() <= c.len() ==> a == c.subrange(0, a.len()))
            && (c.len() <= a.len() ==> c == a.subrange(0, c.len()))
            && (a == c ==> b == d.subrange(0, b.len())),
{
    let n = a.len();
    let m = b.len();
    let p = c.len();
    let q = d.len();

    assert(n + m <= p + q);

    if n <= p {
        assert forall |i: int| 0 <= i < n implies a[i] == c.subrange(0, n)[i] by {
            assert((a + b)[i] == a[i]);
            assert((c + d).subrange(0, n + m)[i] == (c + d)[i]);
            assert((c + d)[i] == c[i]);
            assert(c.subrange(0, n)[i] == c[i]);
        }
        assert(a =~= c.subrange(0, n));
    }

    if p <= n {
        assert forall |i: int| 0 <= i < p implies c[i] == a.subrange(0, p)[i] by {
            assert((a + b)[i] == a[i]);
            assert((c + d).subrange(0, n + m)[i] == (c + d)[i]);
            assert((c + d)[i] == c[i]);
            assert(a.subrange(0, p)[i] == a[i]);
        }
        assert(c =~= a.subrange(0, p));
    }

    if a == c {
        assert(n == p);
        assert(m <= q);
        assert forall |j: int| 0 <= j < m implies b[j] == d.subrange(0, m)[j] by {
            assert((a + b)[n + j] == b[j]);
            assert((c + d).subrange(0, n + m)[n + j] == (c + d)[n + j]);
            assert((c + d)[n + j] == d[j]);
            assert(d.subrange(0, m)[j] == d[j]);
        }
        assert(b =~= d.subrange(0, m));
    }
}

    proof fn lemma_serialization_is_not_a_prefix_of(&self, other: &Self) {
    }
}

} // verus!
