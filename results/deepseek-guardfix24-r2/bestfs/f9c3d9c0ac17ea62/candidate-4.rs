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

proof fn lemma_serialize_injective_tuple<T: Marshalable, U: Marshalable>(
    a: &T,
    b: &T,
    c: &U,
    d: &U,
)
    requires
        a.is_marshalable(),
        b.is_marshalable(),
        c.is_marshalable(),
        d.is_marshalable(),
        a.ghost_serialize() + c.ghost_serialize() == b.ghost_serialize() + d.ghost_serialize(),
    ensures
        a.ghost_serialize() == b.ghost_serialize(),
        c.ghost_serialize() == d.ghost_serialize(),
{
    let sa = a.ghost_serialize();
    let sb = b.ghost_serialize();
    let sc = c.ghost_serialize();
    let sd = d.ghost_serialize();
    if sa.len() <= sb.len() {
        if sa != sb {
            a.lemma_serialization_is_not_a_prefix_of(b);
            assert(sa != sb.subrange(0, sa.len() as int));
            assert(sa + sc == sb + sd);
            assert(sb.subrange(0, sa.len() as int) == sa);
        }
        assert(sa == sb);
    } else {
        if sb != sa {
            b.lemma_serialization_is_not_a_prefix_of(a);
            assert(sb != sa.subrange(0, sb.len() as int));
            assert(sa + sc == sb + sd);
            assert(sa.subrange(0, sb.len() as int) == sb);
        }
        assert(sa == sb);
    }
    assert(sa == sb);
    assert(sc == sd);
}

    proof fn lemma_serialize_injective(self: &Self, other: &Self) {
    lemma_serialize_injective_tuple::<T, U>(&self.0, &other.0, &self.1, &other.1);
    self.0.lemma_serialize_injective(&other.0);
    self.1.lemma_serialize_injective(&other.1);
}
}

} // verus!
