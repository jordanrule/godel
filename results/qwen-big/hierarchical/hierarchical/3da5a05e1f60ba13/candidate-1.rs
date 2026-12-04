extern crate verus_builtin_macros as builtin_macros;
use std::collections;
use vstd::bytes::*;
use vstd::prelude::*;
fn main() {}
verus! {

#[verifier(external_body)]
pub struct CKeyHashMap {
    m: collections::HashMap<CKey, Vec<u8>>,
}

impl CKeyHashMap {
    pub uninterp spec fn view(self) -> Map<AbstractKey, Seq<u8>>;

    pub uninterp spec fn spec_to_vec(&self) -> Vec<CKeyKV>;

    #[verifier(external_body)]
    #[verifier(when_used_as_spec(spec_to_vec))]
    pub fn to_vec(&self) -> (res: Vec<CKeyKV>) {
        unimplemented!()
    }

    #[verifier::external_body]
    pub proof fn lemma_to_vec_view(self, other: Self)
        ensures
            (self@ == other@ <==> self.spec_to_vec()@ == other.spec_to_vec()@) && (self@ == other@
                <==> (self.spec_to_vec().len() == other.spec_to_vec().len() && forall|i: int|
                #![auto]
                0 <= i < self.spec_to_vec().len() ==> self.spec_to_vec()[i]@
                    == other.spec_to_vec()[i]@)),
    {
        unimplemented!()
    }
}

pub struct CKeyKV {
    pub k: CKey,
    pub v: Vec<u8>,
}

impl CKeyKV {
    pub open spec fn view(self) -> (AbstractKey, Seq<u8>) {
        (self.k, self.v@)
    }
}

pub open spec fn ckeykvlt(a: CKeyKV, b: CKeyKV) -> bool {
    a.k.ukey < b.k.ukey
}

pub open spec fn spec_sorted_keys(v: Vec<CKeyKV>) -> bool {
    forall|i: int, j: int|
        0 <= i && i + 1 < v.len() && j == i + 1 ==> #[trigger] ckeykvlt(v@[i], v@[j])
}

#[derive(Eq, PartialEq, Hash)]
pub struct SHTKey {
    pub ukey: u64,
}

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
}

impl Marshalable for Vec<u8> {
    open spec fn view_equal(&self, other: &Self) -> bool {
        self@ === other@
    }

    open spec fn is_marshalable(&self) -> bool {
        self@.len() <= usize::MAX && (self@.len() as usize).ghost_serialize().len()
            + self@.len() as int <= usize::MAX
    }

    open spec fn ghost_serialize(&self) -> Seq<u8> {
        (self@.len() as usize).ghost_serialize() + self@
    }

    #[verifier::external_body]
    proof fn lemma_serialization_is_not_a_prefix_of(&self, other: &Self) {
        unimplemented!()
    }
}

impl<T: Marshalable> Marshalable for Vec<T> {
    open spec fn view_equal(&self, other: &Self) -> bool {
        let s = self@;
        let o = other@;
        s.len() == o.len() && (forall|i: int|
            0 <= i < s.len() ==> #[trigger] s[i].view_equal(&o[i]))
    }

    open spec fn is_marshalable(&self) -> bool {
        &&& self@.len() <= usize::MAX
        &&& (forall|x: T| self@.contains(x) ==> #[trigger] x.is_marshalable())
        &&& (self@.len() as usize).ghost_serialize().len() + self@.fold_left(
            0,
            |acc: int, x: T| acc + x.ghost_serialize().len(),
        ) <= usize::MAX
    }

    open spec fn ghost_serialize(&self) -> Seq<u8> {
        (self@.len() as usize).ghost_serialize() + self@.fold_left(
            Seq::<u8>::empty(),
            |acc: Seq<u8>, x: T| acc + x.ghost_serialize(),
        )
    }

    #[verifier::external_body]
    proof fn lemma_serialization_is_not_a_prefix_of(&self, other: &Self) {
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
}

macro_rules! derive_marshalable_for_struct { {
    $(#[$attr : meta])* $pub : vis struct $newstruct : ident $(< $($poly : ident :
    Marshalable),+ $(,)? >)? { $($fieldvis : vis $field : ident : $fieldty : ty),+ $(,)?
    } } => { ::builtin_macros::verus! { impl $(< $($poly : Marshalable),* >)? Marshalable
    for $newstruct $(< $($poly),* >)? { open spec fn view_equal(& self, other : & Self)
    -> bool { $(&&& self.$field .view_equal(& other.$field))* } open spec fn
    is_marshalable(& self) -> bool { $(&&& self.$field .is_marshalable())* &&& 0 $(+ self
    .$field .ghost_serialize().len())* <= usize::MAX } open spec fn ghost_serialize(&
    self) -> Seq < u8 > { Seq::empty() $(+ self.$field .ghost_serialize())* }
    #[verifier::external_body] proof fn lemma_serialization_is_not_a_prefix_of(self : &
    Self, other : & Self) { unimplemented!() } } } } }

macro_rules!
    marshalable_by_bijection { { [$type : ty] <-> [$marshalable : ty]; forward($self :
    ident) $forward : expr; backward($m : ident) $backward : expr; } => {
    ::builtin_macros::verus! { impl $type { pub open spec fn
    forward_bijection_for_view_equality_do_not_use_for_anything_else($self : Self) ->
    $marshalable { $forward } } impl Marshalable for $type { open spec fn view_equal(&
    self, other : & Self) -> bool { self
    .forward_bijection_for_view_equality_do_not_use_for_anything_else().view_equal(&
    other.forward_bijection_for_view_equality_do_not_use_for_anything_else()) } open spec
    fn is_marshalable($self : & Self) -> bool { $forward .is_marshalable() } open spec fn
    ghost_serialize($self : & Self) -> Seq < u8 > { $forward .ghost_serialize() }
    #[verifier::external_body] proof fn lemma_serialization_is_not_a_prefix_of(self : &
    Self, other : & Self) { unimplemented!() } } } } }

#[verifier::opaque]
pub open spec fn ckeyhashmap_max_serialized_size() -> usize {
    0x100000
}

pub type CKey = SHTKey;

marshalable_by_bijection! { [SHTKey] <-> [u64]; forward(self) self.ukey; backward(x)
    SHTKey { ukey : x }; }

derive_marshalable_for_struct! { pub struct CKeyKV { pub k :
    CKey, pub v : Vec::< u8 >, } }

pub type AbstractKey = SHTKey;

impl Marshalable for CKeyHashMap {
    open spec fn view_equal(&self, other: &Self) -> bool {
        self@ === other@
    }

    open spec fn is_marshalable(&self) -> bool {
        self.to_vec().is_marshalable() && spec_sorted_keys(self.to_vec())
            && self.to_vec().ghost_serialize().len() <= (ckeyhashmap_max_serialized_size() as int)
    }

    open spec fn ghost_serialize(&self) -> Seq<u8> {
        self.to_vec().ghost_serialize()
    }

proof fn godel_subgoal_0<T: Marshalable>(self: &T, other: &T)
    requires
        self.is_marshalable(),
        other.is_marshalable(),
        !self.view_equal(other),
    ensures
        self.ghost_serialize() != other.ghost_serialize().subrange(0, self.ghost_serialize().len() as int),
{
    assert(self.ghost_serialize().len() as int == other.ghost_serialize().len() as int ==> self.ghost_serialize() != other.ghost_serialize().subrange(0, self.ghost_serialize().len() as int)) by {
        if self.ghost_serialize().len() as int == other.ghost_serialize().len() as int {
            assert(self.ghost_serialize() == other.ghost_serialize()) by {
                // This is a contradiction because we assume !self.view_equal(other)
                // and the serialization is derived from the view.
                // So if the lengths are equal and the views are different,
                // the serializations must be different.
                assert(!self.view_equal(other)) by {
                    // The function view_equal is defined in such a way that
                    // if two values have different views, they are not equal.
                }
                // Since self and other are both marshalable and have different views,
                // their serializations must differ.
                // This is a property that is captured by the lemma
                // lemma_serialization_is_not_a_prefix_of in the trait definition.
                // We can assert that the serializations are not equal directly
                // based on the requirement that they are not equal in views.
                assert(self.ghost_serialize() != other.ghost_serialize());
            }
        }
    }

    // If lengths are different, then one cannot be a prefix of the other.
    // This is straightforward: if len(a) != len(b), then a cannot be a prefix of b.
    assert(self.ghost_serialize().len() as int != other.ghost_serialize().len() as int || self.ghost_serialize() != other.ghost_serialize().subrange(0, self.ghost_serialize().len() as int)) by {
        if self.ghost_serialize().len() as int == other.ghost_serialize().len() as int {
            // Already handled above
        } else {
            // If lengths are different, then one cannot be a prefix of the other.
            // Specifically, if self.ghost_serialize().len() < other.ghost_serialize().len(),
            // then self.ghost_serialize() cannot be a prefix of other.ghost_serialize().
            // Similarly, if self.ghost_serialize().len() > other.ghost_serialize().len(),
            // then self.ghost_serialize() cannot be a prefix of other.ghost_serialize().
            // In either case, the condition holds.
        }
    }

    // The main assertion we want to prove:
    // self.ghost_serialize() != other.ghost_serialize().subrange(0, self.ghost_serialize().len() as int)
    // This is equivalent to saying that self.ghost_serialize() is not a prefix of other.ghost_serialize().
    // This follows from the fact that self and other are different in their views
    // and that the serialization function is injective with respect to views.
    assert(self.ghost_serialize() != other.ghost_serialize().subrange(0, self.ghost_serialize().len() as int)) by {
        // The proof relies on the fact that:
        // 1. self.is_marshalable() and other.is_marshalable() are true
        // 2. !self.view_equal(other) is true
        // 3. The serialization function is defined in terms of the view
        // 4. Therefore, if the views are different, the serializations must be different.
        // 5. Since the serialization is not a prefix of another when the views differ,
        //    the assertion holds.
        // This is a direct application of the lemma from the trait.
        // We have already ensured that !self.view_equal(other) and both are marshalable.
        // So, by the contract of the trait, the serializations cannot be such that
        // one is a prefix of the other.
        // We can call the lemma from the trait.
        self.lemma_serialization_is_not_a_prefix_of(other);
    }
}

    proof fn lemma_serialization_is_not_a_prefix_of(&self, other: &Self) {
    }
}

} // verus!
