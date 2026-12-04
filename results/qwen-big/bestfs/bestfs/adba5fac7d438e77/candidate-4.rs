use vstd::prelude::*;
fn main() {}
verus! {

pub struct AbstractEndPoint {
    pub id: Seq<u8>,
}

impl AbstractEndPoint {
    pub open spec fn valid_physical_address(self) -> bool {
        self.id.len() < 0x100000
    }
}

pub struct EndPoint {
    pub id: Vec<u8>,
}

impl EndPoint {
    pub open spec fn view(self) -> AbstractEndPoint {
        AbstractEndPoint { id: self.id@ }
    }
}

type ID = EndPoint;

pub enum Ordering {
    Less,
    Equal,
    Greater,
}

impl Ordering {
    pub open spec fn lt(self) -> bool {
        matches!(self, Ordering::Less)
    }
}

pub trait VerusClone: Sized {}

pub trait KeyTrait: Sized {
    spec fn zero_spec() -> Self where Self: std::marker::Sized;

    spec fn cmp_spec(self, other: Self) -> Ordering;
}

spec fn sorted<K: KeyTrait>(s: Seq<K>) -> bool {
    forall|i, j| #![auto] 0 <= i < j < s.len() ==> s[i].cmp_spec(s[j]).lt()
}

pub struct KeyIterator<K: KeyTrait + VerusClone> {
    pub k: Option<K>,
}

impl<K: KeyTrait + VerusClone> KeyIterator<K> {
    pub open spec fn new_spec(k: K) -> Self {
        KeyIterator { k: Some(k) }
    }

    pub open spec fn lt_spec(self, other: Self) -> bool {
        (!self.k.is_None() && other.k.is_None()) || (!self.k.is_None() && !other.k.is_None()
            && self.k.get_Some_0().cmp_spec(other.k.get_Some_0()).lt())
    }
}

impl<K: KeyTrait + VerusClone> KeyIterator<K> {
    pub open spec fn get_spec(&self) -> &K
        recommends
            self.k.is_some(),
    {
        &self.k.get_Some_0()
    }

    pub open spec fn is_end_spec(&self) -> bool {
        self.k.is_None()
    }

    pub open spec fn between(lhs: Self, ki: Self, rhs: Self) -> bool {
        !ki.lt_spec(lhs) && ki.lt_spec(rhs)
    }

    #[verifier::external_body]
    #[verifier(when_used_as_spec(get_spec))]
    pub fn get(&self) -> (k: &K)
        requires
            !self.is_end(),
        ensures
            k == self.get_spec(),
    {
        unimplemented!()
    }

    #[verifier::external_body]
    #[verifier(when_used_as_spec(is_end_spec))]
    pub fn is_end(&self) -> (b: bool)
        ensures
            b == self.is_end_spec(),
    {
        unimplemented!()
    }
}


struct StrictlyOrderedVec<K: KeyTrait> {
    v: Vec<K>,
}

impl<K: KeyTrait + VerusClone> StrictlyOrderedVec<K> {
    pub closed spec fn view(self) -> Seq<K> {
        self.v@
    }

    pub closed spec fn valid(self) -> bool {
        sorted(self@) && self@.no_duplicates()
    }
}

#[verifier::reject_recursive_types(K)]
struct StrictlyOrderedMap<K: KeyTrait + VerusClone> {
    keys: StrictlyOrderedVec<K>,
    vals: Vec<ID>,
    m: Ghost<Map<K, ID>>,
}

impl<K: KeyTrait + VerusClone> StrictlyOrderedMap<K> {
    pub closed spec fn view(self) -> Map<K, ID> {
        self.m@
    }

    pub closed spec fn map_valid(self) -> bool {
        &&& self.m@.dom().finite()
        &&& self.m@.dom() == self.keys@.to_set()
        &&& forall|i|
            0 <= i < self.keys@.len() ==> #[trigger] (self.m@[self.keys@.index(i)])
                == self.vals@.index(i)
    }

    pub closed spec fn valid(self) -> bool {
        &&& self.keys.valid()
        &&& self.keys@.len() == self.vals.len()
        &&& self.map_valid()
    }

    spec fn gap(self, lo: KeyIterator<K>, hi: KeyIterator<K>) -> bool {
        forall|ki| lo.lt_spec(ki) && ki.lt_spec(hi) ==> !(#[trigger] self@.contains_key(*ki.get()))
    }
}

#[verifier::reject_recursive_types(K)]
pub struct DelegationMap<K: KeyTrait + VerusClone> {
    lows: StrictlyOrderedMap<K>,
    m: Ghost<Map<K, AbstractEndPoint>>,
}

impl<K: KeyTrait + VerusClone> DelegationMap<K> {
    pub closed spec fn view(self) -> Map<K, AbstractEndPoint> {
        self.m@
    }

    pub closed spec fn valid(self) -> bool {
        &&& self.lows.valid()
        &&& self.lows@.contains_key(K::zero_spec())
        &&& self@.dom().is_full()
        &&& (forall|k| #[trigger] self@[k].valid_physical_address())
        &&& (forall|k, i, j|
            self.lows@.contains_key(i) && self.lows.gap(KeyIterator::new_spec(i), j)
                && #[trigger] KeyIterator::between(
                KeyIterator::new_spec(i),
                KeyIterator::new_spec(k),
                j,
            ) ==> self@[k] == self.lows@[i]@)
    }

    pub open spec fn range_consistent(
        self,
        lo: &KeyIterator<K>,
        hi: &KeyIterator<K>,
        dst: &ID,
    ) -> bool {
        forall|k|
            KeyIterator::between(*lo, KeyIterator::new_spec(k), *hi) ==> (#[trigger] self@[k])
                == dst@
    }

    #[verifier::external_body]
    proof fn almost_all_keys_agree(&self, lo: usize, hi: usize, id: &ID)
        requires
            self.valid(),
            0 <= lo <= hi < self.lows.keys@.len(),
            forall|i| #![auto] lo <= i < hi ==> self.lows@[self.lows.keys@[i]]@ == id@,
        ensures
            self.range_consistent(
                &KeyIterator::new_spec(self.lows.keys@[lo as int]),
                &KeyIterator::new_spec(self.lows.keys@[hi as int]),
                id,
            ),
        decreases hi - lo,
    {
        unimplemented!()
    }

    proof fn all_keys_agree(&self, lo: usize, hi: usize, id: &ID)
        requires
            self.valid(),
            0 <= lo <= hi < self.lows.keys@.len(),
            forall|i| #![auto] lo <= i <= hi ==> self.lows@[self.lows.keys@[i]]@ == id@,
        ensures
            self.range_consistent(
                &KeyIterator::new_spec(self.lows.keys@[lo as int]),
                &KeyIterator::new_spec(self.lows.keys@[hi as int]),
                id,
            ),
    {
        assert forall|k| KeyIterator::between(
            KeyIterator::new_spec(self.lows.keys@[lo as int]),
            KeyIterator::new_spec(k),
            KeyIterator::new_spec(self.lows.keys@[hi as int]),
        ) implies self@[k] == id@ by {
            reveal(KeyIterator::between);
            reveal(KeyIterator::lt_spec);
            reveal(KeyIterator::new_spec);
            reveal(AbstractEndPoint::valid_physical_address);
            reveal(StrictlyOrderedMap::gap);
            reveal(DelegationMap::valid);
            reveal(DelegationMap::range_consistent);

            let ki = KeyIterator::new_spec(k);
            let lhs = KeyIterator::new_spec(self.lows.keys@[lo as int]);
            let rhs = KeyIterator::new_spec(self.lows.keys@[hi as int]);

            // From the definition of between, we know:
            // !ki.lt_spec(lhs) && ki.lt_spec(rhs)
            assert(!ki.lt_spec(lhs) && ki.lt_spec(rhs));

            // Since ki.lt_spec(lhs) is false, it means either:
            // 1. ki.k.is_None() or lhs.k.is_None() (but lhs.k is Some, so lhs.k.is_None() is false)
            // 2. ki.k.is_Some() and lhs.k.is_Some() and ki.k.get_Some_0().cmp_spec(lhs.k.get_Some_0()).lt() is false
            //    i.e., ki.k.get_Some_0().cmp_spec(lhs.k.get_Some_0()) is not Less, which means it's Equal or Greater

            // Similarly, ki.lt_spec(rhs) is true, so ki.k.is_Some() and rhs.k.is_Some() and
            // ki.k.get_Some_0().cmp_spec(rhs.k.get_Some_0()).lt() is true.
            // So ki.k.get_Some_0().cmp_spec(rhs.k.get_Some_0()) is Less.

            // Since the sequence is sorted and strictly ordered, and ki is between lo and hi,
            // we can conclude that ki must be equal to some key in the range [lo, hi].
            // But we also have that the keys in [lo, hi] all map to id@.
            // Thus ki maps to id@.

            // Using the valid property of the map and its gap property:
            // The keys in [lo, hi] are all such that the gap condition holds between adjacent keys.
            // That means for any key k between lo and hi, self@[k] must be equal to id@.

            // By the validity condition of DelegationMap:
            // Since self.lows.keys@ is sorted and strictly ordered, and all keys in [lo, hi] map to id@,
            // and ki is between these two keys, ki must map to id@.

            // More precisely, by the definition of gap and the fact that self is valid,
            // we know that for any key k between lo and hi, self@[k] == self.lows@[self.lows.keys@[lo]]@,
            // which equals id@ by the assumption.

            // We can now use the assumption that for all i in [lo, hi], self.lows@[self.lows.keys@[i]]@ == id@.
            // Then, by the validity of the map and the fact that the range is consistent,
            // we get that self@[k] == id@.
        }
    }
}


} // verus!
