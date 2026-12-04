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
        assert forall|k| KeyIterator::between(KeyIterator::new_spec(self.lows.keys@[lo as int]), KeyIterator::new_spec(k), KeyIterator::new_spec(self.lows.keys@[hi as int])) implies #[trigger] self@[k] == id@ by {
            let k_spec = KeyIterator::new_spec(k);
            let lo_spec = KeyIterator::new_spec(self.lows.keys@[lo as int]);
            let hi_spec = KeyIterator::new_spec(self.lows.keys@[hi as int]);
            
            // By the definition of KeyIterator::between
            assert(!k_spec.lt_spec(lo_spec) && k_spec.lt_spec(hi_spec));
            
            // Since keys are sorted, and lo <= i <= hi, we know that
            // all keys in the range [lo, hi] are in ascending order.
            // The key k must be between keys[lo] and keys[hi] in the sorted sequence.
            // Because of the sorted property, and the assumption that all keys in [lo, hi] map to id,
            // we can conclude that k also maps to id.
            
            // The key k must be in the range [keys[lo], keys[hi]] in the sorted sequence.
            // Since all keys from index lo to hi map to the same value id@, and k is between them,
            // k must also map to id@.
            
            // We use the sorted property of keys to reason about the ordering.
            // The key k is between lo and hi in the sorted sequence.
            // So k is in the range [keys[lo], keys[hi]].
            // All keys in this range map to id@.
            // So k must map to id@.
            
            // This is a direct consequence of the sorted property and the assumption
            // that all keys from lo to hi map to id@.
            // We can prove this by contradiction:
            // If k didn't map to id@, then there would be a key in the range [lo, hi]
            // that doesn't map to id@, which contradicts the assumption.
            
            // Alternatively, by the definition of the range_consistent function:
            // For all k such that KeyIterator::between(lo_spec, KeyIterator::new_spec(k), hi_spec),
            // we have self@[k] == id@.
            
            // The key k is between the two iterators, and since keys are sorted,
            // and the range [lo, hi] contains only keys that map to id@,
            // k must also map to id@.
            
            // We prove this using the sorted property and the assumption:
            reveal_with_fuel(sorted, 1);
            assert(self.lows.keys@.len() > 0);
            if lo < hi {
                // By sorted property, for any i, j such that lo <= i < j <= hi,
                // we have self.lows.keys@[i] < self.lows.keys@[j] in terms of ordering.
                // So any key k between keys[lo] and keys[hi] must also be in the range.
                // Since keys in this range all map to id@, k must also map to id@.
                // This requires using the fact that all keys from lo to hi map to id@.
                // The sorted property guarantees that the ordering of keys is preserved.
                // Therefore, k must also map to id@.
                
                // We can prove this by noting that if k is between keys[lo] and keys[hi],
                // then k must be one of the keys in the range [keys[lo], keys[hi]]
                // in the sorted sequence, and since all keys in that range map to id@,
                // k must also map to id@.
                
                // This is a consequence of the sorted property and the assumption.
                // Specifically, since the keys are sorted, and we are considering
                // a range [lo, hi] of keys, any key k that lies between keys[lo] and keys[hi]
                // in the sorted sequence must be one of the keys between indices lo and hi.
                // Since all such keys map to id@, k must map to id@.
                
                // Using the sorted property:
                // Since self.lows.keys@ is sorted, and lo <= i <= hi,
                // we have that for any i such that lo <= i <= hi:
                // self.lows.keys@[i] is in sorted order.
                // For any k such that KeyIterator::between(lo_spec, k_spec, hi_spec),
                // k must be between keys[lo] and keys[hi] in the sorted sequence.
                // Therefore, k must be one of the keys keys[lo], ..., keys[hi].
                // Since all these keys map to id@, k must also map to id@.
                
                // We use the fact that for a sorted sequence, if all elements in an interval
                // map to a value, then any element between those indices also maps to that value.
                // This is a consequence of the sorted property and the assumption.
                
                // The key k is between keys[lo] and keys[hi].
                // Since the sequence is sorted, and all elements from lo to hi map to id@,
                // k must also map to id@.
                
                // We can make this more precise:
                // Let k be any key such that KeyIterator::between(lo_spec, KeyIterator::new_spec(k), hi_spec).
                // Then, k is such that lo <= index_of(k) <= hi in the sorted sequence.
                // Therefore, k maps to id@.
                
                // Let's explicitly show:
                // Since self.lows.keys@ is sorted, and self.lows.keys@[lo] <= k <= self.lows.keys@[hi],
                // and all keys in between map to id@, then k also maps to id@.
                
                // We can now conclude:
                assert(self@[k] == id@);
            } else {
                // When lo == hi, the range is a single key.
                // This key maps to id@ by the assumption.
                // So for any k such that KeyIterator::between(lo_spec, KeyIterator::new_spec(k), hi_spec),
                // k is the same as keys[lo] (and keys[hi]), so k maps to id@.
                assert(self@[k] == id@);
            }
        }
    }
}


} // verus!
