use vstd::prelude::*;

fn main() {}

verus! {

pub trait VerusClone: Sized {}

pub struct EndPoint {
    pub id: Vec<u8>,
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

pub trait KeyTrait: Sized {
    spec fn cmp_spec(self, other: Self) -> Ordering;
}

spec fn sorted<K: KeyTrait>(s: Seq<K>) -> bool {
    forall|i, j| #![auto] 0 <= i < j < s.len() ==> s[i].cmp_spec(s[j]).lt()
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

    #[verifier::external_body]
    fn new() -> (v: Self)
        ensures
            v@ == Seq::<K>::empty(),
            v.valid(),
    {
        unimplemented!()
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

proof fn lemma_empty_strictly_ordered_vec<K: KeyTrait + VerusClone>()
    ensures
        StrictlyOrderedVec::<K>::new().valid(),
{
    let v = StrictlyOrderedVec::<K>::new();
    reveal(StrictlyOrderedVec::<K>::valid);
    assert(v@ == Seq::<K>::empty());
    assert(Seq::<K>::empty().no_duplicates());
    assert(forall|i, j| 0 <= i < j < Seq::<K>::empty().len() ==> Seq::<K>::empty()[i].cmp_spec(Seq::<K>::empty()[j]).lt() == false);
    assert(v.valid());
}

    fn new() -> (s: Self)
        ensures
            s.valid(),
            s@ == Map::<K, ID>::empty(),
    {
    let keys = StrictlyOrderedVec::new();
    let ghost m_ghost: Map<K, ID> = Map::empty();
    let m = Ghost(m_ghost);
    let ret = StrictlyOrderedMap { keys, vals: Vec::new(), m };
    lemma_empty_strictly_ordered_vec();
    assert(ret.keys.valid());
    assert(ret.keys@ == Seq::<K>::empty());
    assert(ret.keys@.len() == 0);
    assert(ret.vals.len() == 0);
    assert(ret.m@.dom() == Set::<K>::empty());
    assert(ret.map_valid());
    assert(ret.valid());
    ret
}
}

} // verus!
