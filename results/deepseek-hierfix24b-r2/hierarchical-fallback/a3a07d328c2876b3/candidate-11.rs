use vstd::prelude::*;

fn main() {}

verus! {

pub struct EndPoint {
    pub id: Vec<u8>,
}

type ID = EndPoint;

pub trait VerusClone: Sized {
    fn clone(&self) -> (o: Self)
        ensures
            o == self,
    ;
}

pub enum Ordering {
    Less,
    Equal,
    Greater,
}

impl Ordering {
    pub open spec fn eq(self) -> bool {
        matches!(self, Ordering::Equal)
    }

    pub open spec fn ne(self) -> bool {
        !matches!(self, Ordering::Equal)
    }

    pub open spec fn lt(self) -> bool {
        matches!(self, Ordering::Less)
    }

    pub open spec fn gt(self) -> bool {
        matches!(self, Ordering::Greater)
    }

    pub open spec fn le(self) -> bool {
        !matches!(self, Ordering::Greater)
    }
}


pub trait KeyTrait: Sized {
    spec fn cmp_spec(self, other: Self) -> Ordering;

    proof fn cmp_properties()
        ensures
            forall|a: Self, b: Self| #![auto] a == b <==> a.cmp_spec(b).eq(),
            forall|a: Self| #![auto] a.cmp_spec(a).eq(),
            forall|a: Self, b: Self| (#[trigger] a.cmp_spec(b)).eq() == b.cmp_spec(a).eq(),
            forall|a: Self, b: Self, c: Self| #[trigger]
                a.cmp_spec(b).eq() && #[trigger] b.cmp_spec(c).eq() ==> a.cmp_spec(c).eq(),
            forall|a: Self, b: Self| #[trigger] a.cmp_spec(b).lt() <==> b.cmp_spec(a).gt(),
            forall|a: Self, b: Self|
                #![auto]
                a.cmp_spec(b).ne() ==> a.cmp_spec(b).lt() || b.cmp_spec(a).lt(),
            forall|a: Self, b: Self, c: Self| #[trigger]
                a.cmp_spec(b).lt() && #[trigger] b.cmp_spec(c).lt() ==> a.cmp_spec(c).lt(),
            forall|a: Self, b: Self, c: Self| #[trigger]
                a.cmp_spec(b).lt() && #[trigger] b.cmp_spec(c).le() ==> a.cmp_spec(c).lt(),
            forall|a: Self, b: Self, c: Self| #[trigger]
                a.cmp_spec(b).le() && #[trigger] b.cmp_spec(c).lt() ==> a.cmp_spec(c).lt(),
    ;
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

    pub open spec fn geq_spec(self, other: Self) -> bool {
        !self.lt_spec(other)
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

spec fn sorted<K: KeyTrait>(s: Seq<K>) -> bool {
    forall|i, j| #![auto] 0 <= i < j < s.len() ==> s[i].cmp_spec(s[j]).lt()
}

impl<K: KeyTrait + VerusClone> StrictlyOrderedVec<K> {
    pub closed spec fn view(self) -> Seq<K> {
        self.v@
    }

    pub closed spec fn valid(self) -> bool {
        sorted(self@) && self@.no_duplicates()
    }

    #[verifier::external_body]
    fn insert(&mut self, k: K) -> (i: usize)
        requires
            old(self).valid(),
            !old(self)@.contains(k),
        ensures
            self.valid(),
            self@.len() == old(self)@.len() + 1,
            0 <= i < self@.len(),
            self@ == old(self)@.insert(i as int, k),
            self@.to_set() == old(self)@.to_set().insert(k),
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

    spec fn gap(self, lo: KeyIterator<K>, hi: KeyIterator<K>) -> bool {
        forall|ki| lo.lt_spec(ki) && ki.lt_spec(hi) ==> !(#[trigger] self@.contains_key(*ki.get()))
    }

    #[verifier::external_body]
    proof fn mind_the_gap(self)
        ensures
            forall|w, x, y, z|
                self.gap(w, x) && self.gap(y, z) && #[trigger] y.lt_spec(x) ==> #[trigger] self.gap(w,z,),
            forall|w, x, y: KeyIterator<K>, z| #[trigger]
                self.gap(w, x) && y.geq_spec(w) && x.geq_spec(z) ==> #[trigger] self.gap(y, z),
            forall|l: KeyIterator<K>, k, m| #[trigger]
                self.gap(k, m) ==> !(k.lt_spec(l) && l.lt_spec(m) && #[trigger] self@.contains_key(*l.get(),)),
    {
        unimplemented!()
    }

    #[verifier::external_body]
    proof fn gap_means_empty(self, lo: KeyIterator<K>, hi: KeyIterator<K>, k: KeyIterator<K>)
        requires
            self.gap(lo, hi),
            lo.lt_spec(k) && k.lt_spec(hi),
            self@.contains_key(*k.get()),
        ensures
            false,
    {
        unimplemented!()
    }

    #[verifier::external_body]
    fn find_key(&self, k: &K) -> (o: Option<usize>)
        requires
            self.valid(),
        ensures
            match o {
                None => !self@.contains_key(*k),
                Some(i) => 0 <= i < self.keys@.len() && self.keys@[i as int] == k,
            },
    {
        unimplemented!()
    }

    fn set(&mut self, k: K, v: ID)
        requires
            old(self).valid(),
        ensures
            self.valid(),
            self@ == old(self)@.insert(k, v),
            forall|lo, hi|
                self.gap(lo, hi) <==> old(self).gap(lo, hi) && !(lo.lt_spec(
                    KeyIterator::new_spec(k),
                ) && KeyIterator::new_spec(k).lt_spec(hi)),
    {

    let ghost old_m: Map<K, ID> = self.m@;
    let ghost old_keys: Seq<K> = self.keys@;
    let ghost old_vals: Seq<ID> = self.vals@;
    let ghost m_ghost: Map<K, ID> = old_m.insert(k, v);
    match self.find_key(&k) {
        Some(i) => {
            self.vals.set(i, v);
            self.m = Ghost(m_ghost);
            proof {
                godel_subgoal_0(
                    self.keys@,
                    old_vals,
                    self.vals@,
                    old_m,
                    m_ghost,
                    i as int,
                    k,
                    v,
                );
                assert(self.keys.valid());
                assert(self.keys@.len() == self.vals.len());
                assert(self.map_valid());
                assert(self.valid());
                godel_subgoal_2(old_m, m_ghost, k, v);
                assert(old(self)@ == old_m);
                assert(self@ == m_ghost);
                assert forall|lo: KeyIterator<K>, hi: KeyIterator<K>|
                    self.gap(lo, hi) <==> old(self).gap(lo, hi) && !(lo.lt_spec(
                        KeyIterator::new_spec(k),
                    ) && KeyIterator::new_spec(k).lt_spec(hi))
                by {
                    let newk = KeyIterator::new_spec(k);
                    assert(
                        (forall|ki: KeyIterator<K>|
                            lo.lt_spec(ki) && ki.lt_spec(hi) ==> !m_ghost.contains_key(*ki.get()))
                        <==>
                        (forall|ki: KeyIterator<K>|
                            lo.lt_spec(ki) && ki.lt_spec(hi) ==> !old_m.contains_key(*ki.get()))
                        && !(lo.lt_spec(newk) && newk.lt_spec(hi))
                    );
                    assert(self.gap(lo, hi) <==> (forall|ki: KeyIterator<K>|
                        lo.lt_spec(ki) && ki.lt_spec(hi) ==> !m_ghost.contains_key(*ki.get())));
                    assert(old(self).gap(lo, hi) <==> (forall|ki: KeyIterator<K>|
                        lo.lt_spec(ki) && ki.lt_spec(hi) ==> !old_m.contains_key(*ki.get())));
                };
            }
        },
        None => {
            let index = self.keys.insert(k.clone());
            self.vals.insert(index, v);
            self.m = Ghost(m_ghost);
            proof {
                godel_subgoal_1(
                    old_keys,
                    self.keys@,
                    old_vals,
                    self.vals@,
                    old_m,
                    m_ghost,
                    index as int,
                    k,
                    v,
                );
                assert(self.keys.valid());
                assert(self.keys@.len() == self.vals.len());
                assert(self.map_valid());
                assert(self.valid());
                godel_subgoal_2(old_m, m_ghost, k, v);
                assert(old(self)@ == old_m);
                assert(self@ == m_ghost);
                assert forall|lo: KeyIterator<K>, hi: KeyIterator<K>|
                    self.gap(lo, hi) <==> old(self).gap(lo, hi) && !(lo.lt_spec(
                        KeyIterator::new_spec(k),
                    ) && KeyIterator::new_spec(k).lt_spec(hi))
                by {
                    let newk = KeyIterator::new_spec(k);
                    assert(
                        (forall|ki: KeyIterator<K>|
                            lo.lt_spec(ki) && ki.lt_spec(hi) ==> !m_ghost.contains_key(*ki.get()))
                        <==>
                        (forall|ki: KeyIterator<K>|
                            lo.lt_spec(ki) && ki.lt_spec(hi) ==> !old_m.contains_key(*ki.get()))
                        && !(lo.lt_spec(newk) && newk.lt_spec(hi))
                    );
                    assert(self.gap(lo, hi) <==> (forall|ki: KeyIterator<K>|
                        lo.lt_spec(ki) && ki.lt_spec(hi) ==> !m_ghost.contains_key(*ki.get())));
                    assert(old(self).gap(lo, hi) <==> (forall|ki: KeyIterator<K>|
                        lo.lt_spec(ki) && ki.lt_spec(hi) ==> !old_m.contains_key(*ki.get())));
                };
            }
        },
    }

}
}

proof fn godel_subgoal_0<K: KeyTrait + VerusClone>(
    keys: Seq<K>,
    old_vals: Seq<ID>,
    new_vals: Seq<ID>,
    old_m: Map<K, ID>,
    new_m: Map<K, ID>,
    i: int,
    k: K,
    v: ID,
)
    requires
        keys.no_duplicates(),
        0 <= i < keys.len(),
        keys[i] == k,
        old_vals.len() == keys.len(),
        new_vals.len() == keys.len(),
        new_vals[i] == v,
        forall|j: int|
            0 <= j < keys.len() && j != i ==> new_vals[j] == old_vals[j],
        old_m.dom().finite(),
        old_m.dom() == keys.to_set(),
        forall|j: int| 0 <= j < keys.len() ==> old_m[keys[j]] == old_vals[j],
        new_m == old_m.insert(k, v),
    ensures
        new_m.dom().finite(),
        new_m.dom() == keys.to_set(),
        forall|j: int| 0 <= j < keys.len() ==> new_m[keys[j]] == new_vals[j],
{
    assert(keys.to_set().contains(k));
    assert(new_m.dom() == old_m.dom().insert(k));
    assert(old_m.dom().insert(k) == old_m.dom());
    assert(new_m.dom() == keys.to_set());
    assert(old_m.dom().insert(k).finite());
    assert(new_m.dom().finite());

    assert forall|j: int| 0 <= j < keys.len() implies new_m[keys[j]] == new_vals[j] by {
        if j == i {
            assert(keys[j] == k);
            assert(new_m[k] == v);
            assert(new_vals[j] == v);
        } else {
            assert(keys[j] != keys[i]);
            assert(keys[j] != k);
            assert(new_m[keys[j]] == old_m[keys[j]]);
            assert(old_m[keys[j]] == old_vals[j]);
            assert(new_vals[j] == old_vals[j]);
        }
    };
}

proof fn godel_subgoal_1<K: KeyTrait + VerusClone>(
    old_keys: Seq<K>,
    new_keys: Seq<K>,
    old_vals: Seq<ID>,
    new_vals: Seq<ID>,
    old_m: Map<K, ID>,
    new_m: Map<K, ID>,
    idx: int,
    k: K,
    v: ID,
)
    requires
        old_keys.len() == old_vals.len(),
        0 <= idx <= old_keys.len(),
        new_keys == old_keys.insert(idx, k),
        new_vals == old_vals.insert(idx, v),
        new_keys.no_duplicates(),
        old_m.dom().finite(),
        old_m.dom() == old_keys.to_set(),
        forall|j: int| 0 <= j < old_keys.len() ==> old_m[old_keys[j]] == old_vals[j],
        new_m == old_m.insert(k, v),
    ensures
        new_m.dom().finite(),
        new_m.dom() == new_keys.to_set(),
        forall|j: int| 0 <= j < new_keys.len() ==> new_m[new_keys[j]] == new_vals[j],
{
    assert(new_keys.len() == old_keys.len() + 1);
    assert(new_vals.len() == old_vals.len() + 1);
    assert(new_keys[idx] == k);
    assert(new_vals[idx] == v);

    assert(!old_keys.contains(k)) by {
        if old_keys.contains(k) {
            let t: int = choose|t: int| 0 <= t < old_keys.len() && old_keys[t] == k;
            assert(0 <= t < old_keys.len());
            assert(old_keys[t] == k);
            if t < idx {
                assert(new_keys[t] == old_keys[t]);
                assert(new_keys[t] == k);
                assert(new_keys[idx] == k);
                assert(new_keys[t] == new_keys[idx]);
                assert(new_keys[t] != new_keys[idx]);
                assert(false);
            } else {
                assert(new_keys[t + 1] == old_keys[t]);
                assert(new_keys[t + 1] == k);
                assert(new_keys[idx] == k);
                assert(new_keys[t + 1] == new_keys[idx]);
                assert(new_keys[idx] != new_keys[t + 1]);
                assert(false);
            }
        }
    }

    assert forall|x: K|
        new_keys.to_set().contains(x) <==> old_keys.to_set().insert(k).contains(x)
    by {
        assert(new_keys.to_set().contains(x) <==> new_keys.contains(x));
        assert(old_keys.to_set().contains(x) <==> old_keys.contains(x));
        assert(old_keys.to_set().insert(k).contains(x) <==> old_keys.to_set().contains(x) || x == k);

        if x == k {
            assert(0 <= idx < new_keys.len());
            assert(new_keys[idx] == k);
            assert(new_keys.contains(x));
            assert(new_keys.contains(x) <==> old_keys.contains(x) || x == k);
        } else {
            if old_keys.contains(x) {
                let t: int = choose|t: int| 0 <= t < old_keys.len() && old_keys[t] == x;
                assert(0 <= t < old_keys.len());
                assert(old_keys[t] == x);
                if t < idx {
                    assert(new_keys[t] == old_keys[t]);
                    assert(new_keys[t] == x);
                    assert(0 <= t < new_keys.len());
                    assert(new_keys.contains(x));
                } else {
                    assert(new_keys[t + 1] == old_keys[t]);
                    assert(new_keys[t + 1] == x);
                    assert(0 <= t + 1 < new_keys.len());
                    assert(new_keys.contains(x));
                }
            }
            if new_keys.contains(x) {
                let t: int = choose|t: int| 0 <= t < new_keys.len() && new_keys[t] == x;
                assert(0 <= t < new_keys.len());
                assert(new_keys[t] == x);
                if t == idx {
                    assert(new_keys[t] == k);
                    assert(x == k);
                    assert(false);
                }
                if t < idx {
                    assert(old_keys[t] == new_keys[t]);
                    assert(old_keys[t] == x);
                    assert(0 <= t < old_keys.len());
                    assert(old_keys.contains(x));
                } else {
                    assert(t > idx);
                    assert(t - 1 >= 0);
                    assert(t - 1 < old_keys.len());
                    assert(old_keys[t - 1] == new_keys[t]);
                    assert(old_keys[t - 1] == x);
                    assert(old_keys.contains(x));
                }
            }
            assert(new_keys.contains(x) <==> old_keys.contains(x) || x == k);
        }

        assert(new_keys.to_set().contains(x) <==> old_keys.to_set().insert(k).contains(x));
    };
    assert(new_keys.to_set() =~= old_keys.to_set().insert(k));

    assert(new_m.dom() == old_m.dom().insert(k));
    assert(old_m.dom().insert(k) == old_keys.to_set().insert(k));
    assert(new_m.dom() == new_keys.to_set());
    assert(old_m.dom().insert(k).finite());
    assert(new_m.dom().finite());

    assert forall|j: int| 0 <= j < new_keys.len() implies new_m[new_keys[j]] == new_vals[j] by {
        if j == idx {
            assert(new_keys[j] == k);
            assert(new_vals[j] == v);
            assert(new_m[k] == v);
        } else if j < idx {
            assert(new_keys[j] == old_keys[j]);
            assert(new_vals[j] == old_vals[j]);
            assert(old_keys[j] != k);
            assert(new_m[old_keys[j]] == old_m[old_keys[j]]);
            assert(old_m[old_keys[j]] == old_vals[j]);
        } else {
            assert(j > idx);
            assert(j - 1 >= 0);
            assert(j - 1 < old_keys.len());
            assert(new_keys[j] == old_keys[j - 1]);
            assert(new_vals[j] == old_vals[j - 1]);
            assert(old_keys[j - 1] != k);
            assert(new_m[old_keys[j - 1]] == old_m[old_keys[j - 1]]);
            assert(old_m[old_keys[j - 1]] == old_vals[j - 1]);
        }
    };
}

proof fn godel_subgoal_2<K: KeyTrait + VerusClone>(
    old_m: Map<K, ID>,
    new_m: Map<K, ID>,
    k: K,
    v: ID,
)
    requires
        new_m == old_m.insert(k, v),
    ensures
        forall|lo: KeyIterator<K>, hi: KeyIterator<K>|
            (forall|ki: KeyIterator<K>|
                lo.lt_spec(ki) && ki.lt_spec(hi) ==> !new_m.contains_key(*ki.get()))
            <==>
            (forall|ki: KeyIterator<K>|
                lo.lt_spec(ki) && ki.lt_spec(hi) ==> !old_m.contains_key(*ki.get()))
            && !(lo.lt_spec(KeyIterator::new_spec(k))
                && KeyIterator::new_spec(k).lt_spec(hi)),
{
    assert(new_m.dom() == old_m.dom().insert(k));
    assert(new_m.contains_key(k));

    assert forall|lo: KeyIterator<K>, hi: KeyIterator<K>|
        (forall|ki: KeyIterator<K>|
            lo.lt_spec(ki) && ki.lt_spec(hi) ==> !new_m.contains_key(*ki.get()))
        <==>
        (forall|ki: KeyIterator<K>|
            lo.lt_spec(ki) && ki.lt_spec(hi) ==> !old_m.contains_key(*ki.get()))
        && !(lo.lt_spec(KeyIterator::new_spec(k))
            && KeyIterator::new_spec(k).lt_spec(hi))
    by {
        let newk = KeyIterator::new_spec(k);

        if forall|ki: KeyIterator<K>|
            lo.lt_spec(ki) && ki.lt_spec(hi) ==> !new_m.contains_key(*ki.get())
        {
            assert forall|ki: KeyIterator<K>|
                lo.lt_spec(ki) && ki.lt_spec(hi) ==> !old_m.contains_key(*ki.get())
            by {
                if lo.lt_spec(ki) && ki.lt_spec(hi) {
                    let x = *ki.get();
                    if old_m.contains_key(x) {
                        assert(new_m.contains_key(x));
                        assert(!new_m.contains_key(x));
                        assert(false);
                    }
                }
            };

            if lo.lt_spec(newk) && newk.lt_spec(hi) {
                assert(!new_m.contains_key(*newk.get()));
                assert(*newk.get() == k);
                assert(new_m.contains_key(k));
                assert(false);
            }

            assert((forall|ki: KeyIterator<K>|
                lo.lt_spec(ki) && ki.lt_spec(hi) ==> !old_m.contains_key(*ki.get()))
                && !(lo.lt_spec(newk) && newk.lt_spec(hi)));
        }

        if (forall|ki: KeyIterator<K>|
            lo.lt_spec(ki) && ki.lt_spec(hi) ==> !old_m.contains_key(*ki.get()))
            && !(lo.lt_spec(newk) && newk.lt_spec(hi))
        {
            assert forall|ki: KeyIterator<K>|
                lo.lt_spec(ki) && ki.lt_spec(hi) ==> !new_m.contains_key(*ki.get())
            by {
                if lo.lt_spec(ki) && ki.lt_spec(hi) {
                    let x = *ki.get();
                    if new_m.contains_key(x) {
                        assert(new_m.contains_key(x) <==> old_m.contains_key(x) || x == k);
                        if old_m.contains_key(x) {
                            assert(!old_m.contains_key(x));
                            assert(false);
                        }
                        assert(x == k);
                        assert(!ki.k.is_None());
                        assert(*ki.get() == ki.k.get_Some_0());
                        assert(ki.k.get_Some_0() == k);
                        assert(ki.k == Some(ki.k.get_Some_0()));
                        assert(ki.k == Some(k));
                        assert(ki == newk);
                        assert(lo.lt_spec(newk) && newk.lt_spec(hi));
                        assert(false);
                    }
                }
            };
        }
    };
}
} // verus!
