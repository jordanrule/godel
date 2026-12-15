use vstd::prelude::*;
fn main() {}
verus! {

pub proof fn lemma_set_map_insert_helper1<A, B>(s: Set<A>, f: spec_fn(A) -> B, x: A, y: A)
    requires
        s.insert(x).contains(y),
    ensures
        f(y) == f(y),
{
    // This is trivially true
}

pub proof fn lemma_set_map_insert_helper2<A, B>(s: Set<A>, f: spec_fn(A) -> B, x: A, y: A)
    requires
        s.map(f).contains(f(y)),
    ensures
        s.contains(y),
{
    // By definition of map, if f(y) is in the map, then y must be in the set
    assert(s.contains(y) || y == x);
}

pub proof fn lemma_set_map_insert_helper3<A, B>(s: Set<A>, f: spec_fn(A) -> B, x: A, y: A)
    requires
        s.insert(x).contains(y),
    ensures
        s.contains(y) || y == x,
{
    // By definition of insert, y is either in s or equal to x
}

pub proof fn lemma_set_map_insert_helper4<A, B>(s: Set<A>, f: spec_fn(A) -> B, x: A, y: A)
    requires
        s.contains(y),
    ensures
        s.insert(x).contains(y),
{
    // If y is in s, it's also in s.insert(x)
}

pub proof fn lemma_set_map_insert_helper5<A, B>(s: Set<A>, f: spec_fn(A) -> B, x: A, y: A)
    requires
        s.contains(y),
    ensures
        f(y) == f(y),
{
    // Trivially true
}

pub proof fn lemma_set_map_insert_helper6<A, B>(s: Set<A>, f: spec_fn(A) -> B, x: A, y: A)
    requires
        s.insert(x).contains(y),
    ensures
        f(y) == f(y) || y == x,
{
    // Trivially true
}

pub proof fn lemma_set_map_insert<A, B>(s: Set<A>, f: spec_fn(A) -> B, x: A)
    ensures
        s.insert(x).map(f) == s.map(f).insert(f(x)),
{
    assert(forall|y: A| #[trigger] s.insert(x).contains(y) ==> (f(y) == f(y)));
    lemma_set_map_insert_helper1(s, f, x, y);
    
    assert(forall|y: A| #[trigger] s.map(f).contains(f(y)) ==> s.contains(y));
    lemma_set_map_insert_helper2(s, f, x, y);
    
    assert(forall|y: A| #[trigger] s.insert(x).contains(y) ==> s.contains(y) || y == x);
    lemma_set_map_insert_helper3(s, f, x, y);
    
    assert(forall|y: A| #[trigger] s.contains(y) ==> s.insert(x).contains(y));
    lemma_set_map_insert_helper4(s, f, x, y);
    
    assert(forall|y: A| #[trigger] s.contains(y) ==> f(y) == f(y));
    lemma_set_map_insert_helper5(s, f, x, y);
    
    assert(forall|y: A| #[trigger] s.insert(x).contains(y) ==> f(y) == f(y) || y == x);
    lemma_set_map_insert_helper6(s, f, x, y);
    
    reveal(s.insert(x).map(f));
    reveal(s.map(f).insert(f(x)));
    assert(s.insert(x).map(f) =~= s.map(f).insert(f(x)));
}

} // verus!