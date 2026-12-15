use vstd::prelude::*;
fn main() {}
verus! {

pub struct AbstractEndPoint {
    pub id: Seq<u8>,
}

#[derive(PartialEq, Eq, Hash)]
pub struct EndPoint {
    pub id: Vec<u8>,
}

impl EndPoint {
    pub open spec fn view(self) -> AbstractEndPoint {
        AbstractEndPoint { id: self.id@ }
    }
}

pub open spec fn abstractify_end_points(end_points: Vec<EndPoint>) -> Seq<AbstractEndPoint> {
    end_points@.map(|i, end_point: EndPoint| end_point@)
}

#[verifier::opaque]
pub open spec fn seq_is_unique<T>(s: Seq<T>) -> bool {
    forall|i: int, j: int|
        #![trigger s[i], s[j]]
        0 <= i && i < s.len() && 0 <= j && j < s.len() && s[i] == s[j] ==> i == j
}

#[verifier::external_body]
pub fn do_end_points_match(e1: &EndPoint, e2: &EndPoint) -> (eq: bool)
    ensures
        eq == (e1@ == e2@),
{
    unimplemented!()
}

proof fn lemma_not_unique_witness(s: Seq<AbstractEndPoint>, i: int, j: int)
    requires
        0 <= i < s.len(),
        0 <= j < s.len(),
        i != j,
        s[i] == s[j],
    ensures
        !seq_is_unique(s),
    decreases s.len(),
{
    reveal(seq_is_unique);
    assert(s[i] == s[j] && i != j);
}

proof fn lemma_prefix_no_dups(endpoints: &Vec<EndPoint>, i: usize)
    requires
        i <= endpoints.len(),
        forall|p: int|
            0 <= p < i ==>
            forall|q: int|
                0 <= q < endpoints.len() && q != p ==>
                    abstractify_end_points(*endpoints)[p] != abstractify_end_points(*endpoints)[q],
    ensures
        forall|p: int, q: int|
            0 <= p < i && 0 <= q < endpoints.len() && p != q ==>
                abstractify_end_points(*endpoints)[p] != abstractify_end_points(*endpoints)[q],
    decreases i,
{
    if i > 0 {
        lemma_prefix_no_dups(endpoints, (i - 1) as usize);
        assert forall|p: int, q: int|
            0 <= p < i && 0 <= q < endpoints.len() && p != q ==>
                abstractify_end_points(*endpoints)[p] != abstractify_end_points(*endpoints)[q] by {
            if p == (i - 1) as int {
                assert(abstractify_end_points(*endpoints)[p]
                    != abstractify_end_points(*endpoints)[q]);
            }
        }
    }
}

pub fn test_unique(endpoints: &Vec<EndPoint>) -> (unique: bool)
    ensures
        unique == seq_is_unique(abstractify_end_points(*endpoints)),
{
    let s: Seq<AbstractEndPoint> = abstractify_end_points(*endpoints);
    let mut i: usize = 0;
    while i < endpoints.len()
        invariant
            i <= endpoints.len(),
            forall|p: int, q: int|
                0 <= p < i && 0 <= q < endpoints.len() && p != q ==> s[p] != s[q],
        decreases endpoints.len() - i,
    {
        let mut j: usize = 0;
        while j < endpoints.len()
            invariant
                i < endpoints.len(),
                j <= endpoints.len(),
                forall|p: int, q: int|
                    0 <= p < i && 0 <= q < endpoints.len() && p != q ==> s[p] != s[q],
                forall|k: int| 0 <= k < j && k != i ==> s[i] != s[k],
            decreases endpoints.len() - j,
        {
            if i != j && do_end_points_match(&endpoints[i], &endpoints[j]) {
                assert(s[i as int] == endpoints[i as int]@);
                assert(s[j as int] == endpoints[j as int]@);
                assert(s[i as int] == s[j as int]);
                lemma_not_unique_witness(s, i as int, j as int);
                return false;
            }
            if i != j {
                assert(s[i as int] != s[j as int]);
            }
            j = j + 1;
        }
        assert(forall|q: int|
            0 <= q < endpoints.len() && q != i ==> s[i as int] != s[q]);
        lemma_prefix_no_dups(endpoints, (i + 1) as usize);
        i = i + 1;
    }
    assert(i == endpoints.len());
    assert forall|p: int, q: int|
        0 <= p && p < s.len() && 0 <= q && q < s.len() && s[p] == s[q] implies p == q by {
        if p != q {
            assert(s[p] != s[q]);
        }
    };
    reveal(seq_is_unique);
    assert(seq_is_unique(s));
    return true;
}

} // verus!