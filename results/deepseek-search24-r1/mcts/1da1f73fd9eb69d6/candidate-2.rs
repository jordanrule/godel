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

proof fn lemma_equal_pair_not_unique<T>(s: Seq<T>, a: int, b: int)
    requires
        0 <= a && a < s.len(),
        0 <= b && b < s.len(),
        a != b,
        s[a] == s[b],
    ensures
        !seq_is_unique(s),
{
    reveal(seq_is_unique);
    assert(!(forall|i: int, j: int|
        #![trigger s[i], s[j]]
        0 <= i && i < s.len() && 0 <= j && j < s.len() && s[i] == s[j] ==> i == j));
}

proof fn lemma_all_distinct_unique<T>(s: Seq<T>)
    requires
        forall|a: int, b: int|
            #![trigger s[a], s[b]]
            0 <= a && a < s.len() && 0 <= b && b < s.len() && a != b ==> s[a] != s[b],
    ensures
        seq_is_unique(s),
{
    reveal(seq_is_unique);
    assert(forall|i: int, j: int|
        #![trigger s[i], s[j]]
        0 <= i && i < s.len() && 0 <= j && j < s.len() && s[i] == s[j] ==> i == j) by {
        assert forall|i: int, j: int|
            #![trigger s[i], s[j]]
            0 <= i && i < s.len() && 0 <= j && j < s.len() && s[i] == s[j] implies i == j by {
            if i != j {
                assert(s[i] != s[j]);
            }
        }
    };
}

pub fn test_unique(endpoints: &Vec<EndPoint>) -> (unique: bool)
    ensures
        unique == seq_is_unique(abstractify_end_points(*endpoints)),
{
    let mut i: usize = 0;
    while i < endpoints.len()
        invariant
            0 <= i && i <= endpoints.len(),
            forall|a: int, b: int|
                #![trigger abstractify_end_points(*endpoints)[a], abstractify_end_points(*endpoints)[b]]
                0 <= a && a < i && 0 <= b && b < endpoints.len() && a != b
                    ==> abstractify_end_points(*endpoints)[a] != abstractify_end_points(*endpoints)[b],
        decreases endpoints.len() - i,
    {
        let mut j: usize = 0;
        while j < endpoints.len()
            invariant
                0 <= i && i < endpoints.len(),
                0 <= j && j <= endpoints.len(),
                forall|a: int, b: int|
                    #![trigger abstractify_end_points(*endpoints)[a], abstractify_end_points(*endpoints)[b]]
                    0 <= a && a < i && 0 <= b && b < endpoints.len() && a != b
                        ==> abstractify_end_points(*endpoints)[a] != abstractify_end_points(*endpoints)[b],
                forall|b: int|
                    #![trigger abstractify_end_points(*endpoints)[i], abstractify_end_points(*endpoints)[b]]
                    0 <= b && b < j && b != i
                        ==> abstractify_end_points(*endpoints)[i] != abstractify_end_points(*endpoints)[b],
            decreases endpoints.len() - j,
        {
            if i != j && do_end_points_match(&endpoints[i], &endpoints[j]) {
                let s = abstractify_end_points(*endpoints);
                assert(s[i as int] == s[j as int]);
                lemma_equal_pair_not_unique(s, i as int, j as int);
                return false;
            }
            j = j + 1;
        }
        i = i + 1;
    };
    let s = abstractify_end_points(*endpoints);
    assert(forall|a: int, b: int|
        #![trigger s[a], s[b]]
        0 <= a && a < s.len() && 0 <= b && b < s.len() && a != b ==> s[a] != s[b]);
    lemma_all_distinct_unique(s);
    return true;
}

} // verus!