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

proof fn lemma_pairwise_implies_unique(s: Seq<AbstractEndPoint>)
    requires
        forall|i: int, j: int|
            0 <= i < s.len() && 0 <= j < s.len() && i != j ==> s[i] != s[j],
    ensures
        seq_is_unique(s),
    decreases s.len(),
{
    reveal(seq_is_unique);
    if s.len() == 0 {
        assert forall|i: int, j: int|
            #![trigger s[i], s[j]]
            0 <= i && i < s.len() && 0 <= j && j < s.len() && s[i] == s[j] ==> i == j by {
        }
    } else {
        let t = s.take(s.len() - 1);
        lemma_seq_take_len(s, s.len() - 1);
        assert forall|x: int| 0 <= x < t.len() implies t[x] == s[x] by {
            lemma_seq_take_index(s, s.len() - 1, x);
        }
        assert forall|x: int, y: int|
            0 <= x < t.len() && 0 <= y < t.len() && x != y implies t[x] != t[y] by {
            assert(s[x] != s[y]);
        }
        lemma_pairwise_implies_unique(t);
        assert forall|i: int, j: int|
            #![trigger s[i], s[j]]
            0 <= i && i < s.len() && 0 <= j && j < s.len() && s[i] == s[j] ==> i == j by {
            if i != j {
                assert(s[i] != s[j]);
            }
        }
    }
}

pub fn test_unique(endpoints: &Vec<EndPoint>) -> (unique: bool)
    ensures
        unique == seq_is_unique(abstractify_end_points(*endpoints)),
{
    let mut i: usize = 0;
    while i < endpoints.len()
        invariant
            i <= endpoints.len(),
            forall|a: int, b: int|
                0 <= a < i && 0 <= b < endpoints.len() && a != b
                    ==> #[trigger] abstractify_end_points(*endpoints)[a]
                        != abstractify_end_points(*endpoints)[b],
        decreases endpoints.len() - i,
    {
        let mut j: usize = 0;
        while j < endpoints.len()
            invariant
                i < endpoints.len(),
                j <= endpoints.len(),
                forall|b: int|
                    0 <= b < j && b != i
                        ==> #[trigger] abstractify_end_points(*endpoints)[i]
                            != abstractify_end_points(*endpoints)[b],
            decreases endpoints.len() - j,
        {
            if i != j && do_end_points_match(&endpoints[i], &endpoints[j]) {
                proof {
                    reveal(seq_is_unique);
                    let s = abstractify_end_points(*endpoints);
                    assert(s[i] == s[j]);
                    assert(!seq_is_unique(s));
                }
                return false;
            }
            proof {
                let s = abstractify_end_points(*endpoints);
                assert(s[i] != s[j]);
            }
            j = j + 1;
        }
        i = i + 1;
    }
    proof {
        let s = abstractify_end_points(*endpoints);
        assert(i == endpoints.len());
        assert(s.len() == endpoints.len());
        assert forall|a: int, b: int|
            0 <= a < s.len() && 0 <= b < s.len() && a != b implies s[a] != s[b] by {
            assert(abstractify_end_points(*endpoints)[a] != abstractify_end_points(*endpoints)[b]);
        }
        lemma_pairwise_implies_unique(s);
        assert(seq_is_unique(s));
    }
    true
}

} // verus!
