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

pub fn test_unique(endpoints: &Vec<EndPoint>) -> (unique: bool)
    ensures
        unique == seq_is_unique(abstractify_end_points(*endpoints)),
{
    let mut i: usize = 0;
    while i < endpoints.len()
        invariant
            0 <= i <= endpoints.len(),
            seq_is_unique(abstractify_end_points(*endpoints).take(i)),
        decreases endpoints.len() - i,
    {
        let mut j: usize = 0;
        while j < endpoints.len()
            invariant
                0 <= i < endpoints.len(),
                0 <= j <= endpoints.len(),
                seq_is_unique(abstractify_end_points(*endpoints).take(i)),
                forall|b: int|
                    0 <= b && b < j && b != i ==>
                        abstractify_end_points(*endpoints)[i] != abstractify_end_points(*endpoints)[b],
            decreases endpoints.len() - j,
        {
            if i != j && do_end_points_match(&endpoints[i], &endpoints[j]) {
                reveal(seq_is_unique);
                assert(abstractify_end_points(*endpoints)[i] == abstractify_end_points(*endpoints)[j]);
                assert(!seq_is_unique(abstractify_end_points(*endpoints)));
                return false;
            }
            j = j + 1;
        }
        proof {
            reveal(seq_is_unique);
            let s = abstractify_end_points(*endpoints);
            lemma_seq_take_len(s, i + 1);
            lemma_seq_take_index(s, i + 1, i);
            assert(s.take(i + 1)[i] == s[i]);
            assert forall|x: int, y: int|
                #![trigger s.take(i + 1)[x], s.take(i + 1)[y]]
                0 <= x && x < s.take(i + 1).len() && 0 <= y && y < s.take(i + 1).len()
                    && s.take(i + 1)[x] == s.take(i + 1)[y] implies x == y
            by {
                if x < i && y < i {
                    lemma_seq_take_index(s, i + 1, x);
                    lemma_seq_take_index(s, i + 1, y);
                    assert(s.take(i)[x] == s.take(i)[y]);
                } else if x < i && y == i {
                    lemma_seq_take_index(s, i + 1, x);
                    lemma_seq_take_index(s, i + 1, y);
                    assert(s.take(i)[x] == s[x]);
                    assert(s.take(i + 1)[y] == s[i]);
                    assert(s[x] != s[i]);
                } else if x == i && y < i {
                    lemma_seq_take_index(s, i + 1, x);
                    lemma_seq_take_index(s, i + 1, y);
                    assert(s.take(i)[y] == s[y]);
                    assert(s.take(i + 1)[x] == s[i]);
                    assert(s[y] != s[i]);
                } else {
                    assert(x == i && y == i);
                }
            }
            assert(seq_is_unique(s.take(i + 1)));
        }
        i = i + 1;
    };
    proof {
        let s = abstractify_end_points(*endpoints);
        lemma_seq_take_len(s, endpoints.len());
        assert(s.take(endpoints.len()) =~= s);
        assert(seq_is_unique(s));
    }
    return true;
}

} // verus!
