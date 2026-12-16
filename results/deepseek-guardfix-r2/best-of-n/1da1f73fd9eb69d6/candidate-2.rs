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
    let s = abstractify_end_points(*endpoints);
    let mut i: usize = 0;
    while i < endpoints.len()
        invariant
            0 <= i <= endpoints.len(),
            s.len() == endpoints.len(),
            seq_is_unique(s.take(i)),
        decreases endpoints.len() - i,
    {
        let mut j: usize = 0;
        while j < endpoints.len()
            invariant
                0 <= i < endpoints.len(),
                0 <= j <= endpoints.len(),
                s.len() == endpoints.len(),
                seq_is_unique(s.take(i)),
                forall|b: int| 0 <= b < j && b != i ==> s[i] != s[b],
            decreases endpoints.len() - j,
        {
            if i != j && do_end_points_match(&endpoints[i], &endpoints[j]) {
                assert(s[i] == s[j]);
                assert(s.take(i)[i] == s[i]);
                assert(0 <= j < s.take(i).len() ==> s.take(i)[j] == s[j]) by {
                    if 0 <= j < s.take(i).len() {
                        assert(s.take(i)[j] == s[j]);
                    }
                }
                assert(seq_is_unique(s.take(i)));
                reveal(seq_is_unique);
                assert(s.take(i)[j] == s[j]);
                assert(s.take(i)[i] == s[i]);
                assert(false);
                return false;
            }
            j = j + 1;
        }
        assert forall|b: int| 0 <= b < i && b != i ==> s[i] != s[b] by {
            assert(0 <= b < endpoints.len());
            assert(s[i] != s[b]);
        }
        assert(seq_is_unique(s.take(i + 1))) by {
            reveal(seq_is_unique);
            assert forall|a: int, b: int|
                0 <= a && a < s.take(i + 1).len() && 0 <= b && b < s.take(i + 1).len()
                    && s.take(i + 1)[a] == s.take(i + 1)[b]
                implies a == b by {
                if a < i && b < i {
                    assert(s.take(i + 1)[a] == s.take(i)[a]);
                    assert(s.take(i + 1)[b] == s.take(i)[b]);
                    assert(seq_is_unique(s.take(i)));
                    assert(a == b);
                } else if a == i && b == i {
                } else if a == i && b < i {
                    assert(s.take(i + 1)[a] == s[i]);
                    assert(s.take(i + 1)[b] == s[b]);
                    assert(s[i] != s[b]);
                } else if b == i && a < i {
                    assert(s.take(i + 1)[a] == s[a]);
                    assert(s.take(i + 1)[b] == s[i]);
                    assert(s[i] != s[a]);
                }
            }
        }
        i = i + 1;
    };
    assert(s.take(s.len()) =~= s);
    assert(seq_is_unique(s));
    return true;
}

} // verus!
