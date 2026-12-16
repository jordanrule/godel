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
            forall|k: int, l: int|
                0 <= k < i && 0 <= l < endpoints.len() && k != l
                    ==> endpoints@[k]@ != endpoints@[l]@,
        decreases endpoints.len() - i,
    {
        let mut j: usize = 0;
        while j < endpoints.len()
            invariant
                0 <= j <= endpoints.len(),
                i < endpoints.len(),
                0 <= i <= endpoints.len(),
                forall|k: int, l: int|
                    0 <= k < i && 0 <= l < endpoints.len() && k != l
                        ==> endpoints@[k]@ != endpoints@[l]@,
                forall|k: int|
                    0 <= k < j && k != i
                        ==> endpoints@[k]@ != endpoints@[i]@,
            decreases endpoints.len() - j,
        {
            if i != j && do_end_points_match(&endpoints[i], &endpoints[j]) {
                proof {
                    let s = abstractify_end_points(*endpoints);
                    assert(s.len() == endpoints.len());
                    assert(s[i] == endpoints@[i]@);
                    assert(s[j] == endpoints@[j]@);
                    assert(s[i] == s[j]);
                    assert(0 <= i && i < s.len());
                    assert(0 <= j && j < s.len());
                    assert(i != j);
                    assert(!seq_is_unique(s)) by {
                        reveal(seq_is_unique);
                    }
                }
                return false;
            }
            proof {
                if j != i {
                    assert(endpoints@[j]@ != endpoints@[i]@);
                }
                assert forall|k: int|
                    0 <= k < j + 1 && k != i
                        ==> endpoints@[k]@ != endpoints@[i]@ by {
                    if k < j {
                        assert(endpoints@[k]@ != endpoints@[i]@);
                    } else {
                        assert(k == j);
                        assert(endpoints@[j]@ != endpoints@[i]@);
                    }
                }
            }
            j = j + 1;
        }
        proof {
            assert forall|k: int, l: int|
                0 <= k < i + 1 && 0 <= l < endpoints.len() && k != l
                    ==> endpoints@[k]@ != endpoints@[l]@ by {
                if k < i {
                    assert(endpoints@[k]@ != endpoints@[l]@);
                } else {
                    assert(k == i);
                    assert(l != i);
                    assert(endpoints@[l]@ != endpoints@[i]@);
                    assert(endpoints@[i]@ != endpoints@[l]@);
                }
            }
        }
        i = i + 1;
    }
    proof {
        let s = abstractify_end_points(*endpoints);
        assert(s.len() == endpoints.len());
        assert(seq_is_unique(s)) by {
            reveal(seq_is_unique);
            assert forall|a: int, b: int|
                0 <= a && a < s.len() && 0 <= b && b < s.len() && s[a] == s[b]
                    ==> a == b by {
                assert(s[a] == endpoints@[a]@);
                assert(s[b] == endpoints@[b]@);
                assert(endpoints@[a]@ == endpoints@[b]@);
                if a != b {
                    assert(endpoints@[a]@ != endpoints@[b]@);
                }
            }
        }
    }
    return true;
}

} // verus!
