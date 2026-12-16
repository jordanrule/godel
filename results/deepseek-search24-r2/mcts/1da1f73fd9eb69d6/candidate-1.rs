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
            i <= endpoints.len(),
            forall|a: int, b: int|
                0 <= a && a < i && 0 <= b && b < endpoints.len() && a != b
                    ==> endpoints@[a]@ != endpoints@[b]@,
        decreases endpoints.len() - i,
    {
        let mut j: usize = 0;
        while j < endpoints.len()
            invariant
                j <= endpoints.len(),
                forall|k: int|
                    0 <= k && k < j && k != i ==> endpoints@[i]@ != endpoints@[k]@,
            decreases endpoints.len() - j,
        {
            if i != j && do_end_points_match(&endpoints[i], &endpoints[j]) {
                assert(!seq_is_unique(abstractify_end_points(*endpoints))) by {
                    reveal(seq_is_unique);
                    let s = abstractify_end_points(*endpoints);
                    assert(s[i as int] == endpoints@[i as int]@);
                    assert(s[j as int] == endpoints@[j as int]@);
                    assert(0 <= i as int && i as int < s.len());
                    assert(0 <= j as int && j as int < s.len());
                    assert(s[i as int] == s[j as int]);
                    assert(i as int != j as int);
                }
                return false;
            }
            j = j + 1;
            assert forall|k: int|
                0 <= k && k < j && k != i implies endpoints@[i]@ != endpoints@[k]@
            by {
                if k < j - 1 {
                    assert(endpoints@[i]@ != endpoints@[k]@);
                } else {
                    assert(k == j - 1);
                    assert(!(i != k && endpoints@[i]@ == endpoints@[k]@)) by {
                        if i != k && endpoints@[i]@ == endpoints@[k]@ {
                            assert(do_end_points_match(&endpoints[i], &endpoints[k])) by {
                                assert(endpoints[i]@ == endpoints[k]@);
                            }
                            assert(false);
                        }
                    }
                }
            }
        }
        i = i + 1;
        assert forall|a: int, b: int|
            0 <= a && a < i && 0 <= b && b < endpoints.len() && a != b
                implies endpoints@[a]@ != endpoints@[b]@
        by {
            if a < i - 1 {
                assert(endpoints@[a]@ != endpoints@[b]@);
            } else {
                assert(a == i - 1);
                if b < a {
                    assert(endpoints@[a]@ != endpoints@[b]@);
                } else {
                    assert(b > a);
                    assert(endpoints@[a]@ != endpoints@[b]@);
                }
            }
        }
    };
    assert(seq_is_unique(abstractify_end_points(*endpoints))) by {
        reveal(seq_is_unique);
        let s = abstractify_end_points(*endpoints);
        assert forall|x: int, y: int|
            0 <= x && x < s.len() && 0 <= y && y < s.len() && s[x] == s[y]
                implies x == y
        by {
            if x != y {
                assert(endpoints@[x]@ != endpoints@[y]@);
                assert(s[x] == endpoints@[x]@);
                assert(s[y] == endpoints@[y]@);
            }
        }
    }
    return true;
}

} // verus!
