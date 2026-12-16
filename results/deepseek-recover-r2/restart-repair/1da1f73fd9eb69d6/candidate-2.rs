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
            0 <= i && i <= endpoints.len(),
            forall|a: int, b: int|
                0 <= a && a < i as int
                    && 0 <= b && b < endpoints.len()
                    && a != b
                    ==> endpoints@[a]@ != endpoints@[b]@,
        decreases endpoints.len() - i,
    {
        let mut j: usize = 0;
        while j < endpoints.len()
            invariant
                0 <= j && j <= endpoints.len(),
                i < endpoints.len(),
                forall|a: int, b: int|
                    0 <= a && a < i as int
                        && 0 <= b && b < endpoints.len()
                        && a != b
                        ==> endpoints@[a]@ != endpoints@[b]@,
                forall|b: int|
                    0 <= b && b < j as int && b != i as int
                        ==> endpoints@[i as int]@ != endpoints@[b]@,
            decreases endpoints.len() - j,
        {
            if i != j && do_end_points_match(&endpoints[i], &endpoints[j]) {
                proof {
                    reveal(seq_is_unique);
                    assert(abstractify_end_points(*endpoints).len() == endpoints.len());
                    assert(abstractify_end_points(*endpoints)[i as int]
                        == endpoints@[i as int]@);
                    assert(abstractify_end_points(*endpoints)[j as int]
                        == endpoints@[j as int]@);
                    assert(endpoints@[i as int]@ == endpoints@[j as int]@);
                    assert(i != j);
                    assert(!seq_is_unique(abstractify_end_points(*endpoints)));
                }
                return false;
            }
            proof {
                if i != j {
                    assert(endpoints@[i as int]@ != endpoints@[j as int]@);
                }
            }
            j = j + 1;
        }
        proof {
            assert(j == endpoints.len());
            assert forall|a: int, b: int|
                0 <= a && a < (i + 1) as int
                    && 0 <= b && b < endpoints.len()
                    && a != b
                    ==> endpoints@[a]@ != endpoints@[b]@
            by {
                if a < i as int {
                    assert(endpoints@[a]@ != endpoints@[b]@);
                } else {
                    assert(a == i as int);
                    assert(b != i as int);
                    assert(b < j as int);
                    assert(endpoints@[i as int]@ != endpoints@[b]@);
                }
            }
        }
        i = i + 1;
    }
    proof {
        assert(i == endpoints.len());
        assert(abstractify_end_points(*endpoints).len() == endpoints.len());
        assert(seq_is_unique(abstractify_end_points(*endpoints))) by {
            reveal(seq_is_unique);
            assert forall|a: int, b: int|
                0 <= a && a < abstractify_end_points(*endpoints).len()
                    && 0 <= b && b < abstractify_end_points(*endpoints).len()
                    && abstractify_end_points(*endpoints)[a]
                        == abstractify_end_points(*endpoints)[b]
                    ==> a == b
            by {
                if a != b {
                    assert(a < endpoints.len());
                    assert(b < endpoints.len());
                    assert(abstractify_end_points(*endpoints)[a]
                        == endpoints@[a]@);
                    assert(abstractify_end_points(*endpoints)[b]
                        == endpoints@[b]@);
                    assert(endpoints@[a]@ != endpoints@[b]@);
                }
            }
        }
    }
    return true;

}

} // verus!
