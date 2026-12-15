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
    let a = abstractify_end_points(*endpoints);
    proof {
        assert(a.len() == endpoints.len());
        assert forall|i: int| 0 <= i < endpoints.len() implies #[trigger] a[i] == endpoints[i]@ by {};
    }
    let mut i: usize = 0;
    while i < endpoints.len()
        invariant
            i <= endpoints.len(),
            forall|i1: int, i2: int|
                0 <= i1 < i && 0 <= i2 < endpoints.len() && i1 != i2 ==> a[i1] != a[i2],
        decreases endpoints.len() - i,
    {
        let mut j: usize = 0;
        while j < endpoints.len()
            invariant
                j <= endpoints.len(),
                i < endpoints.len(),
                forall|j2: int| 0 <= j2 < j ==> a[i as int] != a[j2],
            decreases endpoints.len() - j,
        {
            if i != j && do_end_points_match(&endpoints[i], &endpoints[j]) {
                proof {
                    assert(endpoints[i]@ == endpoints[j]@);
                    assert(a[i as int] == a[j as int]);
                    reveal(seq_is_unique);
                    assert(!seq_is_unique(a));
                }
                return false;
            } else {
                proof {
                    if i != j {
                        assert(do_end_points_match(&endpoints[i], &endpoints[j]) == false);
                        assert(endpoints[i]@ != endpoints[j]@);
                        assert(a[i as int] != a[j as int]);
                    }
                }
            }
            j = j + 1;
        }
        proof {
            assert(j == endpoints.len());
            assert forall|i2: int| 0 <= i2 < endpoints.len() && i2 != i implies a[i as int] != a[i2] by {
                if i2 < i {
                } else {
                    assert(i2 < j);
                }
            };
        }
        i = i + 1;
    }
    proof {
        assert(i == endpoints.len());
        reveal(seq_is_unique);
        assert(seq_is_unique(a));
    }
    return true;
}

} // verus!
