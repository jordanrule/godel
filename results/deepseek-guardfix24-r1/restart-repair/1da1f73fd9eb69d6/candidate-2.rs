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
            forall|p: int, q: int|
                0 <= p && p < i as int
                && 0 <= q && q < endpoints@.len()
                && p != q
                ==> endpoints@[p]@ != endpoints@[q]@,
        decreases endpoints.len() - i,
    {
        let mut j: usize = 0;
        while j < endpoints.len()
            invariant
                i < endpoints.len(),
                j <= endpoints.len(),
                forall|p: int, q: int|
                    0 <= p && p < i as int
                    && 0 <= q && q < endpoints@.len()
                    && p != q
                    ==> endpoints@[p]@ != endpoints@[q]@,
                forall|q: int|
                    0 <= q && q < j as int && i as int != q
                    ==> endpoints@[i as int]@ != endpoints@[q]@,
            decreases endpoints.len() - j,
        {
            if i != j && do_end_points_match(&endpoints[i], &endpoints[j]) {
                proof {
                    reveal(seq_is_unique);
                    let a = abstractify_end_points(*endpoints);
                    assert(a.len() == endpoints.len());
                    assert(a[i as int] == endpoints@[i as int]@);
                    assert(a[j as int] == endpoints@[j as int]@);
                    assert(a[i as int] == a[j as int]);
                    assert(0 <= i as int && i as int < a.len());
                    assert(0 <= j as int && j as int < a.len());
                    assert(i as int != j as int);
                    assert(!seq_is_unique(a));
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
            assert forall|p: int, q: int|
                0 <= p && p < i as int + 1
                && 0 <= q && q < endpoints@.len()
                && p != q
                implies endpoints@[p]@ != endpoints@[q]@ by {
                    if p < i as int {
                        assert(endpoints@[p]@ != endpoints@[q]@);
                    } else {
                        assert(p == i as int);
                        assert(i as int != q);
                        assert(endpoints@[i as int]@ != endpoints@[q]@);
                    }
                };
        }
        i = i + 1;
    };
    proof {
        reveal(seq_is_unique);
        let a = abstractify_end_points(*endpoints);
        assert(a.len() == endpoints.len());
        assert forall|p: int, q: int|
            0 <= p && p < a.len()
            && 0 <= q && q < a.len()
            && a[p] == a[q]
            implies p == q by {
                if p != q {
                    assert(a[p] == endpoints@[p]@);
                    assert(a[q] == endpoints@[q]@);
                    assert(endpoints@[p]@ != endpoints@[q]@);
                }
            };
        assert(seq_is_unique(a));
    }
    return true;

}

} // verus!
