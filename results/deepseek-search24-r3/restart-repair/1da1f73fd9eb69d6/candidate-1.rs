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
                #![trigger endpoints@[a], endpoints@[b]]
                0 <= a && a < i
                    && 0 <= b && b < endpoints.len()
                    && a != b
                    ==> endpoints@[a]@ != endpoints@[b]@,
        decreases endpoints.len() - i,
    {
        let mut j: usize = 0;
        while j < endpoints.len()
            invariant
                0 <= i && i < endpoints.len(),
                0 <= j && j <= endpoints.len(),
                forall|a: int, b: int|
                    #![trigger endpoints@[a], endpoints@[b]]
                    0 <= a && a < i
                        && 0 <= b && b < endpoints.len()
                        && a != b
                        ==> endpoints@[a]@ != endpoints@[b]@,
                forall|b: int|
                    #![trigger endpoints@[b]]
                    0 <= b && b < j && b != i
                        ==> endpoints@[i]@ != endpoints@[b]@,
            decreases endpoints.len() - j,
        {
            if i != j && do_end_points_match(&endpoints[i], &endpoints[j]) {
                proof {
                    reveal(seq_is_unique);
                    let s = abstractify_end_points(*endpoints);
                    assert(s.len() == endpoints.len());
                    assert(s[i as int] == endpoints@[i as int]@);
                    assert(s[j as int] == endpoints@[j as int]@);
                    assert(0 <= i as int && i as int < s.len());
                    assert(0 <= j as int && j as int < s.len());
                    assert(s[i as int] == s[j as int]);
                    assert(i != j);
                    assert(!seq_is_unique(s));
                }
                return false;
            }
            proof {
                assert forall|b: int|
                    0 <= b && b < j + 1 && b != i
                        ==> endpoints@[i]@ != endpoints@[b]@
                by {
                    if b < j {
                        assert(endpoints@[i]@ != endpoints@[b]@);
                    } else {
                        assert(b == j);
                        if i != j {
                            assert(endpoints@[i]@ != endpoints@[j]@);
                        }
                    }
                }
            }
            j = j + 1;
        }
        proof {
            assert forall|a: int, b: int|
                0 <= a && a < i + 1
                    && 0 <= b && b < endpoints.len()
                    && a != b
                    ==> endpoints@[a]@ != endpoints@[b]@
            by {
                if a < i {
                    assert(endpoints@[a]@ != endpoints@[b]@);
                } else {
                    assert(a == i);
                    assert(endpoints@[i]@ != endpoints@[b]@);
                }
            }
        }
        i = i + 1;
    }
    proof {
        reveal(seq_is_unique);
        let s = abstractify_end_points(*endpoints);
        assert(s.len() == endpoints.len());
        assert forall|a: int, b: int|
            0 <= a && a < s.len()
                && 0 <= b && b < s.len()
                && s[a] == s[b]
                ==> a == b
        by {
            assert(s[a] == endpoints@[a]@);
            assert(s[b] == endpoints@[b]@);
            if a != b {
                assert(endpoints@[a]@ != endpoints@[b]@);
            }
        }
        assert(seq_is_unique(s));
    }
    return true;

}

} // verus!
