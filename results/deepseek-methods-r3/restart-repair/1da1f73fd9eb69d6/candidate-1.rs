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
                0 <= a && a < i
                    && 0 <= b && b < endpoints.len()
                    && a != b
                    ==> (*endpoints)@[a]@ != (*endpoints)@[b]@,
        decreases endpoints.len() - i
    {
        let mut j: usize = 0;
        while j < endpoints.len()
            invariant
                i < endpoints.len(),
                j <= endpoints.len(),
                forall|a: int, b: int|
                    0 <= a && a < i
                        && 0 <= b && b < endpoints.len()
                        && a != b
                        ==> (*endpoints)@[a]@ != (*endpoints)@[b]@,
                forall|k: int|
                    0 <= k && k < j && k != i
                        ==> (*endpoints)@[i]@ != (*endpoints)@[k]@,
            decreases endpoints.len() - j
        {
            if i != j && do_end_points_match(&endpoints[i], &endpoints[j]) {
                proof {
                    reveal(seq_is_unique);
                    let s = abstractify_end_points(*endpoints);
                    assert(s[i] == (*endpoints)@[i]@);
                    assert(s[j] == (*endpoints)@[j]@);
                    assert((*endpoints)@[i]@ == (*endpoints)@[j]@);
                    assert(s[i] == s[j]);
                    assert(0 <= i && i < s.len());
                    assert(0 <= j && j < s.len());
                    assert(i != j);
                    assert(!seq_is_unique(s));
                }
                return false;
            }

            proof {
                assert forall|k: int|
                    0 <= k && k < j + 1 && k != i
                        ==> (*endpoints)@[i]@ != (*endpoints)@[k]@
                by {
                    if 0 <= k && k < j + 1 && k != i {
                        if k < j {
                            assert((*endpoints)@[i]@ != (*endpoints)@[k]@);
                        } else {
                            assert(k == j);
                            assert((*endpoints)@[i]@ != (*endpoints)@[j]@);
                        }
                    }
                };
            }

            j = j + 1;
        }

        proof {
            assert forall|a: int, b: int|
                0 <= a && a < i + 1
                    && 0 <= b && b < endpoints.len()
                    && a != b
                    ==> (*endpoints)@[a]@ != (*endpoints)@[b]@
            by {
                if 0 <= a && a < i + 1
                    && 0 <= b && b < endpoints.len()
                    && a != b
                {
                    if a < i {
                        assert((*endpoints)@[a]@ != (*endpoints)@[b]@);
                    } else {
                        assert(a == i);
                        assert(b != i);
                        assert((*endpoints)@[i]@ != (*endpoints)@[b]@);
                    }
                }
            };
        }

        i = i + 1;
    }

    proof {
        reveal(seq_is_unique);
        let s = abstractify_end_points(*endpoints);
        assert(i == endpoints.len());
        assert forall|a: int, b: int|
            0 <= a && a < s.len()
                && 0 <= b && b < s.len()
                && s[a] == s[b]
                ==> a == b
        by {
            if 0 <= a && a < s.len()
                && 0 <= b && b < s.len()
                && s[a] == s[b]
            {
                assert(s[a] == (*endpoints)@[a]@);
                assert(s[b] == (*endpoints)@[b]@);
                if a != b {
                    assert((*endpoints)@[a]@ != (*endpoints)@[b]@);
                }
            }
        };
        assert(seq_is_unique(s));
    }

    return true;

}

} // verus!
