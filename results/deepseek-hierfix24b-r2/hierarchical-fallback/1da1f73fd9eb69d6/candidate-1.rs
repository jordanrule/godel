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
        forall|ii: int, jj: int|
            0 <= ii && ii < i &&
            0 <= jj && jj < endpoints@.len() &&
            ii != jj
            ==> endpoints@[ii]@ != endpoints@[jj]@,
    decreases endpoints.len() - i
{
    let mut j: usize = 0;
    while j < endpoints.len()
        invariant
            i < endpoints.len(),
            j <= endpoints.len(),
            forall|ii: int, jj: int|
                0 <= ii && ii < i &&
                0 <= jj && jj < endpoints@.len() &&
                ii != jj
                ==> endpoints@[ii]@ != endpoints@[jj]@,
            forall|jj: int|
                0 <= jj && jj < j && jj != i
                ==> endpoints@[i]@ != endpoints@[jj]@,
        decreases endpoints.len() - j
    {
        if i != j && do_end_points_match(&endpoints[i], &endpoints[j]) {
            proof {
                reveal(seq_is_unique);
                assert(abstractify_end_points(*endpoints).len() == endpoints@.len());
                assert(abstractify_end_points(*endpoints)[i] == endpoints@[i]@);
                assert(abstractify_end_points(*endpoints)[j] == endpoints@[j]@);
                assert(endpoints@[i]@ == endpoints@[j]@);
                assert(i != j);
                assert(0 <= i && i < abstractify_end_points(*endpoints).len());
                assert(0 <= j && j < abstractify_end_points(*endpoints).len());
                assert(abstractify_end_points(*endpoints)[i]
                    == abstractify_end_points(*endpoints)[j]);
                assert(!seq_is_unique(abstractify_end_points(*endpoints)));
            }
            return false;
        }
        proof {
            assert forall|jj: int|
                0 <= jj && jj < j + 1 && jj != i
                ==> endpoints@[i]@ != endpoints@[jj]@
            by {
                if jj < j {
                    assert(endpoints@[i]@ != endpoints@[jj]@);
                } else {
                    assert(jj == j);
                    assert(i != j);
                    assert(endpoints@[i]@ != endpoints@[j]@);
                }
            };
        }
        j = j + 1;
    }
    proof {
        assert forall|ii: int, jj: int|
            0 <= ii && ii < i + 1 &&
            0 <= jj && jj < endpoints@.len() &&
            ii != jj
            ==> endpoints@[ii]@ != endpoints@[jj]@
        by {
            if ii < i {
                assert(endpoints@[ii]@ != endpoints@[jj]@);
            } else {
                assert(ii == i);
                assert(endpoints@[i]@ != endpoints@[jj]@);
            }
        };
    }
    i = i + 1;
}
proof {
    reveal(seq_is_unique);
    assert(i == endpoints.len());
    assert(abstractify_end_points(*endpoints).len() == endpoints@.len());
    assert forall|ii: int, jj: int|
        0 <= ii && ii < abstractify_end_points(*endpoints).len() &&
        0 <= jj && jj < abstractify_end_points(*endpoints).len() &&
        abstractify_end_points(*endpoints)[ii]
            == abstractify_end_points(*endpoints)[jj]
        implies ii == jj
    by {
        assert(abstractify_end_points(*endpoints)[ii] == endpoints@[ii]@);
        assert(abstractify_end_points(*endpoints)[jj] == endpoints@[jj]@);
        if ii != jj {
            assert(endpoints@[ii]@ != endpoints@[jj]@);
        }
    };
    assert(seq_is_unique(abstractify_end_points(*endpoints)));
}
return true;
}

} // verus!
