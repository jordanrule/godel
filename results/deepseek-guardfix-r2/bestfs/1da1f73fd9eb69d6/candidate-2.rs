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
                0 <= a && a < i && 0 <= b && b < endpoints.len() && a != b
                    ==> endpoints@[a]@ != endpoints@[b]@,
        decreases endpoints.len() - i,
    {
        let mut j: usize = 0;
        while j < endpoints.len()
            invariant
                0 <= i && i < endpoints.len(),
                0 <= j && j <= endpoints.len(),
                forall|a: int, b: int|
                    0 <= a && a < i && 0 <= b && b < endpoints.len() && a != b
                        ==> endpoints@[a]@ != endpoints@[b]@,
                forall|k: int|
                    0 <= k && k < j && k != i
                        ==> endpoints@[k]@ != endpoints@[i]@,
            decreases endpoints.len() - j,
        {
            if i != j && do_end_points_match(&endpoints[i], &endpoints[j]) {
                reveal(seq_is_unique);
                assert(endpoints@[i]@ == endpoints@[j]@);
                assert(abstractify_end_points(*endpoints)[i] == endpoints@[i]@);
                assert(abstractify_end_points(*endpoints)[j] == endpoints@[j]@);
                assert(abstractify_end_points(*endpoints)[i]
                    == abstractify_end_points(*endpoints)[j]);
                assert(0 <= i && i < abstractify_end_points(*endpoints).len());
                assert(0 <= j && j < abstractify_end_points(*endpoints).len());
                assert(i != j);
                assert(!seq_is_unique(abstractify_end_points(*endpoints)));
                return false;
            }
            assert(i == j || endpoints@[i]@ != endpoints@[j]@);
            j = j + 1;
        }
        assert forall|b: int|
            0 <= b && b < endpoints.len() && b != i
                implies endpoints@[i]@ != endpoints@[b]@ by {
            assert(endpoints@[b]@ != endpoints@[i]@);
        };
        i = i + 1;
    };
    assert(i == endpoints.len());
    assert(abstractify_end_points(*endpoints).len() == endpoints.len());
    reveal(seq_is_unique);
    assert forall|a: int, b: int|
        0 <= a && a < abstractify_end_points(*endpoints).len()
            && 0 <= b && b < abstractify_end_points(*endpoints).len()
            && abstractify_end_points(*endpoints)[a]
                == abstractify_end_points(*endpoints)[b]
            implies a == b by {
        assert(a < endpoints.len() && b < endpoints.len());
        assert(endpoints@[a]@ == abstractify_end_points(*endpoints)[a]);
        assert(endpoints@[b]@ == abstractify_end_points(*endpoints)[b]);
        assert(endpoints@[a]@ == endpoints@[b]@);
        if a != b {
            assert(endpoints@[a]@ != endpoints@[b]@);
        }
    };
    assert(seq_is_unique(abstractify_end_points(*endpoints)));
    return true;
}

} // verus!
