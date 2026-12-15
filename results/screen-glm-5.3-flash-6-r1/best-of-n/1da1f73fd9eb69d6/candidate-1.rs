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
            forall|i1: int, j1: int|
                0 <= i1 < i && 0 <= j1 < endpoints.len() && i1 != j1
                    ==> endpoints[i1]@ != endpoints[j1]@,
        decreases endpoints.len() - i,
    {
        let mut j: usize = 0;
        while j < endpoints.len()
            invariant
                i < endpoints.len(),
                j <= endpoints.len(),
                forall|i1: int, j1: int|
                    0 <= i1 < i && 0 <= j1 < endpoints.len() && i1 != j1
                        ==> endpoints[i1]@ != endpoints[j1]@,
                forall|i1: int, j1: int|
                    0 <= i1 <= i && i1 < endpoints.len() && 0 <= j1 < j
                        && j1 < endpoints.len() && i1 != j1
                        ==> endpoints[i1]@ != endpoints[j1]@,
            decreases endpoints.len() - j,
        {
            if i != j && do_end_points_match(&endpoints[i], &endpoints[j]) {
                reveal(seq_is_unique);
                assert(abstractify_end_points(*endpoints)[i] == endpoints[i]@);
                assert(abstractify_end_points(*endpoints)[j] == endpoints[j]@);
                assert(abstractify_end_points(*endpoints)[i]
                    == abstractify_end_points(*endpoints)[j]);
                assert(!seq_is_unique(abstractify_end_points(*endpoints)));
                return false;
            }
            j = j + 1;
        }
        i = i + 1;
    }
    reveal(seq_is_unique);
    assert(abstractify_end_points(*endpoints).len() == endpoints.len());
    assert forall|i: int, j: int|
        0 <= i < abstractify_end_points(*endpoints).len()
            && 0 <= j < abstractify_end_points(*endpoints).len()
            && abstractify_end_points(*endpoints)[i]
                == abstractify_end_points(*endpoints)[j]
        implies i == j by {
        assert(abstractify_end_points(*endpoints)[i] == endpoints[i]@);
        assert(abstractify_end_points(*endpoints)[j] == endpoints[j]@);
    }
    assert(seq_is_unique(abstractify_end_points(*endpoints)));
    true
}

} // verus!
