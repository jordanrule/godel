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
                0 <= a < i && 0 <= b < endpoints.len() && a != b
                    ==> #[trigger] endpoints[a as usize]@ != #[trigger] endpoints[b as usize]@,
        decreases endpoints.len() - i,
    {
        let mut j: usize = 0;
        while j < endpoints.len()
            invariant
                j <= endpoints.len(),
                i < endpoints.len(),
                forall|a: int, b: int|
                    0 <= a < i && 0 <= b < endpoints.len() && a != b
                        ==> #[trigger] endpoints[a as usize]@ != #[trigger] endpoints[b as usize]@,
                forall|b: int|
                    0 <= b < j && b != i as int
                        ==> #[trigger] endpoints[i as usize]@ != #[trigger] endpoints[b as usize]@,
            decreases endpoints.len() - j,
        {
            if i != j && do_end_points_match(&endpoints[i], &endpoints[j]) {
                assert(i < endpoints.len() && j < endpoints.len());
                assert(endpoints[i]@ == endpoints[j]@);
                reveal(seq_is_unique);
                assert(abstractify_end_points(*endpoints)[i as int] == endpoints[i]@);
                assert(abstractify_end_points(*endpoints)[j as int] == endpoints[j]@);
                assert(abstractify_end_points(*endpoints)[i as int]
                    == abstractify_end_points(*endpoints)[j as int]);
                assert(i as int != j as int);
                assert(!seq_is_unique(abstractify_end_points(*endpoints)));
                return false;
            }
            assert(endpoints[i]@ != endpoints[j]@);
            j = j + 1;
        }
        assert(forall|b: int|
            0 <= b < endpoints.len() && b != i as int
                ==> #[trigger] endpoints[i as usize]@ != #[trigger] endpoints[b as usize]@);
        i = i + 1;
    }
    reveal(seq_is_unique);
    assert forall|a: int, b: int|
        0 <= a < abstractify_end_points(*endpoints).len()
            && 0 <= b < abstractify_end_points(*endpoints).len()
            && #[trigger] abstractify_end_points(*endpoints)[a]
                == #[trigger] abstractify_end_points(*endpoints)[b]
        implies a == b by {
        assert(abstractify_end_points(*endpoints)[a] == endpoints[a as usize]@);
        assert(abstractify_end_points(*endpoints)[b] == endpoints[b as usize]@);
    }
    assert(seq_is_unique(abstractify_end_points(*endpoints)));
    true
}

} // verus!