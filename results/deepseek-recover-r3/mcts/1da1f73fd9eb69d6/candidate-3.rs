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

proof fn lemma_abstractify_index(endpoints: Vec<EndPoint>, a: int)
    requires
        0 <= a && a < endpoints@.len(),
    ensures
        abstractify_end_points(endpoints)[a] == endpoints@[a]@,
{
    reveal(abstractify_end_points);
    assert(abstractify_end_points(endpoints) =~= endpoints@.map(|i, end_point: EndPoint| end_point@));
    assert(endpoints@.map(|i, end_point: EndPoint| end_point@)[a] == endpoints@[a]@);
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
                forall|b: int|
                    0 <= b && b < j && b != i
                        ==> endpoints@[i]@ != endpoints@[b]@,
            decreases endpoints.len() - j,
        {
            if i != j && do_end_points_match(&endpoints[i], &endpoints[j]) {
                proof {
                    lemma_abstractify_index(*endpoints, i as int);
                    lemma_abstractify_index(*endpoints, j as int);
                    assert(abstractify_end_points(*endpoints)[i as int] == endpoints@[i as int]@);
                    assert(abstractify_end_points(*endpoints)[j as int] == endpoints@[j as int]@);
                    assert(endpoints@[i as int]@ == endpoints@[j as int]@);
                    assert(abstractify_end_points(*endpoints)[i as int]
                        == abstractify_end_points(*endpoints)[j as int]);
                    assert(!seq_is_unique(abstractify_end_points(*endpoints)));
                }
                return false;
            }
            j = j + 1;
        }
        i = i + 1;
    };
    proof {
        reveal(seq_is_unique);
        assert forall|a: int, b: int|
            0 <= a && a < abstractify_end_points(*endpoints).len()
                && 0 <= b && b < abstractify_end_points(*endpoints).len()
                && abstractify_end_points(*endpoints)[a] == abstractify_end_points(*endpoints)[b]
            implies a == b by {
            if a != b {
                lemma_abstractify_index(*endpoints, a);
                lemma_abstractify_index(*endpoints, b);
                assert(endpoints@[a]@ == endpoints@[b]@);
            }
        };
    }
    return true;
}

} // verus!