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

proof fn lemma_unique_implies_false(
    endpoints: Vec<EndPoint>,
    i: int,
    j: int,
) requires
    0 <= i < endpoints@.len(),
    0 <= j < endpoints@.len(),
    i != j,
    endpoints@[i]@ == endpoints@[j]@,
    forall<k1: int, k2: int|
        #![trigger endpoints@[k1]@, endpoints@[k2]@]
        0 <= k1 && k1 < endpoints@.len() && 0 <= k2 && k2 < endpoints@.len() && k1 != k2 ==> endpoints@[k1]@ != endpoints@[k2]@],
    ensures
    false,
{
    assert(endpoints@[i]@ == endpoints@[j]@);
    assert(endpoints@[i]@ != endpoints@[j]@) by {
        reveal(seq_is_unique);
        assert(forall|k1: int, k2: int|
            #![trigger endpoints@[k1]@, endpoints@[k2]@]
            0 <= k1 && k1 < endpoints@.len() && 0 <= k2 && k2 < endpoints@.len() && k1 != k2 ==> endpoints@[k1]@ != endpoints@[k2]@);
        assert(0 <= i && i < endpoints@.len());
        assert(0 <= j && j < endpoints@.len());
        assert(i != j);
        assert(endpoints@[i]@ != endpoints@[j]@);
    }
}

pub fn test_unique(endpoints: &Vec<EndPoint>) -> (unique: bool)
    ensures
        unique == seq_is_unique(abstractify_end_points(*endpoints)),
{
    let mut i: usize = 0;
    while i < endpoints.len() {
        invariant
            0 <= i && i <= endpoints.len(),
            forall|k: int| 0 <= k && k < i ==> 
                !exists|j: int| 0 <= j && j < endpoints@.len() && j != k && endpoints@[k]@ == endpoints@[j]@,
        decreases endpoints.len() - i,
    {
        let mut j: usize = 0;
        while j < endpoints.len() {
            invariant
                0 <= j && j <= endpoints.len(),
                forall|k: int| 0 <= k && k < i ==> 
                    !exists|l: int| 0 <= l && l < endpoints@.len() && l != k && endpoints@[k]@ == endpoints@[l]@,
                forall|k: int| 0 <= k && k < i ==> 
                    !exists|l: int| 0 <= l && l < j && l != k && endpoints@[k]@ == endpoints@[l]@,
            decreases endpoints.len() - j,
            {
                if i != j && do_end_points_match(&endpoints[i], &endpoints[j]) {
                    assert(endpoints@[i]@ == endpoints@[j]@) by {
                        reveal(do_end_points_match);
                        assert(do_end_points_match(&endpoints[i], &endpoints[j]));
                    }
                    assert(!seq_is_unique(abstractify_end_points(*endpoints))) by {
                        reveal(seq_is_unique);
                        lemma_unique_implies_false(*endpoints, i as int, j as int);
                    }
                    return false;
                }
                j = j + 1;
            }
        }
        i = i + 1;
    };
    return true;
}

} // verus!