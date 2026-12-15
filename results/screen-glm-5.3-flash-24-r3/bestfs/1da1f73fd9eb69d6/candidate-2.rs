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
reveal(seq_is_unique);
        let mut i: usize = 0;
        while i < endpoints.len()
            invariant
                i <= endpoints.len(),
                forall|k: int|
                    #![trigger abstractify_end_points(*endpoints)[k]]
                    0 <= k < i ==> forall|m: int|
                        #![trigger abstractify_end_points(*endpoints)[m]]
                        0 <= m < endpoints.len() && m != k
                            ==> abstractify_end_points(*endpoints)[k]
                                != abstractify_end_points(*endpoints)[m],
            decreases endpoints.len() - i,
        {
            let mut j: usize = 0;
            while j < endpoints.len()
                invariant
                    j <= endpoints.len(),
                    forall|k: int|
                        #![trigger abstractify_end_points(*endpoints)[k]]
                        0 <= k < i ==> forall|m: int|
                            #![trigger abstractify_end_points(*endpoints)[m]]
                            0 <= m < endpoints.len() && m != k
                                ==> abstractify_end_points(*endpoints)[k]
                                    != abstractify_end_points(*endpoints)[m],
                    forall|m: int|
                        #![trigger abstractify_end_points(*endpoints)[m]]
                        0 <= m < j && m != i
                            ==> abstractify_end_points(*endpoints)[i as int]
                                != abstractify_end_points(*endpoints)[m],
                decreases endpoints.len() - j,
            {
                if i != j && do_end_points_match(&endpoints[i], &endpoints[j]) {
                    assert(abstractify_end_points(*endpoints)[i as int] == endpoints[i as int]@);
                    assert(abstractify_end_points(*endpoints)[j as int] == endpoints[j as int]@);
                    assert(abstractify_end_points(*endpoints)[i as int]
                        == abstractify_end_points(*endpoints)[j as int]);
                    assert(i as int != j as int);
                    assert(!seq_is_unique(abstractify_end_points(*endpoints)));
                    return false;
                }
                if i != j {
                    assert(do_end_points_match(&endpoints[i], &endpoints[j]) == false);
                    assert(abstractify_end_points(*endpoints)[i as int] == endpoints[i as int]@);
                    assert(abstractify_end_points(*endpoints)[j as int] == endpoints[j as int]@);
                    assert(abstractify_end_points(*endpoints)[i as int]
                        != abstractify_end_points(*endpoints)[j as int]);
                }
                j = j + 1;
            }
            assert(forall|m: int|
                #![trigger abstractify_end_points(*endpoints)[m]]
                0 <= m < endpoints.len() && m != i as int
                    ==> abstractify_end_points(*endpoints)[i as int]
                        != abstractify_end_points(*endpoints)[m]);
            i = i + 1;
        }
        assert(i == endpoints.len());
        assert forall|a: int, b: int|
            #![trigger abstractify_end_points(*endpoints)[a]]
            #![trigger abstractify_end_points(*endpoints)[b]]
            0 <= a && a < endpoints.len() && 0 <= b && b < endpoints.len()
                && abstractify_end_points(*endpoints)[a]
                    == abstractify_end_points(*endpoints)[b]
            implies a == b
        by {
            if a != b {
                assert(abstractify_end_points(*endpoints)[a]
                    != abstractify_end_points(*endpoints)[b]);
            }
        }
        assert(seq_is_unique(abstractify_end_points(*endpoints)));
        return true;
}

} // verus!
