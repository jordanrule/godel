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

proof fn lemma_unique_prefix(endpoints: &Vec<EndPoint>, i: int)
    requires
        0 <= i <= endpoints.len(),
        forall|a: int, b: int|
            #![trigger abstractify_end_points(*endpoints)[a], abstractify_end_points(*endpoints)[b]]
            0 <= a && a < i && 0 <= b && b < endpoints.len() && a != b
                ==> abstractify_end_points(*endpoints)[a] != abstractify_end_points(*endpoints)[b],
    ensures
        forall|a: int, b: int|
            #![trigger abstractify_end_points(*endpoints)[a], abstractify_end_points(*endpoints)[b]]
            0 <= a && a < i && 0 <= b && b < endpoints.len() && a != b
                ==> abstractify_end_points(*endpoints)[a] != abstractify_end_points(*endpoints)[b],
{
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
                #![trigger abstractify_end_points(*endpoints)[a], abstractify_end_points(*endpoints)[b]]
                0 <= a && a < i && 0 <= b && b < endpoints.len() && a != b
                    ==> abstractify_end_points(*endpoints)[a] != abstractify_end_points(*endpoints)[b],
        decreases endpoints.len() - i,
    {
        let mut j: usize = 0;
        while j < endpoints.len()
            invariant
                i < endpoints.len(),
                j <= endpoints.len(),
                forall|a: int, b: int|
                    #![trigger abstractify_end_points(*endpoints)[a], abstractify_end_points(*endpoints)[b]]
                    0 <= a && a < i && 0 <= b && b < endpoints.len() && a != b
                        ==> abstractify_end_points(*endpoints)[a] != abstractify_end_points(*endpoints)[b],
                forall|b: int|
                    #![trigger abstractify_end_points(*endpoints)[b]]
                    0 <= b && b < j && b != i
                        ==> abstractify_end_points(*endpoints)[i as int] != abstractify_end_points(*endpoints)[b],
            decreases endpoints.len() - j,
        {
            if i != j && do_end_points_match(&endpoints[i], &endpoints[j]) {
                reveal(seq_is_unique);
                assert(abstractify_end_points(*endpoints).len() == endpoints.len());
                assert(abstractify_end_points(*endpoints)[i as int] == (endpoints@[i as int])@);
                assert(abstractify_end_points(*endpoints)[j as int] == (endpoints@[j as int])@);
                assert((endpoints@[i as int])@ == (endpoints@[j as int])@);
                assert(abstractify_end_points(*endpoints)[i as int] == abstractify_end_points(*endpoints)[j as int]);
                assert(0 <= i as int && i as int < abstractify_end_points(*endpoints).len());
                assert(0 <= j as int && j as int < abstractify_end_points(*endpoints).len());
                assert(i as int != j as int);
                assert(!seq_is_unique(abstractify_end_points(*endpoints)));
                return false;
            }
            if i != j {
                assert((endpoints@[i as int])@ != (endpoints@[j as int])@);
                assert(abstractify_end_points(*endpoints)[i as int] != abstractify_end_points(*endpoints)[j as int]);
            }
            j = j + 1;
        }
        proof {
            assert forall|a: int, b: int|
                #![trigger abstractify_end_points(*endpoints)[a], abstractify_end_points(*endpoints)[b]]
                0 <= a && a < i + 1 && 0 <= b && b < endpoints.len() && a != b
                    ==> abstractify_end_points(*endpoints)[a] != abstractify_end_points(*endpoints)[b]
            by {
                if a < i {
                    assert(abstractify_end_points(*endpoints)[a] != abstractify_end_points(*endpoints)[b]);
                } else {
                    assert(a == i as int);
                    assert(abstractify_end_points(*endpoints)[i as int] != abstractify_end_points(*endpoints)[b]);
                }
            };
        }
        i = i + 1;
    };
    reveal(seq_is_unique);
    assert(abstractify_end_points(*endpoints).len() == endpoints.len());
    proof {
        assert forall|a: int, b: int|
            #![trigger abstractify_end_points(*endpoints)[a], abstractify_end_points(*endpoints)[b]]
            0 <= a && a < abstractify_end_points(*endpoints).len() &&
            0 <= b && b < abstractify_end_points(*endpoints).len() &&
            abstractify_end_points(*endpoints)[a] == abstractify_end_points(*endpoints)[b]
                ==> a == b
        by {
            if a != b {
                assert(abstractify_end_points(*endpoints)[a] != abstractify_end_points(*endpoints)[b]);
            }
        };
    }
    assert(seq_is_unique(abstractify_end_points(*endpoints)));
    return true;
}

} // verus!
