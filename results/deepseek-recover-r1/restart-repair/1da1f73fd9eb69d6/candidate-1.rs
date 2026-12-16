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
            #![trigger abstractify_end_points(*endpoints)[a], abstractify_end_points(*endpoints)[b]]
            0 <= a && a < i as int
                && 0 <= b && b < endpoints.len() as int
                && a != b
                ==> abstractify_end_points(*endpoints)[a]
                    != abstractify_end_points(*endpoints)[b],
    decreases endpoints.len() - i,
{
    let mut j: usize = 0;
    while j < endpoints.len()
        invariant
            0 <= i && i < endpoints.len(),
            0 <= j && j <= endpoints.len(),
            forall|a: int, b: int|
                #![trigger abstractify_end_points(*endpoints)[a], abstractify_end_points(*endpoints)[b]]
                0 <= a && a < i as int
                    && 0 <= b && b < endpoints.len() as int
                    && a != b
                    ==> abstractify_end_points(*endpoints)[a]
                        != abstractify_end_points(*endpoints)[b],
            forall|b: int|
                #![trigger abstractify_end_points(*endpoints)[i as int], abstractify_end_points(*endpoints)[b]]
                0 <= b && b < j as int && b != i as int
                    ==> abstractify_end_points(*endpoints)[i as int]
                        != abstractify_end_points(*endpoints)[b],
        decreases endpoints.len() - j,
    {
        if i != j && do_end_points_match(&endpoints[i], &endpoints[j]) {
            reveal(seq_is_unique);
            assert(endpoints[i]@ == endpoints[j]@);
            assert(abstractify_end_points(*endpoints)[i as int]
                == abstractify_end_points(*endpoints)[j as int]);
            assert(0 <= i as int && i as int < abstractify_end_points(*endpoints).len());
            assert(0 <= j as int && j as int < abstractify_end_points(*endpoints).len());
            assert(i as int != j as int);
            assert(!seq_is_unique(abstractify_end_points(*endpoints)));
            return false;
        }

        assert forall|b: int|
            #![trigger abstractify_end_points(*endpoints)[i as int], abstractify_end_points(*endpoints)[b]]
            0 <= b && b < j as int + 1 && b != i as int
                ==> abstractify_end_points(*endpoints)[i as int]
                    != abstractify_end_points(*endpoints)[b]
        by {
            if b < j as int {
                assert(abstractify_end_points(*endpoints)[i as int]
                    != abstractify_end_points(*endpoints)[b]);
            } else {
                assert(b == j as int);
                assert(i as int != j as int);
                assert(endpoints[i]@ != endpoints[j]@);
                assert(abstractify_end_points(*endpoints)[i as int]
                    != abstractify_end_points(*endpoints)[j as int]);
            }
        };

        j = j + 1;
    }

    assert forall|a: int, b: int|
        #![trigger abstractify_end_points(*endpoints)[a], abstractify_end_points(*endpoints)[b]]
        0 <= a && a < i as int + 1
            && 0 <= b && b < endpoints.len() as int
            && a != b
            ==> abstractify_end_points(*endpoints)[a]
                != abstractify_end_points(*endpoints)[b]
    by {
        if a < i as int {
            assert(abstractify_end_points(*endpoints)[a]
                != abstractify_end_points(*endpoints)[b]);
        } else {
            assert(a == i as int);
            assert(b != i as int);
            assert(abstractify_end_points(*endpoints)[i as int]
                != abstractify_end_points(*endpoints)[b]);
        }
    };

    i = i + 1;
}

reveal(seq_is_unique);
assert(abstractify_end_points(*endpoints).len() == endpoints.len() as int);
assert forall|a: int, b: int|
    #![trigger abstractify_end_points(*endpoints)[a], abstractify_end_points(*endpoints)[b]]
    0 <= a && a < abstractify_end_points(*endpoints).len()
        && 0 <= b && b < abstractify_end_points(*endpoints).len()
        && abstractify_end_points(*endpoints)[a]
            == abstractify_end_points(*endpoints)[b]
        ==> a == b
by {
    if a != b {
        assert(abstractify_end_points(*endpoints)[a]
            != abstractify_end_points(*endpoints)[b]);
    }
};
assert(seq_is_unique(abstractify_end_points(*endpoints)));
return true;
}

} // verus!
