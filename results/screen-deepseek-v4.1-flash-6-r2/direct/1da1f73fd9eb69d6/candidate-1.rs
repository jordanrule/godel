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
let ghost s = abstractify_end_points(*endpoints);
    assert(s.len() == endpoints.len());
    let mut i: usize = 0;
    while i < endpoints.len()
        invariant
            i <= endpoints.len(),
            s.len() == endpoints.len(),
            forall|a: int, b: int|
                #![trigger s[a], s[b]]
                0 <= a && a < i as int && 0 <= b && b < endpoints.len() && a != b
                    ==> s[a] != s[b],
        decreases endpoints.len() - i,
    {
        let mut j: usize = 0;
        while j < endpoints.len()
            invariant
                i < endpoints.len(),
                j <= endpoints.len(),
                s.len() == endpoints.len(),
                forall|a: int, b: int|
                    #![trigger s[a], s[b]]
                    0 <= a && a < i as int && 0 <= b && b < endpoints.len() && a != b
                        ==> s[a] != s[b],
                forall|b: int|
                    #![trigger s[b]]
                    0 <= b && b < j as int && b != i as int ==> s[i as int] != s[b],
            decreases endpoints.len() - j,
        {
            if i != j && do_end_points_match(&endpoints[i], &endpoints[j]) {
                reveal(seq_is_unique);
                assert(s[i as int] == (*endpoints)@[i as int]@);
                assert(s[j as int] == (*endpoints)@[j as int]@);
                assert(s[i as int] == s[j as int]);
                assert(0 <= i as int && i as int < s.len());
                assert(0 <= j as int && j as int < s.len());
                assert(i as int != j as int);
                assert(!seq_is_unique(s));
                return false;
            }
            if i != j {
                assert(s[i as int] == (*endpoints)@[i as int]@);
                assert(s[j as int] == (*endpoints)@[j as int]@);
                assert(s[i as int] != s[j as int]);
            }
            j = j + 1;
        }
        assert forall|a: int, b: int|
            #![trigger s[a], s[b]]
            0 <= a && a < (i as int) + 1 && 0 <= b && b < endpoints.len() && a != b
                ==> s[a] != s[b]
        by {
            if a < i as int {
                assert(s[a] != s[b]);
            } else {
                assert(a == i as int);
                assert(s[i as int] != s[b]);
            }
        };
        i = i + 1;
    }
    reveal(seq_is_unique);
    assert forall|a: int, b: int|
        #![trigger s[a], s[b]]
        0 <= a && a < s.len() && 0 <= b && b < s.len() && s[a] == s[b]
            ==> a == b
    by {
        if a != b {
            assert(s[a] != s[b]);
        }
    };
    assert(seq_is_unique(s));
    return true;
}

} // verus!
