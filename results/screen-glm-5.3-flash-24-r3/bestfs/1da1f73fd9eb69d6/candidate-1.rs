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
            forall|a: usize, b: usize|
                a < i && b < endpoints.len() && a != b ==> endpoints[a]@ != endpoints[b]@,
        decreases endpoints.len() - i,
    {
        let mut j: usize = 0;
        while j < endpoints.len()
            invariant
                forall|a: usize, b: usize|
                    a < i && b < endpoints.len() && a != b
                        ==> endpoints[a]@ != endpoints[b]@,
                forall|b: usize|
                    b < j && b != i ==> endpoints[i]@ != endpoints[b]@,
            decreases endpoints.len() - j,
        {
            if i != j && do_end_points_match(&endpoints[i], &endpoints[j]) {
                let s = abstractify_end_points(*endpoints);
                assert(s[i] == endpoints[i]@);
                assert(s[j] == endpoints[j]@);
                assert(s[i] == s[j]);
                reveal(seq_is_unique);
                assert(0 <= i && i < s.len() && 0 <= j && j < s.len());
                assert(!(forall|a: int, b: int|
                    #![trigger s[a], s[b]]
                    0 <= a && a < s.len() && 0 <= b && b < s.len() && s[a] == s[b]
                        ==> a == b));
                return false;
            }
            if i != j {
                assert(!do_end_points_match(&endpoints[i], &endpoints[j]));
                assert(endpoints[i]@ != endpoints[j]@);
            }
            j = j + 1;
        }
        assert(forall|b: usize| b < endpoints.len() && b != i ==> endpoints[i]@ != endpoints[b]@);
        i = i + 1;
    }
    let s = abstractify_end_points(*endpoints);
    assert(forall|k: int| 0 <= k < s.len() ==> s[k] == endpoints[k as usize]@);
    reveal(seq_is_unique);
    assert(forall|a: int, b: int|
        #![trigger s[a], s[b]]
        0 <= a && a < s.len() && 0 <= b && b < s.len() && s[a] == s[b] ==> a == b) by {
        assert(forall|a: usize, b: usize|
            a < endpoints.len() && b < endpoints.len() && a != b
                ==> endpoints[a]@ != endpoints[b]@);
    };
    return true;
}

} // verus!
