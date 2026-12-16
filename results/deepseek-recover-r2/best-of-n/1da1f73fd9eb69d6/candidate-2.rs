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

    proof { reveal(seq_is_unique); }
    assert(abstractify_end_points(*endpoints).len() == endpoints@.len());
    assert(endpoints@.len() == endpoints.len());
    let mut i: usize = 0;
    while i < endpoints.len()
        invariant
            i <= endpoints.len(),
            forall|a: int, b: int|
                0 <= a && a < b && b < i ==> endpoints@[a]@ != endpoints@[b]@,
        decreases endpoints.len() - i,
    {
        let mut j: usize = 0;
        while j < endpoints.len()
            invariant
                i < endpoints.len(),
                j <= endpoints.len(),
                forall|a: int, b: int|
                    0 <= a && a < b && b < i ==> endpoints@[a]@ != endpoints@[b]@,
                forall|k: int|
                    0 <= k && k < j && k != i ==> endpoints@[i]@ != endpoints@[k]@,
            decreases endpoints.len() - j,
        {
            if i != j && do_end_points_match(&endpoints[i], &endpoints[j]) {
                assert(endpoints@[i]@ == endpoints@[j]@);
                assert(abstractify_end_points(*endpoints)[i] == endpoints@[i]@);
                assert(abstractify_end_points(*endpoints)[j] == endpoints@[j]@);
                assert(abstractify_end_points(*endpoints)[i] == abstractify_end_points(*endpoints)[j]);
                assert(0 <= i && i < abstractify_end_points(*endpoints).len());
                assert(0 <= j && j < abstractify_end_points(*endpoints).len());
                assert(i != j);
                assert(!seq_is_unique(abstractify_end_points(*endpoints)));
                return false;
            }
            assert(i == j || endpoints@[i]@ != endpoints@[j]@);
            assert forall|k: int|
                0 <= k && k < j + 1 && k != i ==> endpoints@[i]@ != endpoints@[k]@ by {
                if k < j {
                    assert(endpoints@[i]@ != endpoints@[k]@);
                } else {
                    assert(k == j);
                    assert(endpoints@[i]@ != endpoints@[j]@);
                }
            };
            j = j + 1;
        }
        assert(j == endpoints.len());
        assert forall|a: int, b: int|
            0 <= a && a < b && b < i + 1 ==> endpoints@[a]@ != endpoints@[b]@ by {
            if b < i {
                assert(endpoints@[a]@ != endpoints@[b]@);
            } else {
                assert(b == i);
                assert(endpoints@[i]@ != endpoints@[a]@);
            }
        };
        i = i + 1;
    }
    assert(i == endpoints.len());
    assert(abstractify_end_points(*endpoints).len() == endpoints.len());
    assert forall|a: int, b: int|
        0 <= a && a < abstractify_end_points(*endpoints).len() &&
        0 <= b && b < abstractify_end_points(*endpoints).len() &&
        abstractify_end_points(*endpoints)[a] == abstractify_end_points(*endpoints)[b]
        ==> a == b by {
        assert(abstractify_end_points(*endpoints)[a] == endpoints@[a]@);
        assert(abstractify_end_points(*endpoints)[b] == endpoints@[b]@);
        if a < b {
            assert(endpoints@[a]@ != endpoints@[b]@);
        } else if b < a {
            assert(endpoints@[b]@ != endpoints@[a]@);
        }
    };
    assert(seq_is_unique(abstractify_end_points(*endpoints)));
    return true;

}

} // verus!
