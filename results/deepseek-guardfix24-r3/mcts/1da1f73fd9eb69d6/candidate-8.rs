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
            0 <= i <= endpoints.len(),
            forall|k: int, l: int|
                #![trigger endpoints@[k], endpoints@[l]]
                0 <= k && k < i && 0 <= l && l < endpoints.len() && k != l
                    ==> endpoints@[k]@ != endpoints@[l]@,
        decreases endpoints.len() - i,
    {
        let mut j: usize = 0;
        while j < endpoints.len()
            invariant
                0 <= j <= endpoints.len(),
                i < endpoints.len(),
                forall|k: int, l: int|
                    #![trigger endpoints@[k], endpoints@[l]]
                    0 <= k && k < i && 0 <= l && l < endpoints.len() && k != l
                        ==> endpoints@[k]@ != endpoints@[l]@,
                forall|l: int|
                    #![trigger endpoints@[i as int], endpoints@[l]]
                    0 <= l && l < j && l != i
                        ==> endpoints@[i as int]@ != endpoints@[l]@,
            decreases endpoints.len() - j,
        {
            if i != j && do_end_points_match(&endpoints[i], &endpoints[j]) {
                assert(abstractify_end_points(*endpoints)[i as int] == endpoints@[i as int]@);
                assert(abstractify_end_points(*endpoints)[j as int] == endpoints@[j as int]@);
                assert(abstractify_end_points(*endpoints)[i as int]
                    == abstractify_end_points(*endpoints)[j as int]);
                reveal(seq_is_unique);
                assert(!seq_is_unique(abstractify_end_points(*endpoints)));
                return false;
            }
            if i != j {
                assert(endpoints@[i as int]@ != endpoints@[j as int]@);
            }
            j = j + 1;
        }
        i = i + 1;
    };
    assert(i == endpoints.len());
    assert forall|k: int, l: int|
        #![trigger endpoints@[k], endpoints@[l]]
        0 <= k && k < endpoints.len() && 0 <= l && l < endpoints.len()
            && endpoints@[k]@ == endpoints@[l]@
        implies k == l by {
        if k != l {
            assert(endpoints@[k]@ != endpoints@[l]@);
        }
    };
    assert forall|k: int|
        0 <= k && k < abstractify_end_points(*endpoints).len()
        implies abstractify_end_points(*endpoints)[k] == endpoints@[k]@ by {
        assert(abstractify_end_points(*endpoints)[k] == endpoints@[k]@);
    };
    reveal(seq_is_unique);
    assert(seq_is_unique(abstractify_end_points(*endpoints)));
    return true;

}

} // verus!
