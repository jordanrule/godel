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
        forall|p: int, q: int|
            0 <= p && p < i as int
            && 0 <= q && q < endpoints.len() as int
            && p != q
            ==> abstractify_end_points(*endpoints)[p]
                != abstractify_end_points(*endpoints)[q],
    decreases endpoints.len() - i,
{
    let mut j: usize = 0;
    while j < endpoints.len()
        invariant
            i < endpoints.len(),
            j <= endpoints.len(),
            forall|p: int, q: int|
                0 <= p && p < i as int
                && 0 <= q && q < endpoints.len() as int
                && p != q
                ==> abstractify_end_points(*endpoints)[p]
                    != abstractify_end_points(*endpoints)[q],
            forall|q: int|
                0 <= q && q < j as int && q != i as int
                ==> abstractify_end_points(*endpoints)[i as int]
                    != abstractify_end_points(*endpoints)[q],
        decreases endpoints.len() - j,
    {
        assert(abstractify_end_points(*endpoints)[i as int] == endpoints[i]@);
        assert(abstractify_end_points(*endpoints)[j as int] == endpoints[j]@);

        if i != j && do_end_points_match(&endpoints[i], &endpoints[j]) {
            assert(endpoints[i]@ == endpoints[j]@);
            assert(abstractify_end_points(*endpoints)[i as int]
                == abstractify_end_points(*endpoints)[j as int]);
            assert(0 <= i as int && i as int < endpoints.len() as int);
            assert(0 <= j as int && j as int < endpoints.len() as int);
            assert(i as int != j as int);
            assert(!seq_is_unique(abstractify_end_points(*endpoints)));
            return false;
        }

        if i != j {
            assert(endpoints[i]@ != endpoints[j]@);
            assert(abstractify_end_points(*endpoints)[i as int]
                != abstractify_end_points(*endpoints)[j as int]);
        }

        j = j + 1;

        assert forall|q: int|
            0 <= q && q < j as int && q != i as int
            implies
                abstractify_end_points(*endpoints)[i as int]
                != abstractify_end_points(*endpoints)[q]
        by {
            if q < (j as int) - 1 {
                assert(abstractify_end_points(*endpoints)[i as int]
                    != abstractify_end_points(*endpoints)[q]);
            } else {
                assert(q == (j as int) - 1);
                assert(abstractify_end_points(*endpoints)[i as int]
                    != abstractify_end_points(*endpoints)[q]);
            }
        };
    }

    assert(j == endpoints.len());

    assert forall|p: int, q: int|
        0 <= p && p < (i as int) + 1
        && 0 <= q && q < endpoints.len() as int
        && p != q
        implies
            abstractify_end_points(*endpoints)[p]
            != abstractify_end_points(*endpoints)[q]
    by {
        if p < i as int {
            assert(abstractify_end_points(*endpoints)[p]
                != abstractify_end_points(*endpoints)[q]);
        } else {
            assert(p == i as int);
            assert(q != i as int);
            assert(q < j as int);
            assert(abstractify_end_points(*endpoints)[i as int]
                != abstractify_end_points(*endpoints)[q]);
        }
    };

    i = i + 1;
}

assert(i == endpoints.len());

assert forall|p: int, q: int|
    0 <= p && p < endpoints.len() as int
    && 0 <= q && q < endpoints.len() as int
    && abstractify_end_points(*endpoints)[p]
        == abstractify_end_points(*endpoints)[q]
    implies p == q
by {
    if p != q {
        assert(abstractify_end_points(*endpoints)[p]
            != abstractify_end_points(*endpoints)[q]);
    }
};

assert(seq_is_unique(abstractify_end_points(*endpoints)));
return true;
}

} // verus!
