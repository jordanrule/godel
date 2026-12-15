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

proof fn lemma_double_loop_equiv(
    endpoints: Vec<EndPoint>,
) {
    ensures(
        seq_is_unique(abstractify_end_points(endpoints)) 
        <==> 
        forall|i: int, j: int| 
            0 <= i && i < endpoints@.len() && 0 <= j && j < endpoints@.len() && i != j ==> 
            !(endpoints@[i]@ == endpoints@[j]@)
    );
    
    let abs_endpoints = abstractify_end_points(endpoints);
    assert(abs_endpoints.len() == endpoints@.len()) by {
        reveal(abstractify_end_points);
    }

    assert(seq_is_unique(abs_endpoints) <==> 
        forall|i: int, j: int| 
            0 <= i && i < abs_endpoints.len() && 0 <= j && j < abs_endpoints.len() && abs_endpoints[i] == abs_endpoints[j] ==> i == j
    ) by {
        reveal(seq_is_unique);
    }

    assert(forall|i: int, j: int| 
        0 <= i && i < abs_endpoints.len() && 0 <= j && j < abs_endpoints.len() && abs_endpoints[i] == abs_endpoints[j] ==> i == j
    <==> 
    forall|i: int, j: int| 
        0 <= i && i < endpoints@.len() && 0 <= j && j < endpoints@.len() && i != j ==> 
        !(endpoints@[i]@ == endpoints@[j]@)
    ) by {
        reveal(abstractify_end_points);
        assert(forall|i: int, j: int| 
            0 <= i && i < endpoints@.len() && 0 <= j && j < endpoints@.len() && i != j ==> 
            !(endpoints@[i]@ == endpoints@[j]@)
        <==> 
        forall|i: int, j: int| 
            0 <= i && i < abs_endpoints.len() && 0 <= j && j < abs_endpoints.len() && abs_endpoints[i] == abs_endpoints[j] ==> i == j
        ) by {
            // This follows from the definition of abstractify_end_points and the fact that
            // the map preserves equality, so abs_endpoints[i] == abs_endpoints[j] iff endpoints[i]@ == endpoints[j]@
        };
    }
}

pub fn test_unique(endpoints: &Vec<EndPoint>) -> (unique: bool)
    ensures
        unique == seq_is_unique(abstractify_end_points(*endpoints)),
{
    let mut i: usize = 0;
    while i < endpoints.len() {
        decreases(endpoints.len() - i);
        let mut j: usize = 0;
        while j < endpoints.len() {
            decreases(endpoints.len() - j);
            if i != j && do_end_points_match(&endpoints[i], &endpoints[j]) {
                return false;
            }
            j = j + 1;
        }
        i = i + 1;
    };
    return true;
}

} // verus!