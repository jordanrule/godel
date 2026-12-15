use vstd::prelude::*;

fn main() {}

verus!{

// File: defs.rs
pub struct Execution<T> {
    pub nat_to_state: spec_fn(nat) -> T,
}

impl<T> Execution<T> {

    pub open spec fn suffix(self, pos: nat) -> Self {
        Execution {
            nat_to_state: |i: nat| (self.nat_to_state)(i + pos),
        }
    }

}

#[verifier(reject_recursive_types(T))]
pub struct TempPred<T> {
    pub pred: spec_fn(Execution<T>) -> bool,
}

impl<T> TempPred<T> {

    pub open spec fn new(pred: spec_fn(Execution<T>) -> bool) -> Self {
        TempPred {
            pred: pred,
        }
    }

    pub open spec fn satisfied_by(self, execution: Execution<T>) -> bool {
        (self.pred)(execution)
    }

    pub open spec fn and(self, other: Self) -> Self {
        TempPred::new(|ex: Execution<T>| self.satisfied_by(ex) && other.satisfied_by(ex))
    }

    pub open spec fn or(self, other: Self) -> Self {
        TempPred::new(|ex: Execution<T>| self.satisfied_by(ex) || other.satisfied_by(ex))
    }

    pub open spec fn implies(self, other: Self) -> Self {
        TempPred::new(|ex: Execution<T>| self.satisfied_by(ex) ==> other.satisfied_by(ex))
    }

}


pub open spec fn always<T>(temp_pred: TempPred<T>) -> TempPred<T> {
    TempPred::new(|ex: Execution<T>| forall |i: nat| #[trigger] temp_pred.satisfied_by(ex.suffix(i)))
}

pub open spec fn eventually<T>(temp_pred: TempPred<T>) -> TempPred<T> {
    TempPred::new(|ex: Execution<T>| exists |i: nat| #[trigger] temp_pred.satisfied_by(ex.suffix(i)))
}

pub open spec fn later<T>(temp_pred: TempPred<T>) -> TempPred<T> {
    TempPred::new(|ex: Execution<T>| temp_pred.satisfied_by(ex.suffix(1)))
}

pub open spec fn not<T>(temp_pred: TempPred<T>) -> TempPred<T> {
    TempPred::new(|ex: Execution<T>| !temp_pred.satisfied_by(ex))
}


// File: rules.rs
	#[verifier::external_body]
proof fn later_unfold<T>(ex: Execution<T>, p: TempPred<T>)
    requires later(p).satisfied_by(ex),
    ensures p.satisfied_by(ex.suffix(1)),
	{
		unimplemented!()
	}

	#[verifier::external_body]
proof fn always_unfold<T>(ex: Execution<T>, p: TempPred<T>)
    requires always(p).satisfied_by(ex),
    ensures forall |i: nat| p.satisfied_by(#[trigger] ex.suffix(i)),
	{
		unimplemented!()
	}

	#[verifier::external_body]
proof fn not_eventually_unfold<T>(ex: Execution<T>, p: TempPred<T>)
    requires not(eventually(p)).satisfied_by(ex),
    ensures forall |i| !p.satisfied_by(#[trigger] ex.suffix(i))
	{
		unimplemented!()
	}

	#[verifier::external_body]
proof fn implies_apply<T>(ex: Execution<T>, p: TempPred<T>, q: TempPred<T>)
    requires
        p.implies(q).satisfied_by(ex),
        p.satisfied_by(ex),
    ensures q.satisfied_by(ex),
	{
		unimplemented!()
	}

	#[verifier::external_body]
proof fn always_propagate_forwards<T>(ex: Execution<T>, p: TempPred<T>, i: nat)
    requires always(p).satisfied_by(ex),
    ensures always(p).satisfied_by(ex.suffix(i)),
	{
		unimplemented!()
	}

	#[verifier::external_body]
proof fn always_p_or_eventually_q_rec<T>(ex: Execution<T>, next: TempPred<T>, p: TempPred<T>, q: TempPred<T>, i: nat)
    requires
        forall |idx| p.satisfied_by(ex.suffix(idx)) && next.satisfied_by(ex.suffix(idx)) ==> p.satisfied_by(ex.suffix(idx + 1)) || q.satisfied_by(ex.suffix(idx + 1)),
        forall |idx| next.satisfied_by(#[trigger] ex.suffix(idx)),
        forall |idx| !q.satisfied_by(#[trigger] ex.suffix(idx)),
        p.satisfied_by(ex),
    ensures p.satisfied_by(ex.suffix(i)),
	{
		unimplemented!()
	}

	#[verifier::external_body]
pub proof fn execution_equality<T>(ex1: Execution<T>, ex2: Execution<T>)
    requires forall |i: nat| #[trigger] (ex1.nat_to_state)(i) == (ex2.nat_to_state)(i),
    ensures ex1 == ex2,
	{
		unimplemented!()
	}


proof fn always_p_or_eventually_q<T>(ex: Execution<T>, next: TempPred<T>, p: TempPred<T>, q: TempPred<T>)
    requires
        always(p.and(next).implies(later(p).or(later(q)))).satisfied_by(ex),
        always(next).satisfied_by(ex),
    ensures always(p.implies(always(p).or(eventually(q)))).satisfied_by(ex),
{
    assert forall |i: nat| p.satisfied_by(ex.suffix(i)) implies (always(p).or(eventually(q))).satisfied_by(ex.suffix(i)) by {
        let j = i;
        assert(p.satisfied_by(ex.suffix(j)) implies (always(p).or(eventually(q))).satisfied_by(ex.suffix(j))) by {
            // Case distinction: either p is always true from position j onwards,
            // or there exists some position where q holds.
            assert forall |k: nat| #[trigger] p.satisfied_by(ex.suffix(j + k)) implies (p.satisfied_by(ex.suffix(j + k)) || eventually(q).satisfied_by(ex.suffix(j + k))) by {
                // This is trivially true since p.satisfied_by(ex.suffix(j + k)) => p.satisfied_by(ex.suffix(j + k))
                assert(p.satisfied_by(ex.suffix(j + k)) implies p.satisfied_by(ex.suffix(j + k)) || eventually(q).satisfied_by(ex.suffix(j + k)));
            }

            // Use induction on k to show that either p is always satisfied from j onward,
            // or q becomes satisfied at some point.
            assert forall |k: nat| p.satisfied_by(ex.suffix(j + k)) && next.satisfied_by(ex.suffix(j + k)) implies p.satisfied_by(ex.suffix(j + k + 1)) || q.satisfied_by(ex.suffix(j + k + 1)) by {
                // Apply premise: p.and(next).implies(later(p).or(later(q)))
                let ex_suffix_j = ex.suffix(j);
                let ex_suffix_j_k = ex_suffix_j.suffix(k);
                assert((p.and(next)).satisfied_by(ex_suffix_j_k) implies (later(p).or(later(q))).satisfied_by(ex_suffix_j_k));
                assert(p.satisfied_by(ex_suffix_j_k) && next.satisfied_by(ex_suffix_j_k) implies p.satisfied_by(ex_suffix_j_k.suffix(1)) || q.satisfied_by(ex_suffix_j_k.suffix(1)));
                assert(p.satisfied_by(ex.suffix(j + k)) && next.satisfied_by(ex.suffix(j + k)) implies p.satisfied_by(ex.suffix(j + k + 1)) || q.satisfied_by(ex.suffix(j + k + 1)));
            }

            // Since we have always(next), it follows that next.satisfied_by(ex.suffix(j + k)) for all k
            assert forall |k: nat| p.satisfied_by(ex.suffix(j + k)) && next.satisfied_by(ex.suffix(j + k)) implies p.satisfied_by(ex.suffix(j + k + 1)) || q.satisfied_by(ex.suffix(j + k + 1)) by {
                // Use the assumption that always(next) holds
                assert(next.satisfied_by(ex.suffix(j + k)));
                assert(p.satisfied_by(ex.suffix(j + k)) && next.satisfied_by(ex.suffix(j + k)) implies p.satisfied_by(ex.suffix(j + k + 1)) || q.satisfied_by(ex.suffix(j + k + 1)));
            }

            // Now apply the recursive property to reach conclusion
            if p.satisfied_by(ex.suffix(j)) {
                // We prove that either p remains true forever or q becomes true
                assert forall |k: nat| p.satisfied_by(ex.suffix(j + k)) implies (p.satisfied_by(ex.suffix(j + k)) || eventually(q).satisfied_by(ex.suffix(j + k))) by {
                    assert(p.satisfied_by(ex.suffix(j + k)) implies p.satisfied_by(ex.suffix(j + k)) || eventually(q).satisfied_by(ex.suffix(j + k)));
                }
                // Apply the helper lemma for the induction step
                assert forall |k: nat| p.satisfied_by(ex.suffix(j + k)) implies (p.satisfied_by(ex.suffix(j + k)) || eventually(q).satisfied_by(ex.suffix(j + k))) by {
                    // Induction base case: k = 0
                    assert(p.satisfied_by(ex.suffix(j)) implies p.satisfied_by(ex.suffix(j)) || eventually(q).satisfied_by(ex.suffix(j)));
                }
                // Inductive step
                assert forall |k: nat| p.satisfied_by(ex.suffix(j + k)) && next.satisfied_by(ex.suffix(j + k)) implies p.satisfied_by(ex.suffix(j + k + 1)) || q.satisfied_by(ex.suffix(j + k + 1)) by {
                    // From premise
                    assert(p.satisfied_by(ex.suffix(j + k)) && next.satisfied_by(ex.suffix(j + k)) implies p.satisfied_by(ex.suffix(j + k + 1)) || q.satisfied_by(ex.suffix(j + k + 1)));
                }
                // By induction, we get that either p is always true starting at j or eventually q is true
                assert(p.satisfied_by(ex.suffix(j)) implies always(p).satisfied_by(ex.suffix(j)) || eventually(q).satisfied_by(ex.suffix(j)));
                assert(p.satisfied_by(ex.suffix(j)) implies (always(p).or(eventually(q))).satisfied_by(ex.suffix(j)));
            } else {
                // If p is false at j, the statement still holds vacuously
                assert(true);
            }
        }
    }
    // Finally, we conclude that for all i, p.satisfied_by(ex.suffix(i)) implies (always(p).or(eventually(q))).satisfied_by(ex.suffix(i))
    // Which means that always(p.implies(always(p).or(eventually(q)))).satisfied_by(ex)
    assert(forall |i: nat| p.satisfied_by(ex.suffix(i)) implies (always(p).or(eventually(q))).satisfied_by(ex.suffix(i)));
}

}
