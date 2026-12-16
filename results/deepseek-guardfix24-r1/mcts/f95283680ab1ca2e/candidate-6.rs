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

    assert forall |i: nat| #[trigger] p.implies(always(p).or(eventually(q))).satisfied_by(ex.suffix(i)) by {
        if p.satisfied_by(ex.suffix(i)) {
            // Show always(p).satisfied_by(ex.suffix(i)) or eventually(q).satisfied_by(ex.suffix(i))
            // Case: for all j, p.satisfied_by(ex.suffix(i + j)) -> always(p).satisfied_by(ex.suffix(i))
            if forall |j: nat| p.satisfied_by(#[trigger] ex.suffix(i + j)) {
                assert forall |j: nat| #[trigger] p.satisfied_by(ex.suffix(i).suffix(j)) by {
                    execution_equality(ex.suffix(i).suffix(j), ex.suffix(i + j));
                    assert(p.satisfied_by(ex.suffix(i + j)));
                };
                assert(always(p).satisfied_by(ex.suffix(i)));
            } else {
                // There exists j where !p.satisfied_by(ex.suffix(i + j))
                let j: nat = choose |j: nat| !p.satisfied_by(#[trigger] ex.suffix(i + j));
                assert(!p.satisfied_by(ex.suffix(i + j)));
                // Show eventually(q).satisfied_by(ex.suffix(i)): exists k, q.satisfied_by(ex.suffix(i + k))
                // We know p holds at i, and at i+j it doesn't. By induction, find first k where p fails.
                // Use always_p_or_eventually_q_rec with shifted execution.
                // We need: for all idx, p(ex.suffix(i).suffix(idx)) && next(...) ==> p(...idx+1) || q(...idx+1)
                // This comes from always(p.and(next).implies(later(p).or(later(q)))) at ex.suffix(i)
                always_unfold(ex, p.and(next).implies(later(p).or(later(q))));
                assert(p.and(next).implies(later(p).or(later(q))).satisfied_by(ex.suffix(i)));
                // Now prove by induction on j that q holds somewhere before j
                // Actually use always_p_or_eventually_q_rec to show p at i+j, contradiction
                // Let's do induction on j: if j==0, p at i contradicts !p at i.
                // For j>0, we have p at i and by rec p at i+j.
                // Setup: use always_p_or_eventually_q_rec on ex.suffix(i)
                assert forall |idx: nat| p.satisfied_by(ex.suffix(i).suffix(idx)) && next.satisfied_by(ex.suffix(i).suffix(idx)) 
                    ==> p.satisfied_by(ex.suffix(i).suffix(idx + 1)) || q.satisfied_by(ex.suffix(i).suffix(idx + 1)) by {
                    execution_equality(ex.suffix(i).suffix(idx), ex.suffix(i + idx));
                    execution_equality(ex.suffix(i).suffix(idx + 1), ex.suffix(i + idx + 1));
                    assert(p.and(next).implies(later(p).or(later(q))).satisfied_by(ex.suffix(i + idx)));
                    if p.satisfied_by(ex.suffix(i + idx)) && next.satisfied_by(ex.suffix(i + idx)) {
                        implies_apply(ex.suffix(i + idx), p.and(next), later(p).or(later(q)));
                        assert(later(p).or(later(q)).satisfied_by(ex.suffix(i + idx)));
                        if later(p).satisfied_by(ex.suffix(i + idx)) {
                            later_unfold(ex.suffix(i + idx), p);
                            execution_equality(ex.suffix(i + idx).suffix(1), ex.suffix(i + idx + 1));
                            assert(p.satisfied_by(ex.suffix(i + idx + 1)));
                        } else {
                            later_unfold(ex.suffix(i + idx), q);
                            execution_equality(ex.suffix(i + idx).suffix(1), ex.suffix(i + idx + 1));
                            assert(q.satisfied_by(ex.suffix(i + idx + 1)));
                        }
                    }
                };
                assert forall |idx: nat| next.satisfied_by(#[trigger] ex.suffix(i).suffix(idx)) by {
                    execution_equality(ex.suffix(i).suffix(idx), ex.suffix(i + idx));
                    always_unfold(ex, next);
                    assert(next.satisfied_by(ex.suffix(i + idx)));
                };
                // We want to show q eventually holds, i.e., exists k, q.satisfied_by(ex.suffix(i + k))
                // Suppose forall k, !q.satisfied_by(ex.suffix(i+k)). Then by rec, p at i+j.
                if forall |k: nat| !q.satisfied_by(#[trigger] ex.suffix(i + k)) {
                    assert forall |idx: nat| !q.satisfied_by(#[trigger] ex.suffix(i).suffix(idx)) by {
                        execution_equality(ex.suffix(i).suffix(idx), ex.suffix(i + idx));
                        assert(!q.satisfied_by(ex.suffix(i + idx)));
                    };
                    always_p_or_eventually_q_rec(ex.suffix(i), next, p, q, j);
                    execution_equality(ex.suffix(i).suffix(j), ex.suffix(i + j));
                    assert(p.satisfied_by(ex.suffix(i + j)));
                    assert(false);
                }
                assert(exists |k: nat| q.satisfied_by(#[trigger] ex.suffix(i + k)));
                let k: nat = choose |k: nat| q.satisfied_by(#[trigger] ex.suffix(i + k));
                assert(q.satisfied_by(ex.suffix(i + k)));
                assert(eventually(q).satisfied_by(ex.suffix(i)));
            }
        }
    };

}

}
