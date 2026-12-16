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
            // Prove always(p).or(eventually(q)) holds at ex.suffix(i)
            // Case split: either p holds at all suffixes, or eventually q holds.
            // We prove: forall j, p.satisfied_by(ex.suffix(i + j)) || eventually(q).satisfied_by(ex.suffix(i)).
            // Actually we need: always(p).satisfied_by(ex.suffix(i)) || eventually(q).satisfied_by(ex.suffix(i)).
            // Prove by contradiction: if not always(p) at suffix(i), then eventually q at suffix(i).
            if !always(p).satisfied_by(ex.suffix(i)) {
                // not always(p) means exists j with !p at suffix(i+j)
                // We use not_eventually_unfold style reasoning: prove eventually(q) at suffix(i)
                // Show: forall idx, !q at suffix(i+idx) leads to contradiction
                // First derive transition fact
                assert forall |idx: nat| p.satisfied_by(ex.suffix(i + idx)) && next.satisfied_by(ex.suffix(i + idx))
                    ==> p.satisfied_by(ex.suffix(i + idx + 1)) || q.satisfied_by(ex.suffix(i + idx + 1)) by {
                    let j = i + idx;
                    always_unfold(ex, p.and(next).implies(later(p).or(later(q))));
                    assert((p.and(next).implies(later(p).or(later(q)))).satisfied_by(ex.suffix(j)));
                    // p.and(next) satisfied at suffix(j)
                    assert(p.and(next).satisfied_by(ex.suffix(j)));
                    implies_apply(ex.suffix(j), p.and(next), later(p).or(later(q)));
                    assert((later(p).or(later(q))).satisfied_by(ex.suffix(j)));
                    // later(p).or(later(q)) means p at suffix(j+1) or q at suffix(j+1)
                    assert(later(p).satisfied_by(ex.suffix(j)) || later(q).satisfied_by(ex.suffix(j)));
                    if later(p).satisfied_by(ex.suffix(j)) {
                        later_unfold(ex.suffix(j), p);
                        assert(p.satisfied_by(ex.suffix(j).suffix(1)));
                        // ex.suffix(j).suffix(1) == ex.suffix(j+1)
                        assert(ex.suffix(j).suffix(1) == ex.suffix(j + 1));
                        assert(p.satisfied_by(ex.suffix(j + 1)));
                    } else {
                        later_unfold(ex.suffix(j), q);
                        assert(q.satisfied_by(ex.suffix(j).suffix(1)));
                        assert(ex.suffix(j).suffix(1) == ex.suffix(j + 1));
                        assert(q.satisfied_by(ex.suffix(j + 1)));
                    }
                };
                // next holds at all suffixes
                assert forall |idx: nat| next.satisfied_by(#[trigger] ex.suffix(idx)) by {
                    always_unfold(ex, next);
                };
                // Now prove eventually(q) at suffix(i): exists k, q at suffix(i+k)
                // We know not always(p) at suffix(i): exists j, !p at suffix(i+j)
                // Since p at suffix(i) (assumption), j >= 1
                // By induction, p holds at suffix(i) ... suffix(i+j-1), and q must hold at suffix(i+j)
                // Use always_p_or_eventually_q_rec to propagate p forward while !q
                // Prove by contradiction: assume forall k, !q at suffix(i+k)
                if !eventually(q).satisfied_by(ex.suffix(i)) {
                    not_eventually_unfold(ex.suffix(i), q);
                    assert forall |k: nat| !q.satisfied_by(#[trigger] ex.suffix(i + k)) by {
                        // from not_eventually_unfold on ex.suffix(i): forall k, !q at ex.suffix(i).suffix(k) = ex.suffix(i+k)
                        assert(ex.suffix(i).suffix(k) == ex.suffix(i + k));
                    };
                    // Now p holds at all suffixes i+k by induction using always_p_or_eventually_q_rec
                    // We need to show always(p) at suffix(i), contradiction
                    // Use rec lemma: for each k, p at suffix(i+k)
                    // But rec lemma requires p at base ex' = ex.suffix(i)
                    // Let's build the required forall for rec lemma with ex' = ex.suffix(i)
                    // Actually rec lemma takes ex and gives p at ex.suffix(k). We want p at ex.suffix(i+k).
                    // Apply rec lemma to ex.suffix(i):
                    // requires forall idx, p at ex.suffix(i).suffix(idx) && next at ... ==> p at suffix(idx+1) || q at suffix(idx+1)
                    // This holds from our transition fact
                    // requires forall idx, next at ex.suffix(i).suffix(idx) - holds
                    // requires forall idx, !q at ex.suffix(i).suffix(idx) - holds
                    // requires p at ex.suffix(i) - holds
                    // ensures p at ex.suffix(i).suffix(k) = ex.suffix(i+k)
                    // So forall k, p at ex.suffix(i+k), hence always(p) at suffix(i), contradiction
                    assert(p.satisfied_by(ex.suffix(i).suffix(0)));
                    assert forall |k: nat| p.satisfied_by(ex.suffix(i + k)) by {
                        always_p_or_eventually_q_rec(
                            ex.suffix(i), next, p, q, k
                        );
                    };
                    // Now always(p) at suffix(i): forall k, p at suffix(i).suffix(k) = ex.suffix(i+k)
                    assert forall |k: nat| p.satisfied_by(#[trigger] ex.suffix(i).suffix(k)) by {
                        assert(ex.suffix(i).suffix(k) == ex.suffix(i + k));
                    };
                    assert(always(p).satisfied_by(ex.suffix(i)));
                    assert(false);
                }
                assert(eventually(q).satisfied_by(ex.suffix(i)));
            }
            assert(always(p).satisfied_by(ex.suffix(i)) || eventually(q).satisfied_by(ex.suffix(i)));
        }
    };
}

}
