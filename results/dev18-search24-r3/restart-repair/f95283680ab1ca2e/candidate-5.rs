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
    assert forall|i: nat| p.satisfied_by(ex.suffix(i)) ==> (always(p).or(eventually(q))).satisfied_by(ex.suffix(i)) by {
        let j = i;
        assert(p.satisfied_by(ex.suffix(j))) by {
            reveal(always(p).or(eventually(q)));
            reveal(eventually(q));
            reveal(always(p));
        }
        // We will prove that for any i, if p.satisfied_by(ex.suffix(i)), then
        // (always(p) or eventually(q)).satisfied_by(ex.suffix(i))
        // This means we must show either always(p) or eventually(q) holds for suffix(i).

        // Case analysis based on whether q is eventually true or not.
        assert(forall |k| !q.satisfied_by(#[trigger] ex.suffix(k))) || exists |k| q.satisfied_by(ex.suffix(k)) by {
            // Either q is never satisfied or it is satisfied at some point.
            // If it is never satisfied, then we can prove that p must hold forever.
            // If it is satisfied somewhere, then eventually(q) holds.
        };

        if exists |k| q.satisfied_by(ex.suffix(k)) {
            // Then eventually(q) holds.
            reveal(eventually(q));
            assert((always(p).or(eventually(q))).satisfied_by(ex.suffix(j)));
        } else {
            // Assume q is never satisfied.
            // Now, we want to show p holds forever (i.e., always(p)).
            assert forall |k| p.satisfied_by(#[trigger] ex.suffix(k)) by {
                // Induction on k starting from j.
                // Base case k = j: already assumed p.satisfied_by(ex.suffix(j)).
                // Inductive step: assume p.satisfied_by(ex.suffix(k)), show p.satisfied_by(ex.suffix(k+1)).
                if k == j {
                    // Base case is already established.
                } else {
                    // By induction hypothesis and the rule:
                    // p.and(next).implies(later(p).or(later(q)))
                    // Since next is always true, p.satisfied_by(ex.suffix(k)) and next.satisfied_by(ex.suffix(k)) imply
                    // later(p).or(later(q)).satisfied_by(ex.suffix(k))
                    // But since q is never satisfied, later(q) cannot be true, so later(p) must be true.
                    // That means p.satisfied_by(ex.suffix(k+1)).
                    assert(p.satisfied_by(ex.suffix(k + 1))) by {
                        // Use the given implication.
                        let premise = p.and(next).implies(later(p).or(later(q))).satisfied_by(ex);
                        let premise_i = premise.satisfied_by(ex.suffix(k));
                        let p_and_next = p.and(next).satisfied_by(ex.suffix(k));
                        let later_p_or_q = (later(p).or(later(q))).satisfied_by(ex.suffix(k));
                        
                        // Since q is never satisfied, later(q) is false.
                        assert(!later(q).satisfied_by(ex.suffix(k))) by {
                            reveal(later(q));
                            assert forall |l| !q.satisfied_by(#[trigger] ex.suffix(l)) by {
                                // We've assumed that q is never satisfied.
                            };
                        };
                        
                        // So, from later(p).or(later(q)), we get later(p).
                        let later_p = later(p).satisfied_by(ex.suffix(k));
                        // Which means p.satisfied_by(ex.suffix(k+1)).
                        assert(p.satisfied_by(ex.suffix(k + 1))) by {
                            reveal(later(p));
                        };
                    };
                }
            };
            
            // Therefore, always(p) holds.
            reveal(always(p));
            assert((always(p).or(eventually(q))).satisfied_by(ex.suffix(j)));
        }
    };

    // Finally, conclude that the desired property holds for all positions.
    reveal(always(p.implies(always(p).or(eventually(q)))));
    assert(always(p.implies(always(p).or(eventually(q)))).satisfied_by(ex));
}

}
