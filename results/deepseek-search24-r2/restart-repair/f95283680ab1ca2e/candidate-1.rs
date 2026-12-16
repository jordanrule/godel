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

    assert forall |i: nat| p.implies(always(p).or(eventually(q))).satisfied_by(#[trigger] ex.suffix(i)) by {
        if p.satisfied_by(ex.suffix(i)) {
            if !always(p).satisfied_by(ex.suffix(i)) {
                // Need to show eventually(q) holds at ex.suffix(i)
                // First, get the step rule at ex.suffix(i)
                always_unfold(ex, p.and(next).implies(later(p).or(later(q))));
                assert((p.and(next).implies(later(p).or(later(q)))).satisfied_by(ex.suffix(i)));
                always_unfold(ex, next);
                assert(next.satisfied_by(ex.suffix(i)));
                assert(p.and(next).satisfied_by(ex.suffix(i)));
                implies_apply(ex.suffix(i), p.and(next), later(p).or(later(q)));
                assert((later(p).or(later(q))).satisfied_by(ex.suffix(i)));
                // Case: later(p) holds at ex.suffix(i)
                if later(p).satisfied_by(ex.suffix(i)) {
                    later_unfold(ex.suffix(i), p);
                    assert(p.satisfied_by(ex.suffix(i).suffix(1)));
                    // Now apply the recursive lemma at ex.suffix(i+1)
                    always_propagate_forwards(ex, p.and(next).implies(later(p).or(later(q))), i + 1);
                    always_propagate_forwards(ex, next, i + 1);
                    always_p_or_eventually_q(ex.suffix(i + 1), next, p, q);
                    always_unfold(ex.suffix(i + 1), p.implies(always(p).or(eventually(q))));
                    assert(p.implies(always(p).or(eventually(q))).satisfied_by(ex.suffix(i + 1).suffix(0)));
                    assert(p.satisfied_by(ex.suffix(i + 1)));
                    implies_apply(ex.suffix(i + 1), p, always(p).or(eventually(q)));
                    assert((always(p).or(eventually(q))).satisfied_by(ex.suffix(i + 1)));
                    if always(p).satisfied_by(ex.suffix(i + 1)) {
                        // Then always(p) at ex.suffix(i) too
                        assert forall |j: nat| p.satisfied_by(#[trigger] ex.suffix(i).suffix(j)) by {
                            assert(ex.suffix(i).suffix(j) == ex.suffix(i + j));
                            assert(ex.suffix(i + 1).suffix(j) == ex.suffix(i + 1 + j));
                            always_unfold(ex.suffix(i + 1), p);
                            assert(p.satisfied_by(ex.suffix(i + 1).suffix(j)));
                            assert(ex.suffix(i + 1).suffix(j) == ex.suffix(i).suffix(j + 1));
                        };
                        assert(always(p).satisfied_by(ex.suffix(i)));
                    } else {
                        // eventually(q) at ex.suffix(i+1) implies at ex.suffix(i)
                        assert(eventually(q).satisfied_by(ex.suffix(i + 1)));
                        let k: nat = choose |k: nat| q.satisfied_by(#[trigger] ex.suffix(i + 1).suffix(k));
                        assert(q.satisfied_by(ex.suffix(i + 1).suffix(k)));
                        assert(ex.suffix(i + 1).suffix(k) == ex.suffix(i).suffix(k + 1));
                        assert(q.satisfied_by(ex.suffix(i).suffix(k + 1)));
                        assert(eventually(q).satisfied_by(ex.suffix(i)));
                    }
                } else {
                    // later(q) holds at ex.suffix(i)
                    later_unfold(ex.suffix(i), q);
                    assert(q.satisfied_by(ex.suffix(i).suffix(1)));
                    assert(ex.suffix(i).suffix(1) == ex.suffix(i + 1));
                    assert(q.satisfied_by(ex.suffix(i + 1)));
                    assert(eventually(q).satisfied_by(ex.suffix(i)));
                }
            }
        }
    };

}

}
