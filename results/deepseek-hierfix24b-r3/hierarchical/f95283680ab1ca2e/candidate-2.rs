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


proof fn godel_subgoal_0<T>(ex: Execution<T>, a: nat, b: nat)
    ensures
        ex.suffix(a).suffix(b) == ex.suffix(a + b),
{
    assert forall |i: nat|
        #[trigger] ((ex.suffix(a).suffix(b)).nat_to_state)(i)
            == (ex.suffix(a + b).nat_to_state)(i)
    by {
        assert(((ex.suffix(a).suffix(b)).nat_to_state)(i)
            == (ex.nat_to_state)(i + b + a));
        assert((ex.suffix(a + b).nat_to_state)(i)
            == (ex.nat_to_state)(i + (a + b)));
        assert(i + b + a == i + (a + b));
    };
    execution_equality(ex.suffix(a).suffix(b), ex.suffix(a + b));
}

proof fn godel_subgoal_1<T>(ex: Execution<T>, next: TempPred<T>, p: TempPred<T>, q: TempPred<T>, start: nat)
    requires
        always(p.and(next).implies(later(p).or(later(q)))).satisfied_by(ex),
        always(next).satisfied_by(ex),
    ensures
        p.satisfied_by(ex.suffix(start)) ==> (always(p).satisfied_by(ex.suffix(start)) || eventually(q).satisfied_by(ex.suffix(start))),
{
    if p.satisfied_by(ex.suffix(start)) {
        if eventually(q).satisfied_by(ex.suffix(start)) {
            assert(always(p).satisfied_by(ex.suffix(start)) || eventually(q).satisfied_by(ex.suffix(start)));
        } else {
            // Show always(p) holds at ex.suffix(start).
            let ex_start = ex.suffix(start);
            // Unfold the always premises at ex_start.
            always_unfold(ex_start, p.and(next).implies(later(p).or(later(q))));
            always_unfold(ex_start, next);
            // From not eventually(q) at ex_start, get forall i !q at ex_start.suffix(i).
            not_eventually_unfold(ex_start, q);
            assert forall |i: nat| !q.satisfied_by(#[trigger] ex_start.suffix(i)) by {
                assert(!q.satisfied_by(ex_start.suffix(i)));
            };
            // Instantiate the recursive lemma for each future index i.
            assert forall |i: nat| p.satisfied_by(#[trigger] ex_start.suffix(i)) by {
                // Build the premises of always_p_or_eventually_q_rec on ex_start with index i.
                assert forall |idx: nat|
                    p.satisfied_by(ex_start.suffix(idx)) && next.satisfied_by(ex_start.suffix(idx))
                    ==> p.satisfied_by(ex_start.suffix(idx + 1)) || q.satisfied_by(ex_start.suffix(idx + 1))
                by {
                    // Unfold the always implication at ex_start.suffix(idx).
                    let ex_idx = ex_start.suffix(idx);
                    always_unfold(ex_start, p.and(next).implies(later(p).or(later(q))));
                    assert((p.and(next).implies(later(p).or(later(q)))).satisfied_by(ex_idx));
                    // The implication holds at ex_idx.
                    assert((p.and(next)).satisfied_by(ex_idx) ==> (later(p).or(later(q))).satisfied_by(ex_idx));
                    if p.satisfied_by(ex_idx) && next.satisfied_by(ex_idx) {
                        assert((p.and(next)).satisfied_by(ex_idx));
                        assert((later(p).or(later(q))).satisfied_by(ex_idx));
                        if later(p).satisfied_by(ex_idx) {
                            later_unfold(ex_idx, p);
                            assert(p.satisfied_by(ex_idx.suffix(1)));
                            // ex_idx.suffix(1) == ex_start.suffix(idx + 1)
                            assert(ex_idx.suffix(1) == ex_start.suffix(idx + 1)) by {
                                assert forall |j: nat|
                                    #[trigger] ((ex_idx.suffix(1)).nat_to_state)(j)
                                    == (ex_start.suffix(idx + 1).nat_to_state)(j)
                                by {
                                    assert(((ex_idx.suffix(1)).nat_to_state)(j)
                                        == (ex_idx.nat_to_state)(j + 1));
                                    assert((ex_idx.nat_to_state)(j + 1)
                                        == (ex_start.nat_to_state)((j + 1) + idx));
                                    assert((ex_start.suffix(idx + 1).nat_to_state)(j)
                                        == (ex_start.nat_to_state)(j + (idx + 1)));
                                    assert((j + 1) + idx == j + (idx + 1));
                                };
                                execution_equality(ex_idx.suffix(1), ex_start.suffix(idx + 1));
                            };
                            assert(p.satisfied_by(ex_start.suffix(idx + 1)));
                        } else {
                            later_unfold(ex_idx, q);
                            assert(q.satisfied_by(ex_idx.suffix(1)));
                            assert(ex_idx.suffix(1) == ex_start.suffix(idx + 1)) by {
                                assert forall |j: nat|
                                    #[trigger] ((ex_idx.suffix(1)).nat_to_state)(j)
                                    == (ex_start.suffix(idx + 1).nat_to_state)(j)
                                by {
                                    assert(((ex_idx.suffix(1)).nat_to_state)(j)
                                        == (ex_idx.nat_to_state)(j + 1));
                                    assert((ex_idx.nat_to_state)(j + 1)
                                        == (ex_start.nat_to_state)((j + 1) + idx));
                                    assert((ex_start.suffix(idx + 1).nat_to_state)(j)
                                        == (ex_start.nat_to_state)(j + (idx + 1)));
                                    assert((j + 1) + idx == j + (idx + 1));
                                };
                                execution_equality(ex_idx.suffix(1), ex_start.suffix(idx + 1));
                            };
                            assert(q.satisfied_by(ex_start.suffix(idx + 1)));
                        }
                    }
                };
                // next holds at every index of ex_start.
                assert forall |idx: nat| next.satisfied_by(#[trigger] ex_start.suffix(idx)) by {
                    assert(next.satisfied_by(ex_start.suffix(idx)));
                };
                // q is false at every index of ex_start.
                assert forall |idx: nat| !q.satisfied_by(#[trigger] ex_start.suffix(idx)) by {
                    assert(!q.satisfied_by(ex_start.suffix(idx)));
                };
                // p holds at ex_start (index 0).
                assert(p.satisfied_by(ex_start));
                // Apply the recursive lemma.
                always_p_or_eventually_q_rec(
                    ex_start,
                    next,
                    p,
                    q,
                    i,
                );
                assert(p.satisfied_by(ex_start.suffix(i)));
            };
            // Conclude always(p) at ex_start.
            assert(always(p).satisfied_by(ex_start));
            assert(always(p).satisfied_by(ex.suffix(start)) || eventually(q).satisfied_by(ex.suffix(start)));
        }
    }
}

proof fn always_p_or_eventually_q<T>(ex: Execution<T>, next: TempPred<T>, p: TempPred<T>, q: TempPred<T>)
    requires
        always(p.and(next).implies(later(p).or(later(q)))).satisfied_by(ex),
        always(next).satisfied_by(ex),
    ensures always(p.implies(always(p).or(eventually(q)))).satisfied_by(ex),
{
}

}
