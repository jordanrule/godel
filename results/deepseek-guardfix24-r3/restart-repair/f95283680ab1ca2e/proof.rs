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


proof fn suffix_compose<T>(ex: Execution<T>, i: nat, j: nat)
    ensures
        ex.suffix(i).suffix(j) == ex.suffix(i + j),
{
    assert forall |k: nat| #[trigger] ((ex.suffix(i).suffix(j)).nat_to_state)(k)
        == ((ex.suffix(i + j)).nat_to_state)(k) by {
        assert(((ex.suffix(i).suffix(j)).nat_to_state)(k) == (ex.nat_to_state)(k + j + i));
        assert(((ex.suffix(i + j)).nat_to_state)(k) == (ex.nat_to_state)(k + (i + j)));
    }
    execution_equality(ex.suffix(i).suffix(j), ex.suffix(i + j));
}

proof fn always_p_or_eventually_q<T>(ex: Execution<T>, next: TempPred<T>, p: TempPred<T>, q: TempPred<T>)
    requires
        always(p.and(next).implies(later(p).or(later(q)))).satisfied_by(ex),
        always(next).satisfied_by(ex),
    ensures always(p.implies(always(p).or(eventually(q)))).satisfied_by(ex),
{
    // Unfold the outer always: for all i, (p implies (always(p) or eventually(q))) holds at suffix(i).
    assert forall |i: nat| p.implies(always(p).or(eventually(q))).satisfied_by(#[trigger] ex.suffix(i)) by {
        // Unfold p.implies: p.satisfied_by(ex.suffix(i)) ==> (always(p).or(eventually(q))).satisfied_by(ex.suffix(i)).
        assert(p.implies(always(p).or(eventually(q))).satisfied_by(ex.suffix(i)) <==>
            (p.satisfied_by(ex.suffix(i)) ==> (always(p).or(eventually(q))).satisfied_by(ex.suffix(i))));
        if p.satisfied_by(ex.suffix(i)) {
            // Need to show always(p).or(eventually(q)) holds at suffix(i).
            // Case split: if always(p) holds at suffix(i), done. Otherwise, show eventually(q) holds.
            if always(p).satisfied_by(ex.suffix(i)) {
                assert((always(p).or(eventually(q))).satisfied_by(ex.suffix(i)));
            } else {
                // Show eventually(q) holds at suffix(i): exists j, q.satisfied_by(ex.suffix(i+j)).
                // Suppose not eventually(q) at suffix(i). Then for all j, !q at suffix(i+j).
                // By always_p_or_eventually_q_rec with ex' = ex.suffix(i), we get p at every suffix(i+k),
                // hence always(p) at suffix(i), contradiction.
                if !eventually(q).satisfied_by(ex.suffix(i)) {
                    // not(eventually(q)) holds at suffix(i)
                    assert(not(eventually(q)).satisfied_by(ex.suffix(i)));
                    not_eventually_unfold(ex.suffix(i), q);
                    assert forall |j: nat| !q.satisfied_by(#[trigger] ex.suffix(i).suffix(j)) by {
                        suffix_compose(ex, i, j);
                        assert(ex.suffix(i).suffix(j) == ex.suffix(i + j));
                    }
                    // Now set up the premises for always_p_or_eventually_q_rec on ex' = ex.suffix(i).
                    let exi = ex.suffix(i);
                    // Premise 1: forall idx, p at idx && next at idx ==> p at idx+1 || q at idx+1.
                    // From the always(p.and(next).implies(later(p).or(later(q)))) at ex, instantiate at i+idx.
                    always_unfold(ex, p.and(next).implies(later(p).or(later(q))));
                    assert forall |idx: nat| p.satisfied_by(exi.suffix(idx)) && next.satisfied_by(exi.suffix(idx))
                        implies p.satisfied_by(exi.suffix(idx + 1)) || q.satisfied_by(exi.suffix(idx + 1)) by {
                        suffix_compose(ex, i, idx);
                        suffix_compose(ex, i, idx + 1);
                        assert(exi.suffix(idx) == ex.suffix(i + idx));
                        assert(exi.suffix(idx + 1) == ex.suffix(i + idx + 1));
                        // Instantiate the always at i+idx.
                        assert((p.and(next).implies(later(p).or(later(q)))).satisfied_by(ex.suffix(i + idx)));
                        // Unfold implies.
                        assert(p.and(next).satisfied_by(ex.suffix(i + idx)) ==>
                            (later(p).or(later(q))).satisfied_by(ex.suffix(i + idx)));
                        if p.satisfied_by(exi.suffix(idx)) && next.satisfied_by(exi.suffix(idx)) {
                            assert(p.and(next).satisfied_by(ex.suffix(i + idx)));
                            assert((later(p).or(later(q))).satisfied_by(ex.suffix(i + idx)));
                            if later(p).satisfied_by(ex.suffix(i + idx)) {
                                later_unfold(ex.suffix(i + idx), p);
                                assert(p.satisfied_by(ex.suffix(i + idx).suffix(1)));
                                suffix_compose(ex, i + idx, 1);
                                assert(ex.suffix(i + idx).suffix(1) == ex.suffix(i + idx + 1));
                                assert(p.satisfied_by(exi.suffix(idx + 1)));
                            } else {
                                assert(later(q).satisfied_by(ex.suffix(i + idx)));
                                later_unfold(ex.suffix(i + idx), q);
                                assert(q.satisfied_by(ex.suffix(i + idx).suffix(1)));
                                suffix_compose(ex, i + idx, 1);
                                assert(ex.suffix(i + idx).suffix(1) == ex.suffix(i + idx + 1));
                                assert(q.satisfied_by(exi.suffix(idx + 1)));
                            }
                        }
                    }
                    // Premise 2: forall idx, next at exi.suffix(idx).
                    always_unfold(ex, next);
                    assert forall |idx: nat| next.satisfied_by(#[trigger] exi.suffix(idx)) by {
                        suffix_compose(ex, i, idx);
                        assert(exi.suffix(idx) == ex.suffix(i + idx));
                        assert(next.satisfied_by(ex.suffix(i + idx)));
                    }
                    // Premise 3: forall idx, !q at exi.suffix(idx).
                    assert forall |idx: nat| !q.satisfied_by(#[trigger] exi.suffix(idx)) by {
                        assert(!q.satisfied_by(exi.suffix(idx)));
                    }
                    // Premise 4: p at exi (suffix(0)).
                    suffix_compose(ex, i, 0);
                    assert(exi.suffix(0) == ex.suffix(i));
                    assert(p.satisfied_by(exi));
                    // Now apply rec lemma for all k to show p at every suffix of exi.
                    assert forall |k: nat| p.satisfied_by(#[trigger] exi.suffix(k)) by {
                        always_p_or_eventually_q_rec(exi, next, p, q, k);
                    }
                    // Hence always(p) at exi = ex.suffix(i), contradiction.
                    assert(always(p).satisfied_by(exi));
                    assert(false);
                }
                assert(eventually(q).satisfied_by(ex.suffix(i)));
                assert((always(p).or(eventually(q))).satisfied_by(ex.suffix(i)));
            }
        }
    }
    // Conclude the outer always.
    assert(always(p.implies(always(p).or(eventually(q)))).satisfied_by(ex));
}

}
