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


proof fn suffix_comm<T>(ex: Execution<T>, i: nat, j: nat)
    ensures ex.suffix(i).suffix(j) == ex.suffix(i + j),
{
    assert forall|k: nat| #[trigger] (ex.suffix(i).suffix(j).nat_to_state)(k)
        == (ex.suffix(i + j).nat_to_state)(k) by {
        assert((ex.suffix(i).suffix(j).nat_to_state)(k) == (ex.nat_to_state)(k + j + i));
        assert((ex.suffix(i + j).nat_to_state)(k) == (ex.nat_to_state)(k + i + j));
    }
    execution_equality(ex.suffix(i).suffix(j), ex.suffix(i + j));
}

proof fn p_holds_all_suffixes<T>(ex: Execution<T>, next: TempPred<T>, p: TempPred<T>, q: TempPred<T>, i: nat, j: nat)
    requires
        always(p.and(next).implies(later(p).or(later(q)))).satisfied_by(ex),
        always(next).satisfied_by(ex),
        p.satisfied_by(ex.suffix(i)),
        forall|k: nat| !q.satisfied_by(#[trigger] ex.suffix(i + k)),
    ensures
        p.satisfied_by(ex.suffix(i + j)),
    decreases j,
{
    if j == 0 {
        assert(i + 0 == i);
    } else {
        let j1: nat = (j - 1) as nat;
        let i1: nat = i + j1;
        p_holds_all_suffixes(ex, next, p, q, i, j1);
        assert(i1 + 1 == i + j);
        // next holds at suffix(i1)
        always_unfold(ex, next);
        assert(next.satisfied_by(#[trigger] ex.suffix(i1)));
        // step implication holds at suffix(i1)
        always_propagate_forwards(ex, p.and(next).implies(later(p).or(later(q))), i1);
        always_unfold(ex.suffix(i1), p.and(next).implies(later(p).or(later(q))));
        assert((p.and(next).implies(later(p).or(later(q)))).satisfied_by(#[trigger] ex.suffix(i1).suffix(0)));
        suffix_comm(ex, i1, 0);
        assert(ex.suffix(i1).suffix(0) == ex.suffix(i1));
        assert((p.and(next)).satisfied_by(ex.suffix(i1)));
        implies_apply(ex.suffix(i1), p.and(next), later(p).or(later(q)));
        // p at suffix(i1).suffix(1) || q at suffix(i1).suffix(1)
        suffix_comm(ex, i1, 1);
        assert(ex.suffix(i1).suffix(1) == ex.suffix(i1 + 1));
        assert(!q.satisfied_by(ex.suffix(i + j)));
        assert(p.satisfied_by(ex.suffix(i + j)));
    }
}

proof fn p_always_or_eventually_q_at<T>(ex: Execution<T>, next: TempPred<T>, p: TempPred<T>, q: TempPred<T>, i: nat)
    requires
        always(p.and(next).implies(later(p).or(later(q)))).satisfied_by(ex),
        always(next).satisfied_by(ex),
        p.satisfied_by(ex.suffix(i)),
    ensures
        always(p).satisfied_by(ex.suffix(i)) || eventually(q).satisfied_by(ex.suffix(i)),
    decreases i,
{
    if eventually(q).satisfied_by(ex.suffix(i)) {
        // right disjunct holds
    } else {
        not_eventually_unfold(ex.suffix(i), q);
        assert forall|k: nat| !q.satisfied_by(#[trigger] ex.suffix(i + k)) by {
            suffix_comm(ex, i, k);
            assert(!q.satisfied_by(ex.suffix(i).suffix(k)));
        }
        assert forall|j: nat| p.satisfied_by(#[trigger] ex.suffix(i).suffix(j)) by {
            suffix_comm(ex, i, j);
            p_holds_all_suffixes(ex, next, p, q, i, j);
        }
        assert(always(p).satisfied_by(ex.suffix(i)));
    }
}

proof fn always_p_or_eventually_q<T>(ex: Execution<T>, next: TempPred<T>, p: TempPred<T>, q: TempPred<T>)
    requires
        always(p.and(next).implies(later(p).or(later(q)))).satisfied_by(ex),
        always(next).satisfied_by(ex),
    ensures always(p.implies(always(p).or(eventually(q)))).satisfied_by(ex),
{
    assert forall|i: nat| p.satisfied_by(#[trigger] ex.suffix(i))
        implies (always(p).or(eventually(q))).satisfied_by(ex.suffix(i)) by {
        p_always_or_eventually_q_at(ex, next, p, q, i);
    }
    assert forall|j: nat| (p.implies(always(p).or(eventually(q)))).satisfied_by(#[trigger] ex.suffix(j)) by {
        if p.satisfied_by(ex.suffix(j)) {
            p_always_or_eventually_q_at(ex, next, p, q, j);
        }
    }
    assert(always(p.implies(always(p).or(eventually(q)))).satisfied_by(ex));
}

}
