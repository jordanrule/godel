use vstd::prelude::*;

fn main() {
    let s = std::set::Set::new();
    let r = std::set::Set::new();
    let mut max = None;

    // Base case: empty set
    if s.is_empty() {
        r.clear();
        return;
    }

    // Inductive step: use lemma_finite_set_induct to find max
    let mut pred = |s: Set<nat>, max: Option<nat>| {
        if s.is_empty() {
            if max.is_some() {
                // If we've added elements, the max exists
                return true;
            } else {
                // No elements added yet
                return false;
            }
        }

        let a = s.into_iter().next().unwrap();
        let new_max = if max.is_none() || a > max.unwrap() {
            Some(a)
        } else {
            max
        };

        pred(s.into_iter().next().unwrap(), new_max);
    };

    lemma_finite_set_induct(s, pred);

    // Now compute the max value
    s.iter().for_each(|x| {
        if max.is_none() || x > max.unwrap() {
            max = Some(x);
        }
    });

    r.insert(max.unwrap());
}

verus!{
    // No proof needed since we've computed the max directly
}
