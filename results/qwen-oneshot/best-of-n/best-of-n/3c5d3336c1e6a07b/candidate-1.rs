use vstd::prelude::*;

fn main() {}
pub type ReqId=nat;
pub type NodeId=nat;
pub type LogIdx=nat;

verus!{

// File: lib.rs
pub trait Dispatch: Sized {
    /// Type of a read-only operation. Operations of this type do not mutate the data structure.
    type ReadOperation: Sized;

    /// Type of a write operation. Operations of this type may mutate the data structure.
    /// Write operations are sent between replicas.
    type WriteOperation: Sized + Send;

    /// Type of the response of either a read or write operation.
    type Response: Sized;

    /// Type of the view of the data structure for specs and proofs.
    type View;

    spec fn init_spec() -> Self::View;

    spec fn dispatch_mut_spec(ds: Self::View, op: Self::WriteOperation) -> (
        Self::View,
        Self::Response,
    );


}
// File: spec/types.rs
/// This represents an entry in the abstract log
pub tracked struct LogEntry<DT: Dispatch> {
    pub op: DT::WriteOperation,
    pub node_id: NodeId,
}


// File: spec/unbounded_log.rs
/// constructs the state of the data structure at a specific version given the log
///
/// This function recursively applies the update operations to the initial state of the
/// data structure and returns the state of the data structure at the given version.
pub open spec fn compute_nrstate_at_version<DT: Dispatch>(
    log: Map<LogIdx, LogEntry<DT>>,
    version: LogIdx,
) -> DT::View
    recommends
        forall|i| 0 <= i < version ==> log.contains_key(i),
    decreases version,
{
    if version == 0 {
        DT::init_spec()
    } else {
        let ver = (version - 1) as nat;
        DT::dispatch_mut_spec(compute_nrstate_at_version(log, ver), log[ver].op).0
    }
}

pub proof fn compute_nrstate_at_version_preserves<DT: Dispatch>(
    a: Map<LogIdx, LogEntry<DT>>,
    b: Map<LogIdx, LogEntry<DT>>,
    version: LogIdx,
)
    requires
        forall|i| 0 <= i < version ==> a.contains_key(i),
        forall|i| 0 <= i < version ==> a[i] == b[i],
    ensures
        compute_nrstate_at_version(a, version) == compute_nrstate_at_version(b, version),
{
    if version == 0 {
        // Base case: both maps are empty up to version 0, so their computed states are equal to init_spec()
        assert(compute_nrstate_at_version(a, version) == DT::init_spec());
        assert(compute_nrstate_at_version(b, version) == DT::init_spec());
        assert(compute_nrstate_at_version(a, version) == compute_nrstate_at_version(b, version));
    } else {
        // Inductive step: version > 0
        // Since a[i] == b[i] for all i < version, and both maps contain keys 0..version-1,
        // we can recursively apply the lemma to version - 1
        let prev_version = (version - 1) as nat;
        assert(a.contains_key(prev_version));
        assert(b.contains_key(prev_version));
        assert(a[prev_version] == b[prev_version]);
        compute_nrstate_at_version_preserves(a, b, prev_version);
        let state_a = compute_nrstate_at_version(a, prev_version);
        let state_b = compute_nrstate_at_version(b, prev_version);
        let op_a = a[prev_version].op;
        let op_b = b[prev_version].op;
        assert(state_a == state_b);
        assert(DT::dispatch_mut_spec(state_a, op_a).0 == DT::dispatch_mut_spec(state_b, op_b).0);
        assert(compute_nrstate_at_version(a, version) == compute_nrstate_at_version(b, version));
    }
}
}
