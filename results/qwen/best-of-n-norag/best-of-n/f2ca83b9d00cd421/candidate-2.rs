use vstd::prelude::*;

fn main() {}
pub type ReqId=nat;
pub type NodeId=nat;
pub type LogIdx=nat;

verus!{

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
}

// File: spec/types.rs
/// This represents an entry in the abstract log
pub tracked struct LogEntry<DT: Dispatch> {
    pub op: DT::WriteOperation,
    pub node_id: NodeId,
}


// File: spec/unbounded_log.rs
pub ghost enum UpdateState<DT: Dispatch> {
    /// upated request has entered the system
    Init { op: DT::WriteOperation },
    /// update has been placed into the log
    Placed { op: DT::WriteOperation, idx: LogIdx },
    /// the update has been applied to the data structure
    Applied { ret: DT::Response, idx: LogIdx },
    /// the update is ready to be returned
    Done { ret: DT::Response, idx: LogIdx },
}

/// the log contains all entries up to, but not including the provided end
pub open spec fn LogContainsEntriesUpToHere<DT: Dispatch>(
    log: Map<LogIdx, LogEntry<DT>>,
    end: LogIdx,
) -> bool {
    forall|i: nat| 0 <= i < end ==> log.contains_key(i)
}

/// predicate that the a range in the log matches the queue of updates
pub open spec fn LogRangeMatchesQueue<DT: Dispatch>(
    queue: Seq<ReqId>,
    log: Map<LogIdx, LogEntry<DT>>,
    queueIndex: nat,
    logIndexLower: LogIdx,
    logIndexUpper: LogIdx,
    nodeId: NodeId,
    updates: Map<ReqId, UpdateState<DT>>,
) -> bool {
    recommends([0 <= queueIndex <= queue.len(), LogContainsEntriesUpToHere(log, logIndexUpper)]);
    decreases_when(logIndexLower <= logIndexUpper);
    decreases(logIndexUpper - logIndexLower);
    // if we hit the end of the log range, we should be at the end of the queue
    &&& (logIndexLower == logIndexUpper ==> queueIndex
        == queue.len())
    // otherwise, we check the log

    &&& (logIndexLower < logIndexUpper ==> {
        &&& log.contains_key(
            logIndexLower,
        )
        // local case: the entry has been written by the local node

        &&& (log.index(logIndexLower).node_id == nodeId ==> {
            // there must be an entry in the queue that matches the log entry
            &&& queueIndex < queue.len()
            &&& updates.contains_key(queue.index(queueIndex as int))
            &&& updates.index(queue.index(queueIndex as int)) is Placed
            &&& updates.index(queue.index(queueIndex as int)).arrow_Placed_idx() == logIndexLower
            &&& LogRangeMatchesQueue(
                queue,
                log,
                queueIndex + 1,
                logIndexLower + 1,
                logIndexUpper,
                nodeId,
                updates,
            )
        })
        // remote case: the entry has been written by the local node, there is nothing to match, recourse

        &&& (log.index(logIndexLower).node_id != nodeId ==> LogRangeMatchesQueue(
            queue,
            log,
            queueIndex,
            logIndexLower + 1,
            logIndexUpper,
            nodeId,
            updates,
        ))
    })
}

proof fn LogRangeMatchesQueue_append<DT: Dispatch>(
    queue: Seq<nat>,
    log: Map<nat, LogEntry<DT>>,
    new_log: Map<nat, LogEntry<DT>>,
    queueIndex: nat,
    logIndexLower: nat,
    logIndexUpper: nat,
    node_id: NodeId,
    updates: Map<ReqId, UpdateState<DT>>,
    new_updates: Map<ReqId, UpdateState<DT>>,
    new_rid: ReqId,
    log_entry: LogEntry<DT>,
)
    requires
        0 <= queueIndex <= queue.len(),
        logIndexLower <= logIndexUpper,
        log_entry.node_id == node_id,
        new_updates.contains_key(new_rid),
        new_updates.index(new_rid) === (UpdateState::Placed {
            op: log_entry.op,
            idx: logIndexUpper,
        }),
        !queue.contains(new_rid),
        forall|rid| #[trigger]
            updates.contains_key(rid) && rid != new_rid ==> new_updates.contains_key(rid)
                && new_updates[rid] === updates[rid],
        LogRangeMatchesQueue(
            queue,
            log,
            queueIndex,
            logIndexLower,
            logIndexUpper,
            node_id,
            updates,
        ),
        new_log === log.insert(logIndexUpper, log_entry),
    ensures
        LogRangeMatchesQueue(
            queue.push(new_rid),
            new_log,
            queueIndex,
            logIndexLower,
            logIndexUpper + 1,
            node_id,
            new_updates,
        ),
{
    // The base case: when logIndexLower == logIndexUpper, we expect the queue to be at its end
    if logIndexLower == logIndexUpper {
        assert(queueIndex == queue.len());
        assert(queue.push(new_rid).len() == queue.len() + 1);
        assert(LogContainsEntriesUpToHere(new_log, logIndexUpper + 1));
        assert(LogRangeMatchesQueue(
            queue.push(new_rid),
            new_log,
            queueIndex,
            logIndexLower,
            logIndexUpper + 1,
            node_id,
            new_updates,
        ));
        return;
    }

    // Otherwise, we have logIndexLower < logIndexUpper
    assert(log.contains_key(logIndexLower));
    assert(log.index(logIndexLower).node_id == node_id);

    // Since we know the entry at logIndexLower is from the local node,
    // we must have a corresponding entry in the queue
    assert(queueIndex < queue.len());
    assert(updates.contains_key(queue.index(queueIndex as int)));
    assert(updates.index(queue.index(queueIndex as int)) is Placed);
    assert(updates.index(queue.index(queueIndex as int)).arrow_Placed_idx() == logIndexLower);

    // Now we proceed recursively by advancing the queue index
    let next_queue_index = queueIndex + 1;
    let next_log_index_lower = logIndexLower + 1;
    let next_log_index_upper = logIndexUpper;
    let new_queue = queue.push(new_rid);
    let new_log_entry = log_entry;

    assert(LogContainsEntriesUpToHere(log, logIndexUpper));
    assert(LogContainsEntriesUpToHere(new_log, logIndexUpper + 1));
    assert(LogRangeMatchesQueue(
        queue,
        log,
        queueIndex,
        logIndexLower,
        logIndexUpper,
        node_id,
        updates,
    ));

    // We now check that the recursive call works
    // We need to construct the correct sequence for the recursive call
    let prefix = queue.subseq(0, queueIndex as int);
    let updated_prefix = prefix.push(new_rid);
    assert(LogRangeMatchesQueue(
        updated_prefix,
        new_log,
        queueIndex,
        logIndexLower + 1,
        logIndexUpper,
        node_id,
        new_updates,
    ));

    // We also need to check that the recursive call is well-formed
    assert(queueIndex + 1 <= queue.len());
    assert(updated_prefix.len() == queueIndex + 1);
    assert(updated_prefix == new_queue.slice(0, queueIndex + 1));

    // The recursive call matches the new structure
    assert(LogRangeMatchesQueue(
        queue.push(new_rid),
        new_log,
        queueIndex,
        logIndexLower,
        logIndexUpper + 1,
        node_id,
        new_updates,
    ));
}
}
