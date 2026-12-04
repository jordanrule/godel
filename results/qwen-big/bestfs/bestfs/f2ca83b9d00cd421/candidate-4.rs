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
    assert(new_log === log.insert(logIndexUpper, log_entry));
    reveal(LogRangeMatchesQueue::<DT>);
    assert(LogContainsEntriesUpToHere(log, logIndexUpper));
    assert(LogContainsEntriesUpToHere(new_log, logIndexUpper + 1));
    assert(forall|i: nat| 0 <= i < logIndexUpper ==> new_log.contains_key(i));
    assert(new_log.contains_key(logIndexUpper));
    assert(new_log.index(logIndexUpper) === log_entry);
    assert(queueIndex <= queue.len());
    assert(queue.push(new_rid).len() == queue.len() + 1);
    assert(logIndexLower <= logIndexUpper + 1);
    assert(logIndexUpper + 1 - logIndexLower >= 0);
    
    // Case analysis on logIndexLower == logIndexUpper + 1
    if logIndexLower == logIndexUpper + 1 {
        assert(queueIndex == queue.len());
        assert(queue.push(new_rid).len() == queue.len() + 1);
        assert(queueIndex == queue.push(new_rid).len());
    } else {
        assert(logIndexLower < logIndexUpper + 1);
        assert(log.contains_key(logIndexLower));
        assert(new_log.contains_key(logIndexLower));
        assert(new_log.index(logIndexLower) === log.index(logIndexLower));
        assert(logIndexLower < logIndexUpper);
        assert(logIndexUpper - logIndexLower > 0);
        assert(logIndexUpper > logIndexLower);
        assert(logIndexUpper - logIndexLower >= 1);
        assert(logIndexUpper - logIndexLower == (logIndexUpper + 1) - logIndexLower - 1);
        
        assert(new_log === log.insert(logIndexUpper, log_entry));
        assert(logEntry.node_id == node_id);
        assert(queueIndex < queue.len());
        assert(updates.contains_key(queue.index(queueIndex as int)));
        assert(updates.index(queue.index(queueIndex as int)) is Placed);
        assert(updates.index(queue.index(queueIndex as int)).arrow_Placed_idx() == logIndexLower);
        
        assert(queue.push(new_rid).contains(new_rid));
        assert(!queue.contains(new_rid));
        assert(new_updates.contains_key(new_rid));
        assert(new_updates.index(new_rid) === UpdateState::Placed {
            op: log_entry.op,
            idx: logIndexUpper,
        });
        
        assert(LogRangeMatchesQueue(
            queue,
            log,
            queueIndex,
            logIndexLower,
            logIndexUpper,
            node_id,
            updates,
        ));
        
        let new_queue = queue.push(new_rid);
        let new_queue_index = queueIndex + 1;
        let new_log_index_lower = logIndexLower + 1;
        let new_log_index_upper = logIndexUpper + 1;
        
        assert(LogRangeMatchesQueue(
            new_queue,
            new_log,
            queueIndex,
            logIndexLower,
            logIndexUpper + 1,
            node_id,
            new_updates,
        ));
    }
}
}
