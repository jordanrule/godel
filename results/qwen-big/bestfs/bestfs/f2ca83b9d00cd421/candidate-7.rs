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
    assert(LogContainsEntriesUpToHere(log, logIndexUpper));
    assert(LogContainsEntriesUpToHere(new_log, logIndexUpper + 1)) by {
        assert forall|i| 0 <= i < logIndexUpper + 1 implies new_log.contains_key(i) by {
            if i < logIndexUpper {
                assert(new_log.contains_key(i)) by {
                    assert(new_log === log.insert(logIndexUpper, log_entry));
                    assert(log.contains_key(i));
                }
            } else {
                assert(!new_log.contains_key(i));
            }
        }
    }

    // Manually unfold the definition of LogRangeMatchesQueue
    assert(forall|i: nat| 0 <= i < logIndexUpper + 1 ==> new_log.contains_key(i));
    
    if logIndexLower == logIndexUpper + 1 {
        assert(queueIndex == queue.len());
    } else {
        assert(new_log.contains_key(logIndexLower));
        assert(logEntry.node_id == node_id);
        assert(queueIndex < queue.len());
        assert(updates.contains_key(queue.index(queueIndex as int)));
        assert(updates.index(queue.index(queueIndex as int)) is Placed);
        assert(updates.index(queue.index(queueIndex as int)).arrow_Placed_idx() == logIndexLower);
        
        // Check the recursive case
        assert(LogRangeMatchesQueue(
            queue,
            log,
            queueIndex + 1,
            logIndexLower + 1,
            logIndexUpper,
            node_id,
            updates,
        ));
        
        // Now we need to show that this is equivalent to the new case
        assert(new_updates.contains_key(new_rid));
        assert(new_updates.index(new_rid) === UpdateState::Placed {
            op: log_entry.op,
            idx: logIndexUpper,
        });
        
        // The recursive call should work with the updated map
        let new_queue = queue.push(new_rid);
        let new_queue_index = queueIndex;
        let new_log_index_lower = logIndexLower;
        let new_log_index_upper = logIndexUpper + 1;
        let new_updates_for_recursion = new_updates;
        
        // Since we're inserting at the end, the recursive call will be on an empty range
        // This means we just need to check the base case where logIndexLower == logIndexUpper + 1
        // which is handled above
    }
}
}
