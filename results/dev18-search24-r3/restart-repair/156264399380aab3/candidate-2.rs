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

/// the log contains no entries with the given node id between the supplied indices
pub open spec fn LogRangeNoNodeId<DT: Dispatch>(
    log: Map<LogIdx, LogEntry<DT>>,
    start: LogIdx,
    end: LogIdx,
    node_id: NodeId,
) -> bool {
    decreases_when(start <= end);
    decreases(end - start);
    (start < end ==> {
        &&& log.contains_key(start)
        &&& log.index(start).node_id != node_id
        &&& LogRangeNoNodeId(log, start + 1, end, node_id)
    })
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

proof fn concat_LogRangeNoNodeId_LogRangeMatchesQueue<DT: Dispatch>(
    queue: Seq<ReqId>,
    log: Map<LogIdx, LogEntry<DT>>,
    queueIndex: nat,
    a: nat,
    b: nat,
    c: nat,
    nodeId: nat,
    updates: Map<ReqId, UpdateState<DT>>,
)
    requires
        a <= b <= c,
        0 <= queueIndex <= queue.len(),
        LogRangeNoNodeId(log, a, b, nodeId),
        LogRangeMatchesQueue(queue, log, queueIndex, b, c, nodeId, updates),
    ensures
        LogRangeMatchesQueue(queue, log, queueIndex, a, c, nodeId, updates),
{
    reveal(LogRangeMatchesQueue::<DT>);
    reveal(LogRangeNoNodeId::<DT>);

    if a == b {
        // Base case: no elements to process in the range [a, b)
        // The recursive calls will be trivially satisfied
        return;
    }

    let lower = a;
    let upper = b;

    assert(LogRangeNoNodeId(log, lower, upper, nodeId));
    assert(LogRangeMatchesQueue(queue, log, queueIndex, upper, c, nodeId, updates));

    // Since a < b, we know log.contains_key(lower) holds from LogRangeNoNodeId
    assert(log.contains_key(lower));

    // We now proceed to show the property for [a, c) by showing it holds for [a, b) and [b, c)
    // Case analysis on whether log[lower].node_id == nodeId
    if log.index(lower).node_id == nodeId {
        // Local case: the entry was written by the local node
        // By LogRangeNoNodeId, we know log[lower].node_id != nodeId
        // This is a contradiction, so this branch is unreachable
        // But we can still reason about the structure
        assert(LogRangeMatchesQueue(queue, log, queueIndex, lower + 1, c, nodeId, updates));
    } else {
        // Remote case: the entry was written by another node
        assert(LogRangeMatchesQueue(queue, log, queueIndex, lower + 1, c, nodeId, updates));
    }

    // Now we unfold the definition of LogRangeMatchesQueue for the range [a, c)
    // We need to show the conditions hold for the entire range [a, c)

    // Check the base case: if a == c, then queueIndex should equal queue.len()
    if a == c {
        assert(queueIndex == queue.len());
    } else {
        // Otherwise, we check the log entries in [a, c)
        // The key insight is that since LogRangeNoNodeId(log, a, b, nodeId) holds,
        // we know that in the range [a, b), there are no entries with nodeId.
        // And we already established that LogRangeMatchesQueue holds for [b, c).

        // So we can build the argument inductively:
        // For each index i in [a, b), we have log.contains_key(i) and log[i].node_id != nodeId
        // For each index i in [b, c), we have log.contains_key(i) and the matching queue behavior

        // Let's consider the first element of the combined range [a, c)
        assert(log.contains_key(lower));
        
        if log.index(lower).node_id == nodeId {
            // If it's a local node entry, we must have a corresponding queue element
            assert(queueIndex < queue.len());
            assert(updates.contains_key(queue.index(queueIndex as int)));
            assert(updates.index(queue.index(queueIndex as int)) is Placed);
            assert(updates.index(queue.index(queueIndex as int)).arrow_Placed_idx() == lower);
            
            // Continue recursively
            concat_LogRangeNoNodeId_LogRangeMatchesQueue(
                queue, log, queueIndex + 1, lower + 1, upper, c, nodeId, updates
            );
        } else {
            // If it's not a local node entry, continue without consuming queue element
            concat_LogRangeNoNodeId_LogRangeMatchesQueue(
                queue, log, queueIndex, lower + 1, upper, c, nodeId, updates
            );
        }
    }
}
}
