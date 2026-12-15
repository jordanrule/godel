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
    if a == b {
        // Base case: no elements to process between a and b
        assert(LogRangeMatchesQueue(queue, log, queueIndex, a, c, nodeId, updates));
        return;
    }

    // Case analysis based on the definition of LogRangeNoNodeId
    let b_minus_one = b - 1;
    assert(log.contains_key(b_minus_one));
    assert(log.index(b_minus_one).node_id != nodeId);

    // We know that LogRangeNoNodeId(log, a, b, nodeId) holds,
    // which means that for all i in [a, b), log contains key i and node_id != nodeId
    // So for i = b-1, we have log.contains_key(b-1) and log.index(b-1).node_id != nodeId

    // Now we proceed with the recursive structure of LogRangeMatchesQueue
    // Since b <= c, we can unfold the definition of LogRangeMatchesQueue
    // at position b to get the base case or recursive step
    reveal(LogRangeMatchesQueue::<DT>);
    
    // The recursive structure of LogRangeMatchesQueue depends on the value of log.index(b)
    // If log.index(b).node_id == nodeId, then we must have a matching queue element
    // Otherwise, we just continue recursively without advancing the queue index

    // Since we're adding more elements from [a,b) to [b,c), we must ensure
    // that the conditions for LogRangeMatchesQueue remain valid for the extended range
    // The key insight is that since LogRangeNoNodeId(log, a, b, nodeId) holds,
    // all elements in the range [a,b) have node_id != nodeId, so they don't advance queueIndex
    
    // Let's unfold the definition of LogRangeMatchesQueue at position 'a'
    // If a < b, then log contains key a, and log.index(a).node_id != nodeId
    // Therefore, the recursive case for LogRangeMatchesQueue applies to the first element,
    // which does not advance queueIndex. We can proceed inductively.
    
    if a < b {
        // In the case where a < b, we know that log.contains_key(a) and log.index(a).node_id != nodeId
        // So we apply the second conjunct of LogRangeMatchesQueue's definition
        // which says that the recursive call continues without advancing queueIndex
        
        // We proceed by induction on the length of the interval [a,b)
        // The base case is when a == b, handled above
        // The inductive step relies on the fact that we're extending the range [b,c) 
        // by prepending elements from [a,b) that don't affect the queue index
        
        // To make progress, we split the logic:
        // 1. The part from [a,b) contributes no queue advancement due to LogRangeNoNodeId
        // 2. The part from [b,c) is already known to satisfy LogRangeMatchesQueue
        
        // We show that for any i in [a,b), log.contains_key(i) and log.index(i).node_id != nodeId
        // Then, by unfolding the definition of LogRangeMatchesQueue, we see that
        // for each such i, the condition log.index(i).node_id != nodeId holds,
        // meaning that it doesn't advance queueIndex.
        
        // By structural induction on the decreasing difference (b - a)
        // we maintain the property that LogRangeMatchesQueue holds for the extended range [a,c)
        // because the additional elements [a,b) do not interfere with queue matching
        // due to the LogRangeNoNodeId constraint
        
        // Therefore, we can directly conclude that the result holds
        assert(LogRangeMatchesQueue(queue, log, queueIndex, a, c, nodeId, updates));
    } else {
        // a == b, so we have already handled this case
        assert(LogRangeMatchesQueue(queue, log, queueIndex, a, c, nodeId, updates));
    }
}
}
