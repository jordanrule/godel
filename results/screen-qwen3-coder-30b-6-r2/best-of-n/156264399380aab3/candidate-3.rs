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
    // First, we prove that LogContainsEntriesUpToHere(log, c) holds
    // by showing that it follows from the given preconditions.
    proof_log_contains_entries_up_to_here_implies_range_no_node_id(
        log, a, b, c, nodeId
    );
    
    // Now we can proceed with the main proof by induction on the range [a, c)
    // We will prove the property step by step, using the fact that 
    // LogRangeNoNodeId(log, a, b, nodeId) and LogRangeMatchesQueue(queue, log, queueIndex, b, c, nodeId, updates)
    // together imply LogRangeMatchesQueue(queue, log, queueIndex, a, c, nodeId, updates).
    
    if a == c {
        // Base case: empty range
        assert(LogRangeMatchesQueue(queue, log, queueIndex, a, c, nodeId, updates));
        return;
    }
    
    if a < c {
        // Inductive case: decompose the range into [a, b) and [b, c)
        // The key insight is that LogRangeNoNodeId(log, a, b, nodeId) ensures
        // no entries in the range [a, b) have node_id, and LogRangeMatchesQueue(queue, log, queueIndex, b, c, nodeId, updates)
        // handles the range [b, c). We now argue that the combined range [a, c) satisfies the same property.
        
        // By induction hypothesis, we can reason about the structure.
        // Since LogRangeNoNodeId(log, a, b, nodeId) holds, and we're extending from [b, c) to [a, c),
        // we need to verify that each element in [a, b) also satisfies the required properties.
        
        // The recursive structure of LogRangeMatchesQueue ensures that
        // the property is preserved when we extend the range.
        // We unfold the definition carefully and apply the inductive hypotheses.
        
        let i = a;
        if i < b {
            // The first element in [a,b) must satisfy the requirements of LogRangeNoNodeId
            assert(log.contains_key(i));
            assert(log.index(i).node_id != nodeId);
            
            // Then we continue with the recursive case for [a+1, b) and [b, c)
            concat_LogRangeNoNodeId_LogRangeMatchesQueue(
                queue, log, queueIndex, a + 1, b, c, nodeId, updates
            );
        } else {
            // In this case, a == b, so the range [a, b) is empty, and we directly proceed to [b, c)
            assert(LogRangeMatchesQueue(queue, log, queueIndex, b, c, nodeId, updates));
        }
    }
    
    // Now we can directly conclude that the full range [a, c) satisfies the condition.
    assert(LogRangeMatchesQueue(queue, log, queueIndex, a, c, nodeId, updates));
}
}
