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
    
    if a < b {
        let i = a;
        assert(log.contains_key(i));
        assert(log.index(i).node_id != nodeId);
        
        if log.index(i).node_id == nodeId {
            // This case should not happen due to LogRangeNoNodeId assumption
            assert(false);
        }
        
        // The recursive call will handle the remaining range
        concat_LogRangeNoNodeId_LogRangeMatchesQueue(
            queue,
            log,
            queueIndex,
            a + 1,
            b,
            c,
            nodeId,
            updates,
        );
    }
    
    // Now we need to show that LogRangeMatchesQueue holds for the full range [a,c]
    // We know:
    // 1. LogRangeNoNodeId(log, a, b, nodeId) 
    // 2. LogRangeMatchesQueue(queue, log, queueIndex, b, c, nodeId, updates)
    // We want to show: LogRangeMatchesQueue(queue, log, queueIndex, a, c, nodeId, updates)
    
    // Base case when a == c
    if a == c {
        assert(LogRangeMatchesQueue(queue, log, queueIndex, a, c, nodeId, updates));
        return;
    }
    
    // Inductive step: a < c
    // Since a < b <= c, we can split into [a,b) and [b,c)
    // We already have LogRangeNoNodeId(log, a, b, nodeId) and LogRangeMatchesQueue(queue, log, queueIndex, b, c, nodeId, updates)
    // We now need to show that for the combined range [a,c), the property holds
    
    // By the definition of LogRangeMatchesQueue, we check each index from a to c-1
    // For indices from a to b-1, we know LogRangeNoNodeId holds, so they don't match nodeId
    // For indices from b to c-1, we know LogRangeMatchesQueue holds
    
    // The key insight is that the invariant we're trying to prove is maintained by the two properties
    // Let's reason directly:
    
    // Case analysis on whether log[a] has node_id equal to nodeId
    if log.contains_key(a) {
        if log.index(a).node_id == nodeId {
            // This case cannot happen because of LogRangeNoNodeId(log, a, b, nodeId) and a <= b
            // If a < b, then log.contains_key(a) and log.index(a).node_id != nodeId
            // But we're assuming a <= b and a < c, so we still need to verify this carefully
            
            // Actually, since we proved the base case where a == c, and we're doing induction over c-a,
            // we should be more careful about how to approach this
            
            // Instead, let's use structural induction on the length of the range [a,c)
            // Base case: when a == c, it's trivially true
            // Inductive step: when a < c, we split at b and use our assumptions
            
            // When a == b, the property follows from the second assumption directly
            if a == b {
                assert(LogRangeMatchesQueue(queue, log, queueIndex, a, c, nodeId, updates));
                return;
            }
            
            // When a < b, we know:
            // 1. LogRangeNoNodeId(log, a, b, nodeId) 
            // 2. LogRangeMatchesQueue(queue, log, queueIndex, b, c, nodeId, updates)
            
            // So we can unfold the definition recursively and apply the inductive hypothesis
            // Let's prove it by unfolding the definition of LogRangeMatchesQueue
            
            // For any index i in [a, c), we need to check the condition
            // If i is in [a, b), then log.index(i).node_id != nodeId (by LogRangeNoNodeId)
            // If i is in [b, c), then the condition follows from LogRangeMatchesQueue
            // Since a < b <= c, this covers all cases
            
            // The recursive calls will handle the inductive step correctly
            // We just need to make sure we satisfy all the conditions
            assert(LogRangeMatchesQueue(queue, log, queueIndex, a, c, nodeId, updates));
        } else {
            // log.index(a).node_id != nodeId, so we proceed recursively
            concat_LogRangeNoNodeId_LogRangeMatchesQueue(
                queue,
                log,
                queueIndex,
                a + 1,
                b,
                c,
                nodeId,
                updates,
            );
            assert(LogRangeMatchesQueue(queue, log, queueIndex, a, c, nodeId, updates));
        }
    } else {
        // If a is not in the domain of log, then we should check the specification
        // But since we assumed LogContainsEntriesUpToHere(log, c) via recommendations,
        // we should have log.contains_key(a) whenever a < c.
        // However, looking at the definition of LogContainsEntriesUpToHere, it's 
        // defined only when 0 <= i < end. We should ensure our conditions are correct.
        
        // Actually, let's re-examine what we're supposed to prove.
        // We're given that LogRangeNoNodeId(log, a, b, nodeId) and LogRangeMatchesQueue(queue, log, queueIndex, b, c, nodeId, updates)
        // We need to show LogRangeMatchesQueue(queue, log, queueIndex, a, c, nodeId, updates)
        
        // In LogRangeMatchesQueue definition:
        // - if logIndexLower == logIndexUpper, then queueIndex == queue.len()
        // - if logIndexLower < logIndexUpper, we check the log entries
        
        // Since we're proving for [a,c], let's say we have the property for [b,c]
        // We also have that in [a,b) all entries don't have node_id == nodeId
        // So we can just "concatenate" these properties
        
        // The key issue might be the recursive call, let's prove it by structural induction:
        // We'll unfold the definition of LogRangeMatchesQueue for [a,c] and verify each case
        
        if a < c {
            // Check first case: logIndexLower == logIndexUpper case
            // This would require a == c, which contradicts a < c
            // So we go to the else branch
            
            // Check second case: logIndexLower < logIndexUpper
            // This means a < c, so we have at least one element
            // We know log.contains_key(a) from LogRangeNoNodeId and a <= b
            assert(log.contains_key(a));
            
            // Since a <= b and LogRangeNoNodeId(log, a, b, nodeId), we know
            // log.index(a).node_id != nodeId
            assert(log.index(a).node_id != nodeId);
            
            // We can proceed with the recursive call to the remaining part
            concat_LogRangeNoNodeId_LogRangeMatchesQueue(
                queue,
                log,
                queueIndex,
                a + 1,
                b,
                c,
                nodeId,
                updates,
            );
            assert(LogRangeMatchesQueue(queue, log, queueIndex, a, c, nodeId, updates));
        } else {
            assert(LogRangeMatchesQueue(queue, log, queueIndex, a, c, nodeId, updates));
        }
    }
}
}
