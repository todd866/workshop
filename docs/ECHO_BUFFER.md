# Can one pair replace nine by keeping earlier readings?

Yes, with independent restarts, enough storage and no deadline. The [work comparison](ECHO_WORK.md) bounds one continually updated phase pair at 0.339623 when p ≤ 0.875. One pair with memory can instead make nine independent references in sequence and perform the same votes as nine simultaneous pairs. Perfect storage gives identical distributions. Producing the references now takes 243 ticks instead of 27.

## Unequal ages

Each job starts with independent uniform phases and makes one kick per tick at p = 0.875. A stored phase survives each tick with probability r, otherwise it becomes independently uniform. A reading of age t retains rᵗ times its initial bias. Fresh inputs and storage errors are independent across jobs. Voting takes no time and has retention 0.8. The comparison fixes 243 kicks and excludes restart, storage and voting costs.

Take three readings with biases a,b,c. The [reversible vote](ECHO_REFERENCE.md) uses the first on ties. Independence gives output bias before vote noise

    V(a,b,c) = (4a+b+c+3bc−4abc)/5.

The probability of the reference label is the probability the first reading is correct and the other two differ, plus the probability the other two are both correct. That yields the formula above. Exchanging the first two inputs changes V by 3(a−b)(1−c)/5. Give the most reliable input the tie. Every input increases or preserves V.

## Nine fixed jobs

With m producers, the nine 27-tick jobs can finish at ages 27 floor(j/m) for j from 0 to 8, scheduling backwards from the deadline. No schedule can make the sorted ages younger. Group them in any of 280 unordered partitions into three triples. Vote as soon as each triple is complete and store the result until the final vote. Waiting for a common additional retention factor h before the first vote cannot help here because

    hV(a,b,c) − V(ha,hb,hc) = h(1−h)bc[3−4(1+h)a]/5.

Every raw input has bias below 3/8, making this nonnegative. The search uses the best partition for each case.

| Producers | Ticks required | r = 0.99 | r = 0.999 | Perfect storage |
|---:|---:|---:|---:|---:|
| 1 | 243 | 0.23024 | 0.34611 | 0.37119 |
| 2 | 135 | 0.28954 | 0.35986 | 0.37119 |
| 3 | 81 | 0.32099 | 0.36489 | 0.37119 |
| 4 | 81 | 0.33830 | 0.36720 | 0.37119 |
| 5 | 54 | 0.35247 | 0.36952 | 0.37119 |
| 9 | 27 | 0.37119 | 0.37119 | 0.37119 |

One producer crosses the single-state ceiling at approximately r = 0.998712. At r = 0.99 the nine-job design needs five producers to exceed it. For a deadline T and these jobs, m floor(T/27) must be at least nine even with perfect memory.

## Smaller trees change the answer

At r = 0.99, three simultaneous 81-tick jobs followed by one vote give 0.35633, beating the ceiling with only three producers. For this one-vote design, enumerating positive integer job lengths summing to 243 gives best biases 0.30813 with one producer and 0.33936 with two. Jobs on the same producer are back-to-back, with the last jobs finishing at the vote. At r = 0.999 one producer reaches 0.34776. These comparisons do not give a universal minimum over circuits.

**Thesis.** What a population supplies in this model is independent readings before old ones decay. Serial reuse can substitute for simultaneous production if the system has the time and memory. The storage and restarting machinery may itself require considerable physical organisation.

[Lean](../lean/mathlib/Unification/Signalling/EchoBuffer.lean) checks the unequal vote algebra, ordering and delay identities. Scheduling arguments are on paper. The [replay](../checks/verify_echo_buffer.py) enumerates vote outcomes on a grid and compares schedules numerically.

    (cd lean/mathlib && lake build Unification.Signalling.EchoBuffer)
    python3 -B checks/verify_echo_buffer.py
