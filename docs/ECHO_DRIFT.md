# When should two memories overrule the present?

Three readings report one of five labels. When the older two agree against the newest, should a receiver follow them? The answer can reverse while the accuracy of every reading stays fixed.

| Source of error | Newest | Middle | Oldest | Vote | Best possible accuracy |
|---|---:|---:|---:|---:|---:|
| Independent memory loss | 68% | 48.8% | 37.28% | 68.362496% | 68.362496% |
| Shared environmental change | 68% | 48.8% | 37.28% | 65.5424% | 68% |

A receiver sees only the ordered readings. It gets equal credit for each correct current label. The vote follows the newest unless the two older readings agree. Both actions have perfect implementation. There is no extra voting noise or cost here.

## Matched histories

A channel of bias t copies its input with probability t and otherwise draws uniformly, including the original label. All draws and keep decisions are independent. Start uniformly. In the changing environment the target passes through channels u then v. Observe each target through a channel of bias t. In the fixed environment observe the same target independently with biases t, vt, uvt from newest to oldest. In the table t = u = v = 3/5.

The three individual accuracies match because successive channels multiply biases. In the changing environment a recent redraw can leave both older observations reporting the same obsolete state. Pair statistics can distinguish the models.

## Decision boundary

Use the [buffer](ECHO_BUFFER.md) scale of five times output bias. For fresh, middle and old sensor biases a,b,c the independent score is P(a,vb,uvc), where P(a,b,c) = 4a+b+c+3bc−4abc. For the changing environment condition on both keep decisions. When only the older transition keeps its state, the older readings agree with probability (1+4bc)/5 and their common label is independent of the present. The other three cases reduce to independent votes. The resulting score S satisfies

    S − P(a,vb,uvc) = u(1−v)bc[3v−4a(1+v)]
    S − 5a = −a+vb+uvc+ubc(3v−4a).

Shared history can also help the vote. For example a=b=c=1/5 and u=v=4/5 give a positive first difference.

For equal raw biases t, following the older pair is optimal exactly when S ≥ 5t in the changing model, allowing ties. To see why, write H(t)=1+4t and L(t)=1−t. With unequal older labels the middle label gets at least as much support from the older pair as the oldest, since H(t)L(ut)−L(t)H(ut)=5t(1−u). If all labels differ, the newest beats or ties the middle by 5t(1−v)(1−ut²) in likelihood units scaled by 125. If the newest matches either older label, its likelihood only improves relative to the other candidates compared with the all-distinct case. An absent label never beats all observed labels. When both older labels agree against the newest, their likelihood margin is 5(S−5t). All such conflicts are equivalent by symmetry.

For independent readings, each matching label multiplies likelihood by H/L, increasing with bias. Only agreement of both older labels could outweigh the newest. Endpoints follow by continuity. Thus in either model the best of these two policies attains the full decision optimum.

[Lean](../lean/mathlib/Unification/Signalling/EchoDrift.lean) checks the polynomial identities. The decision argument above is on paper. The [exact check](../checks/verify_echo_drift.py) sums the largest joint mass for each of 125 words under each model for 216 parameter triples. Run `python3 -B checks/verify_echo_drift.py` and, from lean/mathlib, `lake build Unification.Signalling.EchoDrift`.

[Glaze, Kable and Gold](https://pmc.ncbi.nlm.nih.gov/articles/PMC4584511/) study evidence accumulation under environmental change. The comparison here isolates the source of error at matched marginal accuracy.

## Biological thesis

A protective response may continue to reproduce an earlier environment after the surroundings have changed. Look for histories with matched individual cue reliability but different shared exposure. Compare responses specifically when the older cues agree against the present. This model explains a decision error. It leaves open whether repeated action alters the receiver itself.
