# Can local repairs settle without a common clock?

Yes for the [four-site odd ring](PHASE_ROLES.md), provided a site with two failed comparisons eventually acts. On larger rings the same rule can strand isolated mismatches. More time cannot remove those traps.

## One site at a time

Write 1 for an unsatisfied link and 0 for a satisfied one. A site flips only if both incident links fail. One update therefore replaces 11 by 00. A satisfied link never changes again. The zero-temperature constrained Glauber chain is a related example of this kind of blocking [studied by De Smedt, Godrèche and Luck](https://arxiv.org/abs/cond-mat/0202465).

With odd offset parity, a four-link ring starts with either one or three mismatches. With three, either enabled site leaves exactly one. The order can change which contact sits out. With fresh fair phases half the starts are already ready. If each enabled site acts at rate one and an independent exponential deadline has rate d, the remaining starts succeed before interruption with probability 2/(2+d). The overall chance exceeds 90% exactly when d < 1/2. This counts readiness to attempt repair, not success of the subsequent attempts.

## What survives on a larger ring?

Consider even n and odd offset parity. At least one link is satisfied, so cut the ring there. In each initial run of ones every update clears a pair. Each odd-length run must leave at least one mismatch. Clearing consecutive pairs from the start of each run attains this bound. The **minimum remaining count equals the number of odd-length runs**. For example, 101010 on a six-link ring has three isolated mismatches and cannot move.

A connected set of enabled contacts requires exactly one mismatch under odd parity. For fair independent phases each odd word is equally likely, since either choice of starting phase determines all remaining phases. Count words with exactly one odd run by marking its first 1 and the preceding 0. There are n choices for the location. The other n−2 positions have a unique tiling by 0 and 11, since the rest of the marked run and every other run are even. Conversely every such tiling works.

If T(0)=T(1)=1 and T(k+2)=T(k+1)+T(k), the fraction permitting a successful schedule is n T(n−2) / 2^(n−1). It tends to zero because T grows at the golden ratio per link. This bound allows a scheduler to know the entire configuration.

| Links | Best possible order | Uniform choice among enabled sites |
| ---: | ---: | ---: |
| 4 | 100% | 100% |
| 6 | 93.75% | 93.75% |
| 8 | 81.25% | 76.39% |
| 16 | 29.79% | 21.41% |
| 32 | 2.006% | Not evaluated |
| 64 | 0.00455% | Not evaluated |

**Biological interpretation.** A small group can coordinate its roles without a shared clock. Scaling the same local rule up would require a way to resolve separated failures or a different contact geometry. The numbers concern the specified binary ring, initial law and strict improvement rule. They do not give a size limit for living groups.

[Lean](../lean/mathlib/Unification/Signalling/AsyncRoles.lean) proves the lower bound and attaining schedule on arbitrary cut words, the four-link step up to rotation, the six-link obstruction and the deadline inequality given the race law. The circular counting argument is written above. The [exact replay](../checks/verify_async_roles.py) enumerates every odd word for even sizes 4 through 16, checks all possible next moves recursively and compares the best results with the formula. Larger entries use the formula alone.

    (cd lean/mathlib && lake build Unification.Signalling.AsyncRoles)
    python3 -B checks/verify_async_roles.py
