# Which rhythm survives when changing roles costs energy?

[Voluntary participation](CLOCK_RAY_TENURE.md) · [Mixer competition](CLOCK_RAY_ROLES.md) · [Lean](RayBatch.lean) · [Exact checks](check_ray_batch.py) · [Index](README.md)

At a price of 0.69 per member per switch, alternating at every crossing fails. Holding a role for three crossings also fails. **Two crossings per role are sustainable and maximise mean joint return.** This comparison covers all deterministic recurring binary schedules and all fixed mixer weights in the preceding model. It requires no reward for periodicity.

## A test for every schedule

Keep the load, private fallback and fixed mixer of RayRoles. Let $a\ge b$ denote the strong and weak expected **surpluses**, in units of $3/4480$ of load. These are payoffs, not amplitudes. At mixer weights $(12,5)/13$ they are $7,-5$. For any allowed mixer,

$$a\le7,\qquad b+(5/7)a\le0,\qquad (a+b)/2\le1.$$

These follow respectively from the maximum score 14, the no-deal result at transfer fraction $5/12$, and the group optimum. In particular for $x\ge5/7$ we have $b+xa\le7x-5$. Below that threshold $b+xa\le0$ for any potentially viable pair since $a$ must be positive.

Consider a bi-infinite binary schedule designating the strong member at each crossing. Both members pay $C\ge0$ at the first crossing of every new run. Each can permanently exit **before** paying. Require strictly positive expected continuation excess for both at every crossing, with discount $0<d<1$. Normalise discounted sums by $1-d$ and put $c=(1-d)C$. No redistribution takes place.

A constant assignment fails. An arbitrarily long weak run also fails since $b<0$ and even the best future is bounded by $a$. Thus a viable schedule has a longest run $K$. Set $x=d^K$. At the beginning of that run the weak member's value is

$$w=b(1-x)-c+xh,$$

where $h$ is its value at the next switch. Write $s>0$ for its partner's value there. From that switch on, the next switches occur no later than offsets $0,K,2K,\ldots$. Hence $h+s\le a+b-2c/(1-x)$. Substituting this bound and using strict participation gives

$$c(1+x)<(b+xa)(1-x).$$

Consequently $x>5/7$ and

$$C<C_K=\frac{(7d^K-5)(1-d^K)}{(1-d)(1+d^K)}.$$

This bound is attainable as a strict threshold. Repeat blocks of exactly $K$ at the optimal mixer. The weak and strong starting values satisfy $w=b(1-x)-c+xh$ and $h=a(1-x)-c+xw$. Solving gives precisely the same inequality for $w>0$. The strong start is better. Within a weak block fewer negative loads remain and the switch charge has been paid. Within a strong block the remaining positive loads lead into a positive weak start. Thus all crossings pass.

## Competition between pairs

For positive price, choose the **largest** integer $K$ passing the test. No viable schedule can switch less frequently in the long run than $1/K$. Equal blocks realise this rate with per-member mean surplus $1-C/K$. For periodic words equality requires all runs to have length $K$. Aperiodic schedules can tie the mean with deviations of zero density. If no integer passes, no fixed mixer and deterministic schedule in this class can sustain strict participation.

At $d=0.9$ the thresholds for one, two and three crossings are about 0.6842, 0.7033 and 0.1614. Four or more fail even at zero price. The thresholds need not decrease in order.

| Price per change | Best block | Winning speed ratio up to exchange |
|---|---:|---:|
| 0.10 | 3 | 1 to 5 |
| 0.50 | 2 | 1 to 3 |
| 0.69 | 2 | 1 to 3 |
| 0.71 | none | none |

For the speed column use the half-circle gate from RayTenure. At successive sum-phase crossings the control phase advances by $\rho=u/(u+v)$. Put $r=\min(\rho,1-\rho)$. In either direction a step of length $r\le1/2$ crosses at most one half-turn boundary. Counting boundaries on the unwrapped line gives $2rn+O(1)$ switches in $n$ steps, including the half-open endpoint convention. Hence the optimum requires $r=1/(2K)$. That step gives exactly $K$ consecutive crossings per role for every initial phase, so it suffices. No particular absolute frequency is selected.

For an explicit selection law, fix the sum speed, allow finitely many inherited ratios including a winner, and allocate sites proportionally to positive baseline plus realised long-run mean excess. Assign pairs unable to sustain their arrangement the private baseline. Then a strictly inferior type's share relative to a winner decays geometrically by the ratio of their returns. This assumes faithful transmission, viability screening and comparison over long histories. It does not derive the phase gate, discovery of an absent winning ratio or the ability to survive initial losses. The bounds concern expected return with cost per change, without a cost for waiting or a finite energy reserve. Random schedules whose future is unknown at exit, state-dependent weights and strategic switching are separate problems.

## Verification

Lean checks the longest-run inequality given the tail budget, periodic return algebra, the mixer envelope given its two bounds, price comparisons and the speed identity. The global scheduling proof and selection argument are written. Python enumerates every binary word of lengths 1 through 12 at four prices, checking both members at every cyclic start for viable words. It also checks both phase orbits of the half-cell mesh for every reduced rotation of denominator at most 60. The finite checks use the optimal mixer.

~~~sh
python3 -B check_ray_batch.py
file="$PWD/RayBatch.lean"
(cd ../../lean/mathlib && lake env lean -j1 -DwarningAsError=true "$file")
~~~
