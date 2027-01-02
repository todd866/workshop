# Can a rhythm pay for its own propagation?

[Load](CLOCK_RAY_ROLES.md) · [Switches](CLOCK_RAY_BATCH.md) · [Stable region](CLOCK_RAY_ISLAND.md) · [Handoffs](CLOCK_RAY_NURSERY.md) · [Lean](RayCapital.lean) · [Checks](check_ray_capital.py) · [Index](README.md)

The earlier branching argument provided two fresh contacts at every site. Here the number is zero, one or two according to realised earnings. In one finite-budget example a pair holding each role twice has at least **26/133** probability of an infinite certified lineage from a uniform founder. Switching every time or using the best private path gives extinction of certified lines almost surely under the same terms.

## The account

Use separate accounts for the two members. One load success pays one unit. Each member begins with $R=78,600$ and pays upkeep $179/320$ per crossing, chosen to equal the best private expected return after path charges. The shared installation costs each $5/128$ per crossing, the private path $1/64$. Each role change costs each member $0.69u$, where $u=3/4480$. Count the transition into the first role from the cyclic predecessor. Pay charges before collection. Neither account can borrow.

After $N=537,600,000$ crossings the site retires. It funds as many of two fresh contacts as both members can afford. Each member pays $P=39,300$ per contact and deposits a new $R$ for the corresponding successor member. No unused balance follows the children. Bankruptcy stops the site. Contacts are purchased before seeing their states. Retiring releases the original reserves to the extent they remain. Two children therefore require a net gain of $R+2P=157,200$ per member.

These illustrative prices and the long earning window give a conservative existence example. They are not measured costs or a minimum lifetime. We assume available fresh sites at this price, incoming loads, inherited controller types, independent trials across time and sites, and the reversible contact rule of RayNursery. Within a crossing the two members can have correlated outcomes. Only the controller update and handoff are claimed reversible. The accounts, available energy and retirement rule are inputs.

## Paying through bad runs

The optimal mixer gives expected gains of $7u,-5u$ before switching. Holding each role twice yields mean gain $0.655u$ per crossing. Every starting phase gives total expected gain 235,800 and cumulative expected gain above −1 at every prefix, by grouping full four-step cycles and at most three residual steps.

Imagine continuing all trials even after hypothetical insolvency. Each member's deviation from expected cumulative gain is a sum of independent centred variables with total variance at most $N/4$. The probability of ever reaching absolute deviation 78,000 is at most $N/(4\cdot78000^2)$. Indeed partition by first crossing of this threshold. Conditional on that past the remaining sum has zero mean, so the conditional final second moment is at least the squared threshold. On the complementary event the account always has more than one unit before the next charge and ends above the two-child target.

A union bound gives simultaneous financing probability at least $2423/2535>19/20$ for every certified state. No independence between accounts is needed.

## From financing to survival

Use the unit disk and symmetric contact operator $K$ of RayNursery. Two-contact funding is decided independently of fresh receiver deviations. For a lower bound ignore single contacts and thin the two-contact events to probability $s=19/20$ at every certified state. This comparison can use auxiliary randomness and is not a physical decision rule. A radial lower recursion starting at $f_0=1$ is

$$f_{n+1}=s[1-(1-Kf_n)^2].$$

If its mean ever falls to $m<26/133$, subsequent steps satisfy $f_{i+1}\ge s(2-m)Kf_i$. The disk overlap mean $a=1-3\sqrt3/(4\pi)>7/12$ gives $s(2-m)a>1$. Also $f_n\ge(s/4)^n$ everywhere. For powers of two $j$, symmetry and the square-mean inequality give $\int K^j1\ge a^j$ under normalised disk area. Thus the mean after another $j$ steps is at least $(s/4)^n[s(2-m)a]^j$, eventually exceeding one. This proves the claimed bound by decreasing events and finite branching.

## Faster switching can pay for one and still fail

Grant both controls the same contact opportunities and disk geometry, even allowing them to use the prepared control state independently of the earning policy. The alternating pair earns 111,600 in expectation per member after charges, the private pair zero. For either, funding two requires a particular member to exceed its expected gain by at least 45,600. The second moment bound gives probability at most $N/(4\cdot45600^2)<13/200$. Allowing one child even on every other outcome gives expected attempts at most $q=213/200$.

One generation alone does not settle extinction. From any certified state the expected number of certified grandchildren is at most

$$q^2(K^2 1)(x)\le q^2\int K1\,d\mu=q^2a<4/5.$$

The first inequality uses the contact density bounded by one relative to uniform disk measure and nonnegative integrands. The radial bound survives free rotations. Iteration gives probability at most $(4/5)^j$ of any certified descendant at depth $2j$. This concerns paths staying in the region at every link. Loss of that guarantee need not destroy the actual rhythm.

## What was checked

Lean checks prices, liquidity, variance and branching inequalities. The maximal inequality, conditioning, operator and extinction arguments are written. Python integrates the joint load law for both role orders using 14,336 weighted cases, then checks every cyclic start and the budget margins by exact arithmetic. It compresses full cycles analytically. No simulation of half a billion trials is required.

~~~sh
python3 -B check_ray_capital.py
file="$PWD/RayCapital.lean"
(cd ../../lean/mathlib && lake env lean -j1 -DwarningAsError=true "$file")
~~~
