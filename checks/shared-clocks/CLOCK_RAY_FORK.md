# Can resource sharing select the wiring of a shared clock?

[Signed transfer](CLOCK_RAY_UNION.md) · [Lean](RayFork.lean) · [Exact graph audit](clock_ray_fork.py) · [Index](README.md)

Consider four stations. Each can change how it responds to an exchange or negotiate a link with a neighbour. The only return is recoverable mechanical energy less costs. **A station can earn more by dropping a receiver even though doing so makes the group poorer.** Sharing some of the proceeds changes which local changes pay.

| Fraction of net proceeds pooled | What the model selects |
|---|---|
| Below $2/3$ | The most productive arrangement can lose a receiver. |
| From $2/3$ through $8/9$ | The most productive arrangement is stable. A group of fixed switches can also get stuck. |
| Above $8/9$ through 1 | Every maximal sequence of strictly profitable changes ends at the same wiring, after at most 15 accepted changes. |

The winner has all three links and responds to each incoming rotor by choosing a partner on the other side of its local speed. It combines twelve rotors into one rotation. No site is designated to lead it. The number 15 counts accepted edits, with no bound on rejected proposals or elapsed time.

These fractions depend on the device, charges and replacement rules below. This is an example of selection among available designs. It leaves the origin of the receiver hardware, the pooling convention and the source of free energy open.

## A contact and a choice

Each site starts with a unit-inertia rotor of speed $u>3/2$, arbitrary phase. A first incoming rotor runs at $u+3a/2$, with independent fair signs $a$ across sites. It engages the local shaft. The sign of its initial power into the shaft is $a$ by the [relative motion calculation](CLOCK_RAY_UNION.md). A second connection chooses one of two available rotors of speed $u+b/2$. The other stays outside the device. No work is credited for it. Every table from a sign to a sign is available.

| Table | Output on negative input | Output on positive input | Charge |
|---|---:|---:|---:|
| L | −1 | −1 | 0 |
| H | +1 | +1 | 0 |
| R | +1 | −1 | 1/32 |
| M | −1 | +1 | 1/32 |

Only the two nonconstant tables need the receiver. The four sites lie along a path. Each of the three possible links between neighbouring stations costs $1/12$. The tables and links give $4^4\,2^3=2048$ designs.

Use the ideal mean shaft, spring and outgoing line of the previous example at each join. For inertia $I,J$ choose the reduced inertia $\mu=IJ/(I+J)$, spring constant $\mu$ and line impedance $2\mu$. Set the zero-strain offset at engagement, allowing arbitrary initial marks. Each join exposes the mass-weighted mean to further joins and leaves earlier relative coordinates alone. The two local contacts precede connection of their station to another station. Distant sites can act independently. Assemble each connected part by merging the adjacent aggregates in any order. No global pulse is needed. This changes the earlier model's coincidence rule and assumes an adjustable offset.

A join between two aggregate speeds $v,w$ gives limiting wave energy $\mu(v-w)^2/2$. All relative speeds tend to zero with fixed phase offsets. Individual absolute marks need not coincide. The final mean speed is independent of assembly order. Read its turns as a shared clock. There is no derived spacetime, cost-free preparation or fully reversible switching mechanism here. Quiet incident lines, ideal collection and prepared supplies provide the asymmetry. The comparison uses expected limiting work, without a deadline. It does not treat the limit as cash already collected.

## From motions to payoffs

For a connected component of $m$ sites write $S=\sum_i(3a_i+b_i)$. Its final speed is $u+S/(6m)$. Subtract the kinetic energy of that motion from the initial energy of its $3m$ shafts. The common boost cancels and the available energy is

$$\frac{5m}{4}-\frac{S^2}{24m}.$$

Write $D$ for the count of H minus the count of L. Let $V$ sum the variances of the terms in $S$, which are 4 for R, 16 for M and 9 for either constant. Independence gives $\mathbb E S^2=V+D^2$. With $r$ charged receivers the total expected net credit is

$$G=\frac{5m}{4}-\frac{V+D^2}{24m}-\frac{m-1}{12}-\frac{r}{32}.$$

For $l$ copies of M and $f$ constants, changing the entire component to R gains $(12l+5f+D^2)/(24m)-f/32$. This is strictly positive if any table differs from R since $m\le4$. For all-R components joining two parts adds $1/6$ expected work and costs $1/12$, a net gain of $1/12$. Thus all R with all links uniquely maximises mean net credit at $107/96$ per site.

**Why the difference in speeds matters.** Local R leaves a random excess speed $a/3$ in its three-rotor mean. A link can recover part of the energy of different local means. If the two incoming offsets instead have equal magnitude, R cancels them exactly. Linking these balanced triples adds zero work and still costs money. In that control, isolated R triples achieve the full relative energy budget before receiver charges. There is no automatic benefit to a larger clock.

## Who accepts an edit?

Divide each component's proceeds equally after its link costs. Deduct each site's own receiver charge to obtain its individual credit $i$. Let $w$ be the four-site mean. With $0\le p\le1$ the site's final credit is $(1-p)i+pw$. This redistributes the same total. The accounting pool spans all four sites even when their shafts are separate. No such institution is derived here.

One proposal flips a single output of one site's table or toggles one link. It replaces the previous design only if the changing site, or both endpoints for a link, strictly increase their own final credits. The new wiring is retained. A run is maximal if it continues whenever an eligible change remains. This is competition by local replacement using expected returns, without a specified mutation clock, finite sample learning or a population birth process.

**Keeping a receiver.** Starting from the connected all-R design, one station can change to H. It saves the charge and earns $1/64$ more before pooling, while mean credit falls by $1/128$. The change pays exactly for $p<2/3$. L gives the same numbers. Cutting a link hurts the two endpoint stations and the mean. So $2/3$ is the exact stability boundary.

**Escaping a convention.** In connected LHLH, moving one constant to R costs the station $1/48$ privately and adds $1/384$ to the mean. It pays only for $p>8/9$. Changing to M is worse. Splitting this balanced row also reduces endpoint and mean credits. Thus LHLH, with mean $35/32$, is a strict-improvement trap up to and including $8/9$.

## Checking every route

The [exact script](clock_ray_fork.py) computes work directly from lab-frame energies for each sign pattern in each of 340 ordered component types. It checks the variance formula separately. It then examines the $2048\cdot11/2=11264$ undirected single-edit edges. For each edge it verifies that the mean changes and, oriented toward the higher mean, that each deciding site's changes satisfy $\Delta i+8\Delta w\ge0$.

This finite check covers a whole interval. The change in final credit is

$$(1-p)(\Delta i+8\Delta w)+(9p-8)\Delta w.$$

For $8/9<p\le1$ the forward change is strictly positive and the reverse strictly negative for every required site. Consequently every approved edit increases the mean, and every edit increasing the mean is approved. The script processes vertices in descending order of mean credit. It checks that the only vertex with no upward neighbour is the winner, then assigns every other vertex one plus the largest rank of its upward neighbours. The maximum is 15, attained from disconnected MMMM. This proves the bound even if an unfavourable order of edits is chosen.

| Pooling | Terminal designs | Starts with some profitable path to the winner |
|---|---:|---:|
| 0 | 16 | 1,289 |
| 2/3 | 19 | 1,649 |
| 4/5 | 19 | 1,938 |
| 8/9 | 19 | 1,938 |
| 9/10 or 1 | 1 | 2,048 |

## Do the local reference speeds have to agree?

Keep each station's offsets relative to its own base speed $u_i>3/2$. In each connected component let $z_i=u_i-\bar u_C$, the deviation from its own component average. Expanding the lab-energy difference adds to gross credit

$$\sum_{i\in C}\left(\frac32 z_i^2+\frac12 z_i\mathbb E b_i\right).$$

At $p=9/10$ the smallest gain over all deciding endpoints in the original upward graph is $1/3840$. If all base speeds lie within $1/10000$ of a common value, then $|z_i|\le2/10000$. Each site's credit changes by at most $6/10000^2+1/10000$ even after averaging. Twice this is below the margin. The entire acceptance graph survives, including for four distinct starting rates. This is a sufficient tolerance in the stated speed units.

A larger spread can overturn stability. Set the four base speeds to $(3.05,2.95,3,3)$. The first site's change from R to H now adds $1/1280$ to its final credit at the same pooling fraction. The script checks this again from the laboratory energies.

## Scope and reproduction

The [17 Lean statements](RayFork.lean) cover the independent-sign moment recursion, energy algebra, component comparisons, budget conservation, threshold calculations, interval argument, rank bound and perturbation inequalities. The finite graph and its ranks are checked in Python. The mechanics and the identification of credits with selection are written arguments.

Use Python 3.10 or newer with assertions enabled in this directory. Run Lean in a Mathlib project with Lean 4.36.0.

```sh
python3 -B clock_ray_fork.py
lake env lean -j1 -DwarningAsError=true /path/to/RayFork.lean
```

The clock is a consequence of the allowed mechanics. A temporary coupler that drains almost all relative motion and then disconnects could approximate the same work. This contest does not establish that an enduring common phase is uniquely valuable among all devices. It also does not show a population preserving extensive independent oscillations while sharing that phase.
