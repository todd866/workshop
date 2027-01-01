# Can one paired clock win a race for shared sites?

[Mechanical inputs](CLOCK_RAY_WRITE.md) · [Lean](RayRace.lean) · [Exact counts and event checks](clock_ray_race.py) · [Index](README.md)

Start with one productive pair H and 99 independent competitors I. Each occupied site can reach the same two destinations as its neighbours, with overlapping claims resolved by first arrival. The independent strategy always makes the first attempt sooner. The paired strategy always makes the second attempt sooner.

**Place the pair at the advancing edge and it takes over 63% of a 600,600-site patch. Move it one site inward and it has no descendants on layer 10.** These results at price 0.10 allow arbitrary new oscillator phases, small start offsets and either winner of an exact tie.

The edge provides a route where the advantage on second attempts compounds. Removing that route changes the outcome. With periodic lateral boundaries even one independent founder among 99 productive pairs occupies the entire advancing front by layer 908. Earlier sites keep their original owners.

| Geometry and starting position | Price | H sites on layer 1,000 | H sites on layers 0 through 1,000 |
|---|---:|---:|---:|
| Expanding, rightmost founder | 0.10 | 754–758 of 1,100 | 378,726–380,692 of 600,600 |
| Expanding, rightmost founder | 0.08 | 426–431 of 1,100 | 214,427–217,232 of 600,600 |
| Expanding, one site inward | 0.10 | 0 of 1,100 | 10 of 600,600 |

The expanding patch also supports a continuous family of at least **121 independent mechanical parameters** behind the same activation and connection record through a common time. The fresh sites supply the phase diversity. We show how much of it can still be present after connection.

## Local rule and costs

Use [the funded crossings and independent comparison](CLOCK_RAY_WRITE.md), including separate unit-energy preparations, prescribed hardware, a pre-energized fresh site and dimensionless drag $0<\epsilon\le10^{-18}$. H starts with opposite catch directions and writes opposite directions in every successful child. I pools immediately without a spring fee and activates independent devices. This race tests expansion of an already productive seed. At these prices a poorly matched founder from the preceding example cannot reproduce.

Sites in layer $n$ have columns $0$ through $99+n$. An occupant of column $j$ spends its first whole payment on column $j$ of the next layer and its second on column $j+1$. The periodic variant uses 100 columns with addition modulo 100. A destination keeps the earliest claim. A failed attempt still consumes the payment. No later payments have a route. There is no round barrier, scouting or reallocation. Generations index distance along the graph, never a time for simultaneous updates. A claim at one site has no other effect on the parent or its neighbours. The price is paid from each parent's own receipts. The sites provide the energy for subsequent motion.

Use units of $10^{-5}$ in slow time $s=\epsilon t$. Founding times lie anywhere in $[0,100]$. Outward-rounded bounds on delays after activation follow from the earlier integer payment brackets.

| Price | H first $[a,A]$ | H second $[b,B]$ | I first $[c,C]$ | I second $[d,D]$ |
|---|---:|---:|---:|---:|
| 0.10 | 26754–26790 | 43737–43813 | 23407–23414 | 54028–54037 |
| 0.08 | 23678–23707 | 36594–36652 | 18266–18273 | 40636–40643 |

The check imports the previous rational enclosures of $e^{-s}$. Alternating Taylor sums of orders 16 and 17 at the proposed endpoints certify each bound. Everything below also works for arbitrary delays inside those boxes, a larger class than the mechanical trajectories. In particular the proof needs no random phase distribution. The time unit is for arithmetic only.

## An expanding region with two competing routes

Take H at column 99. At layer $n$, columns 0 through 98 stay I. No H path moves left. The rightmost column $99+n$ is reachable only from H. Write a contested column as $98+k$, $1\le k\le n$. An H path to it takes $k-1$ second ports and $n-k+1$ first ports. An I path needs at least $k$ second ports. Starting farther left cannot improve its lower bound because $d>c$.

Set $g=100$. Two sufficient tests settle all but a narrow strip.

$$
\begin{aligned}
g+(n-k+1)A+(k-1)B &< (n-k)c+kd &&\Longrightarrow H,\\
g+(n-k)C+kD &< (n-k+1)a+(k-1)b &&\Longrightarrow I.
\end{aligned}
$$

The issue is that a cheap path on paper might be blocked upstream. For H, travel first along the uncontested right edge for $k-1$ steps, then straight in the target column. Removing one final straight step subtracts $A$ from H's upper cost and only $c$ from I's lower cost. Since $A>c$, the strict comparison holds at every contested prefix of that route. Induction ensures H gets through. If a different H parent wins earlier it only improves the bound.

For I, stay in column 98 for $n-k$ steps and take the second port $k$ times. Removing a final second step saves $D$ against $b$. Since $D>b$, the same prefix argument works. Even if an earlier I arrival replaces a planned parent, it offers the required port within the same bound. This is why local first arrival suffices. Neither side needs global path information.

In [the Lean file](RayRace.lean), H uses coordinates $(n-k+1,k)$, the counts shifted so the uncontested edge is the first coordinate zero. I uses the transposed coordinates. The unused origin is outside the race. The two axis bounds, upper offer and winning predecessor clauses in `Front` are consequences of the rules above. The proof derives the lower arrival bounds by induction before proving the protected routes. At layer 1,000 and price 0.10, H is guaranteed for $k\ge248$ and I for $k\le243$. Adding the exposed site gives the reported range. The script sums both tests over all layers, allowing every unresolved site to go either way. The bounds are conservative. Endpoint delay schedules that attain them in the interval model need not be physical trajectories.

## One step inward

Put H at column 98 and I everywhere else at price 0.10. Every original I column stays I along its direct path because $100+23414n<26754n$ for $n\ge1$. Any H descendant needs at least $26754n$ time. H cannot take column 99, so its only possible continuation stays at 98.

Through layer nine, even the latest direct H arrival beats the earliest I arrival requiring at least one second port,
$100+26790n<(n-1)23407+54028$. At ten the reverse comparison holds even for the latest I offer from column 97,
$100+(n-1)23414+54037<26754n$. The H lineage has exactly ten sites including the founder. Moving it inward exchanges the two starting labels and changes no local rule.

## Closing the edge

On a ring, fix just one I seed. Any destination is $k\le99$ forward steps around the ring from that seed. First continue straight for $n-k$ steps, then use the second port $k$ times. For all $n\ge908$,

$$
100+(n-k)23414+k54037<26754n.
$$

The first part is protected by straight speed. On the second part every earlier prefix is safer since each second step adds more to I's upper cost than to H's lower cost. Thus I wins every column. This excludes continued spread of H on this ring despite any initial numerical majority short of unanimity. It says nothing about removing earlier occupants or about a system with backflow and replacement.

## How much variation survives the same record?

Record site identities, winning strategies, inherited directions, activation times and spring connection times through the observation instant. Keep internal displacements, velocities and reservoir trajectories out of this record. The following is an existence result for one common record. A record including more internal variables need not have the same ambiguity.

**Find a simultaneous population.** Use the 0.10 expanding example. Omit the founder. At least 378,725 H activations occur by $100+43813\cdot1000$ time units, since every H path has at most 1,000 edges. Divide into 3,130 half-open intervals of length 14,000. At least one contains 121 H births. Observe 12,500 units after its right endpoint. Those devices have slow ages between 0.125 and 0.265. None can yet have made even its first offer, which takes at least 0.26754. In particular they are not ancestors of one another. Changing their starting phases cannot change any claims through that instant.

**Fix their individual connection times.** We now construct a family of preparations at those same births. Let $U=929/1050$ and $\tau=-\log U$. Give every selected pair the same local connection age in physical units,
$t_0=\tau/\epsilon+1/2$. This is an analytical choice of initial conditions. No controller uses it. The corresponding slow age is below 0.125. Let each pair independently choose a common displacement $x\in[-0.001,0.001]$ at that connection.

Here is why those data can be realized without an earlier connection. Use the pre-contact scalar modes from [the preceding calculation](CLOCK_RAY_WRITE.md). Their mouth energies start at $b_i$ and their frequencies exceed 2.23. The corrected energy identity bounds the actual energy between $b_i e^{-\epsilon t}$ times $(1-\rho)/(1+\rho)$ and its reciprocal factor, where $\rho=\epsilon/(2\omega_i)$. At A's fee time the energy is $Ub_A$. Hence the physical time differs from $\tau/\epsilon$ by at most
$\log((1+\rho)/(1-\rho))/\epsilon\le1/(\omega_A-\epsilon/2)<0.45$. B funds earlier. Thus both are ready at $t_0$ and could not jointly have been ready before $t_0-0.95$.

At fixed $t_0$ the initial equal-energy circle in scaled displacement and velocity is mapped by invertible linear evolution to an ellipse around zero. At velocity zero its displacement magnitude exceeds 0.24 by the energy bounds. Each proposed $x$ therefore has two continuous velocity branches of opposite sign. Use the inherited sign at each mouth and invert the linear evolution. This preserves the required initial energy exactly.

On the preceding 0.95 interval each damped sinusoid's displacement envelope exceeds 0.24. A displacement within the catch window of 0.012 puts its angle within 0.051 radians of a sine zero. Since $2.25\cdot0.95+2\cdot0.051<\pi$, any earlier qualifying time must be near the same zero as at $t_0$, within $2\cdot0.051/2.23<0.05$ physical units. On that short interval both velocities retain their opposite signs, since the angle stays within 0.17 radians of a zero and the envelope derivative is negligible compared with the cosine term. Their displacement difference is strictly monotone. It vanishes only at $t_0$.

**Distinct states remain distinct.** Compare two choices of $x$ at one pair. Immediately after switching, the difference energy of the full two-chain state is at least $(x-x')^2$ since both mouth displacements differ by $x-x'$ and the stiffness is at least the identity. The difference obeys the same linear damped equation. Its energy derivative is at least $-2\epsilon$ times its energy. By the observation time it retains a fraction at least $e^{-0.53}>1/2$. This bound includes the parts of the waves travelling down the chains. It need not hold for a detector at either mouth alone.

The 121 choices thus give a continuous injective image of a 121-dimensional cube in the full mechanical state behind a single record to date. The count can grow at least linearly with patch depth by the same argument, since the guaranteed H sector contains quadratically many sites and the time bins grow linearly. The family uses varying initial conditions. It neither generates independent information from nothing nor proves that later records remain identical. The shared events here are local to each pair. The entire patch has no established common oscillation.

## Checks and limits

Run beside [the earlier bounds](clock_ray_write.py) in a Mathlib environment (tested with Lean 4.36.0 and Python 3).

```sh
python3 -B clock_ray_race.py
lake env lean -DwarningAsError=true RayRace.lean
```

* The script verifies rational delay and retention margins, counts the guaranteed regions and compares them to direct endpoint races. An independent priority queue and a layer-based recursion agree on time and owner at all 28,864 sites in 32 mixed tests. These finite runs check implementation. The interval proof provides the uniform claims.
* The 17 Lean declarations cover conditional arrival and sector proofs, specific layer and obstruction bounds, propagation along a ring route, the counting argument for simultaneous activity and scalar and product injectivity steps. The reduction from spring dynamics, the axis and graph interpretation, the ellipse construction and the energy evolution argument are written proofs.
* Port order, graph geometry, separate fresh resources, one-use sites and first arrival are supplied. Swapping the preferred port mirrors the privileged edge. A shared resource contest does not imply a universal advantage for coordination, and no preferred spatial dimension follows from this directed graph.
