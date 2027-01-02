# How much reversible memory keeps a spring engaged?

[Local springs](CLOCK_RAY_TETHER.md) · [Steady loads](CLOCK_RAY_RESERVE.md) · [Lean](RayRatchet.lean) · [Reproduction](check_ray_ratchet.py) · [Index](README.md)

An edge can stay bound after the first meeting by advancing a reversible register at every local meeting. A sharp price follows. To cover $N$ successive intervals starting from a free register requires at least $N+1$ distinguishable states of an autonomous reversible register. A cyclic register attains the bound. For two sites the first return to free operation interrupts service, even with full stores at release.

## What is reversible?

Keep the [finite tree and narrow speed budget](CLOCK_RAY_TETHER.md). Replace the one-way spring latch by an integer $k$ on each equipped edge. Start at zero. At each isolated phase coincidence advance $k$ by one. The spring operates while $k\ne0$. Use the signed principal phase difference as its extension. The energy estimate from the spring model confines every active extension to $1/128$ radians, so the branch cut is never reached while bound. Switch only at zero extension. Register levels are assumed energetically degenerate.

The event map is invertible. Reverse the velocities and negate all registers. The reversed meeting sends $-(k+1)$ to $-k$, and the spring law is unchanged under negation. Between meetings the usual Hamiltonian reversal applies. At the instant of a jump, reversal interchanges incoming and outgoing states. Use isolated contacts, count a contact once and process ties together. Exclude edges held identically at coincidence. Between successive changes of the active graph the mechanical trajectories are analytic, with finitely many isolated contacts on compact intervals. For preparation at zero there are at most as many forward graph changes as equipped edges.

Thus on this preparation the forward mechanical trajectories reproduce the earlier latch exactly, including the multiple-join service bound. The register receives no periodic input or global count. The model supplies the local contact rule and an unbounded set of states. It also supplies initial conditions, time and a powered readout. Only the register and spring dynamics have the stated reversal. Power loss, stores, load activation and an arrow of time for the whole system are outside it.

The preparation does not select a unique direction. An integer orbit through zero has nonzero states on *both* sides. For an isolated pair with nonzero relative speed it gives a finite free passage between two stretches of binding. Reversing a late state undoes acquisition. No global attracting set has been proved.

## A sharp bound without assuming a counter

Let $F$ be the same injective update at each local meeting, acting on a set of $M$ states. Let $A$ be any free set. Define $G_N$ as those $x$ in $A$ whose next $N$ iterates are all outside $A$. Then

$$(N+1)|G_N|\le M.$$

Indeed if $F^i x=F^j y$ for $0\le i<j\le N$ and $x,y\in G_N$, cancellation gives $x=F^{j-i}y$, a forbidden return. Equal indices force equal inputs. This packs $N+1$ disjoint copies of the good preparations into the available space.

Addition by one modulo $N+1$, free only at zero, achieves the bound for a single good start. A cycle of length $M$ with free positions $0,N+1,2(N+1),\ldots$ stopping after $\lfloor M/(N+1)\rfloor$ positions achieves the integer maximum for every $M\ge N+1$. Uniformly random initialisation gives probability at most $1/(N+1)$ of starting free and lasting this long. This is an unconditional preparation probability. Conditioning on a free start can give success probability one.

The same disjoint-image proof for an invertible probability-preserving map gives $\mu(G_N)\le1/(N+1)$ and permanent success has measure zero. A circle rotation by an irrational fraction of a turn can avoid exact zero forever starting from zero, but then its free set is a singleton. With a free interval of radius $\delta>0$ turns about zero, choose $L>1/\delta$. Two of the first $L+1$ multiples of the rotation fall in the same one of $L$ equal bins, so a nonzero return occurs within $L$ updates. Continuous precision can hide a resource requirement.

The counting bound covers an autonomous register with a fixed free set. A gate using other mechanical variables, fresh inputs or a changing external programme may store the distinction elsewhere. The bound gives a capacity in bits of $\lceil\log_2(N+1)\rceil$ for one good start. It assigns no energy or erasure cost to those bits.

## Why wraparound matters physically

For two unit inertias meeting with speed gap $0<d\le1/64$ under the earlier energy assumptions, their bound difference obeys $\ddot x=-2x$. It next reaches zero after $\pi/\sqrt2$ with the same absolute speed gap. Starting at the first meeting, a ring of size $M$ returns to zero and releases the spring at

$$t_{\mathrm{release}}=(M-1)\pi/\sqrt2.$$

The next free meeting is $2\pi/d$ later. Halfway through that flight the inputs are opposed. A three-unit interval centred on opposition fits entirely inside the free flight since $\pi/d>3$. On it the relative angle differs from opposition by at most $3d/2$. With $\epsilon=1/128$ the mean of the two reference vectors has norm at most $3d/4\le1.5\epsilon$. Each actual filter differs from its reference by at most $\tau\epsilon$ with $\tau=1/\sqrt8$, as in the earlier convolution bound. Thus useful total power is below $(3\epsilon)^2$. Over three units the deficit exceeds the combined capacity $3(2/9)$. At least one load fails before re-engagement. This conclusion uses the earlier continuous filter history and full service demand, with no reset at release.

For any finite autonomous reversible register starting free, the first return occurs in at most $M$ meetings after the initial state. The ring therefore maximises the guaranteed uninterrupted *binding* interval in this pair model. Time to store failure also includes the subsequent depletion delay.

## Checks and scope

~~~sh
python3 -B check_ray_ratchet.py
file="$PWD/RayRatchet.lean"
(cd ../../lean/mathlib && lake env lean -j1 -DwarningAsError=true "$file")
~~~

Ten Lean results check the packing injection and count, integer and modular registers, reversal identity and the free-flight window. The mechanical and probability-measure arguments are written. Python checks 292,339 permutation, free-set and horizon combinations through six states, plus cyclic examples. The numerical control starts at speeds 1.295 and 1.305 with the same filter preparation across treatments. At step 0.005 first failures occur near 101.18, 103.55, 117.19 and 241.30 for rings of size 1, 2, 8 and 64. The integer trace stays supplied through 500. The analytical bound supplies the all-time claim.
