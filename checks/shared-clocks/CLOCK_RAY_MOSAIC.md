# Can a noisy collective phase spread from one founder?

[Local replacement](CLOCK_RAY_LOCALITY.md) · [Quartet](CLOCK_RAY_QUARTET.md) · [Lean](RayMosaic.lean) · [Checks](check_ray_mosaic.py) · [Index](README.md)

A population can agree on one relation and still have eight microscopic configurations per site. On the ring below, a fixed positive chance of takeover without a single write error costs logarithmically many fresh biased bits per launch under a specified reversible encoding. This stringent event charges even harmless errors.

## What survives copying?

Use four phase offsets of zero or half a turn in frames following the individual rhythms. Their parity is the signed phase sum modulo one turn in half-turn units. Speeds $(1,4,2,3)$ preserve that sum since $1+4=2+3$. All four speeds differ. For a uniform quartet of given parity, any three offsets are independent fair bits, whatever the parity.

Let $s,t$ be source and target parity. A carrier starts at bit $e$. The matched ports of the quartet model accumulate $h=e\oplus s\oplus t$. Toggle the first target offset by $h$. Its parity becomes $s\oplus e$. A separate circuit gives the same receiver update with a different outgoing carrier. Add source parity into the carrier, swap carrier with the target parity register, then add source parity into the outgoing carrier. The parity register is made by XORing the last three target bits into the first, and undone after the swap. Thus

$$(t,e)\mapsto(s\oplus e,s\oplus t).$$

This is its own inverse at fixed source. The other three target bits never change. This circuit assumes access to the phase offsets and a repeatable source. The single-pass port rule alone would leave $h$ in the carrier. With independent uniform free bits initially and trials blind to them, conditioning on any realised type history still leaves $3N$ independent bits. The circuit works for any parity order by the same change of variables.

### A continuous distinction

For an even number $q$ of phases take a vector $v$ of equal numbers of positive and negative unit signs. Let $v\cdot\omega=0$ and let a sender maintain phase sum $\sigma$ modulo $2\pi$. Consider the **additional** receiver law for $\kappa>0$

$$\dot\theta=\omega-\frac{\kappa}{q}v\sin\delta,\qquad \delta=v\cdot\theta-\sigma.$$

Then $\dot\delta=-\kappa\sin\delta$, so $\tan(\delta(t)/2)=e^{-\kappa t}\tan(\delta(0)/2)$ away from the antipodal equilibrium. The attracting set is a $(q-1)$-torus since a single angle is fixed by the others. On it every oscillator keeps its own speed. Detuning $v\cdot\omega=\Delta$ gives a stable offset for $|\Delta|<\kappa$ and phase slips for $|\Delta|>\kappa$. Equal frequencies also work. Diversity is permitted and its selective advantage remains open.

The sender specifies one constraint. The receiver already has the transverse correction law and its own motion along the torus. Copying the law itself would be stronger. This continuous example contracts phase volume near lock and supplies no conservative physical implementation. The discrete noisy contest below uses the circuit alone.

## Fresh biased tape

Each launch receives an independent odd block of $m$ bits with independent one probability $1/4$. Expose strict majority $e$ and keep the $m-1$ differences from the first bit. Prepend zero to those differences. Their majority XOR $e$ recovers the first bit and hence the whole block. After the write, keep the outgoing carrier and differences. Inverting the circuit recovers the initial majority and old target. Reversibility here concerns this gate. The sampled decisions would also need records to reverse the entire history. Fresh bias is a resource. No heat cost is inferred.

Every permutation of the block exposing one bit places exactly half the input words on its error side. The least probable half have more ones than zeros. Majority therefore minimises error in this class. For $J$ the number of ones,

$$\epsilon_m=\Pr(J>m/2),\qquad
\frac{(\sqrt3/2)^m}{\sqrt3(m+1)}\le\epsilon_m\le(\sqrt3/2)^m.$$

The first majority term gives the lower bound since its central binomial coefficient is at least $2^m/(m+1)$. The upper bound follows by averaging $3^{J-m/2}$.

## A clean takeover

Start with one type 1 on an occupied ring of $N\ge4$ sites. Type 1 activates the same fixed connector everywhere. Type 0 leaves it off. Each update picks a uniform source of type $X$, then independently chooses a uniform neighbour for service and one for writing. Fresh service success $Y$ has probability $P\ge1/4$ when both participants are equipped and $U\le1/10$ otherwise, using the deadline in Local replacement. Launch with probability $(1+Y-X/16)/2$. Even equal types consume a block on launch. Stop on extinction, complete takeover or the first erroneous write. Errors after takeover can undo agreement in the unstopped model.

In the faithful comparison the chance of takeover exceeds $1/96$ by Local replacement. Until absorption the ones form an interval of size $k$. Growth and shrinkage probabilities are $a_k/(2N)$ and $b/(2N)$ where

$$b=1+U,\qquad a_1=b-1/16,\qquad a_{k\ge2}=b-1/16+(P-U)/2.$$

Put $V(0)=0$ and $V(k)=k-1/8$ otherwise. Its expected gain before absorption is at least $1/(160N)$ since both $a_1-7b/8$ and $a_{k\ge2}-b$ are at least $1/80$. Telescope to the earlier of absorption and a fixed update limit, then let the limit increase. Since $V\le N$, expected faithful duration is at most $160N^2$ updates including holds. Coupling to this path until first error and taking a union bound gives clean success exceeding $1/192$ if $\epsilon_m\le1/(30720N^2)$. Expected consumption until stopping is at most $160N^2m$ bits. Sufficient odd lengths for 10, 1,000 and 1,000,000 sites are 87, 149 and 243.

Conversely, before stopping only two directed edges grow the interval, giving probability at most $1/N$ per update. Equal types meet with probability $(N-2)/N$ and launch with probability at least $15/32$. Error probability is therefore at least $\epsilon_m/8$. Even allowing shrinkage, the chance of growth before error or extinction is at most $1/(1+N\epsilon_m/8)$. Indeed the per-step growth hazard is at most that fraction of the combined growth and error hazard. Sum over surviving paths until the first such event. Restart after each growth. At least $N-1$ growth events are needed, so

$$\Pr(\text{clean takeover})\le(1+N\epsilon_m/8)^{-(N-1)}.$$

Bernoulli's inequality now requires $\epsilon_m=O(N^{-2})$ for success bounded away from zero. Combining the two tape bounds gives minimum odd length $(2/\log(2/\sqrt3)+o(1))\log N$ for success at least $1/192$ in this fixed independent block scheme. Adaptive writes, shared noise, recovery after errors and the evolution of the gate are open.

## Verification

~~~sh
python3 -B check_ray_mosaic.py
file="$PWD/RayMosaic.lean"
(cd ../../lean/mathlib && lake env lean -j1 -DwarningAsError=true "$file")
~~~

Ten Lean lemmas check Boolean identities and scalar steps in the drift, duration and hazard bounds. Python checks parity orders 2 through 7, odd blocks through 11, the sufficient lengths and 81 exact stopped chains by solving the boundary recurrence with error as a killing probability. The continuous dynamics, compression proof, stochastic argument and asymptotics are written mathematics.
