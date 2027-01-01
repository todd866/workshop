# When does inherited diversity pay for a pulse?

[Phase transfer](CLOCK_RAY_COPY.md) · [Receiver memory](CLOCK_RAY_GERM.md) · [Lean](RaySpectrum.lean) · [Exact checks](check_ray_spectrum.py) · [Index](README.md)

Two populations have the same statistics at **every set of up to three inherited bits**, the same distribution of each individual output speed and the same mean available energy for each pair. Give a randomly chosen pair one chance to pay for a pulse from relative motion. One population succeeds every time. The other fails four times in 120.

The resource rule selects a specific organisation. The winners use every four-bit neighbourhood once. This is a [binary de Bruijn cycle of order four](https://cpm.cs.helsinki.fi/cpm14/21_lyndon.pdf#page=24). We supply a four-input coupling and a differential load. Neither the cost nor the contest ever counts distinct patterns.

## What changes from the previous receiver?

In [RayGerm](CLOCK_RAY_GERM.md) add any function of time to all four phases at index $i$. This preserves $p_i-q_i$, $u_i-v_i$ and $p_i+q_i-u_i-v_i$. It therefore preserves all the collective angles $z$, the local settings $m$, the two arms of the original load and the earnings at a fixed history of choices. At a change of site the absolute phases can change the contact error, but the uniform transfer bounds still apply. These 16 directions were invisible to the old collector. That collector alone cannot prefer one set of such rates on the basis of its settled powers.

Here we replace the collector. Use one exposure per site, with a fresh supply and one potential successor. Keep the 64 oscillators, their phase interactions, and the amplitude-32 transfer of a 16-bit pattern. The extra receiver settings may stay fixed. Start after recovery with $z_i=\pi b_i+e_i$, $|e_i|\le1/4$, $b_i\in\{0,1\}$. This bound persists until the next pulse by [RayCopy](CLOCK_RAY_COPY.md). Index the 16 collective angles cyclically.

The unit vector with entries $1/2$ at the four phases of a block and zero elsewhere is a shaft direction. The 16 such vectors are orthonormal. Both restoring forces are orthogonal to them. Assume zero background speed in these directions relative to a common rotation. Loading them changes the individual motions but leaves the collective dynamics alone. Other tangent rates can differ. The drive and load equations below concern only these shafts in that frame.

## A finite drive and a spring

Sample the collective angles once at loading. The same four-arm mixer at each index supplies the initial shaft rate

$$v_i=-\sum_{r=0}^3 2^r\cos z_{i+r}.$$

A possible ideal energy account uses four inputs per shaft at speed $\sqrt{85}$, each of inertia $I$. Rotate each into cosine and sine components, then take the unit projection $-(1,2,4,8)/\sqrt{85}$ of the four cosine components. An orthogonal completion retains the other components. Each input has its own supply, even when two arms use the same controlling angle. This allocates $170I$ per shaft and $2720I$ in total. The unused outputs are unavailable to the load. We assume lossless controlled routing with no back reaction on the controls. This large allocation is an explicit cost. The construction makes no claim of efficiency.

Choose a uniform unordered pair of distinct shafts after loading. Connect them by an initially relaxed torsional spring, in unwrapped angle coordinates. For rates $x,y$ and spring stiffness $K>0$, the relative displacement obeys $q''=-(2K/I)q$ with $q(0)=0$ and $q'(0)=x-y$. The mean speed is constant. With $\Omega=\sqrt{2K/I}$ the spring stores

$$U(t)=\frac I4(x-y)^2\sin^2(\Omega t).$$

The two kinetic energies plus $U$ equal the original kinetic energy. The spring motion up to capture is reversible. Allow at least a quarter period and capture at the first crossing of $B=67584$ (including equality). This funds the earlier 65536 pulse plus 2048 overhead under ideal conversion. Choose $I=4B$ in the specified speed units. Thus the event occurs exactly when $|x-y|\ge1$. No source specifies the crossing time. A latch, phase recovery, available waiting time, phase-dependent loading and compatible recipient ports are supplied. No energy from the former collector is counted.

## Selection of an entire cycle

Write $w_i=\sum_{r=0}^3 2^r b_{i+r}$. Because $1-\cos e\le e^2/2$, each initial speed is within $15/32$ of $2w_i-15$. Equal words give speed gaps at most $15/16$. Unequal words give gaps at least $17/16$. The result holds throughout the open threshold range $(15/16,17/16)$ and allows additional speed errors strictly below $1/32$ per shaft at threshold one. More generally any mixer giving 16 separated output intervals with within-interval diameters below threshold and between-interval gaps above threshold gives the same result.

For word multiplicities $n_j$, the probability of a pulse is therefore

$$W(b)=1-\frac{1}{120}\sum_{j=0}^{15}\binom{n_j}{2}.$$

Full coverage requires an injection of the 16 positions into 16 words, hence a bijection. A winning example appears below. There are 256 winners among the 65,536 labelled rings, or 16 up to rotation. The same injection argument applies with $2^k$ positions, $k$-bit windows and separated outputs. It does not establish how that architecture arose.

| Preparation | Pulse probability |
|---|---:|
| All shafts co-rotating | 0 |
| Independent fair inherited bits, averaged over starts | 15/16 |
| Two repeats of an order-three cycle | 14/15 |
| Any order-four winner | 1 |

The independent comparison uses the same recovery and coupling hardware. It tests unorganised inherited labels, not a system without interactions. In the repeated order-three example eight different windows occur twice each and the other eight are absent. A controller allowed to choose its own pair could succeed with only two distinct speeds. A common-mode load could favour co-rotation. And one fundamental frequency suffices for all the ideal integer speeds. Selection for distinct speeds here gives no lower bound on rational rank.

## Where the populations differ

Use the following binary strings, starting at the rightmost bit and moving left with wraparound. For each population choose a uniform rotation and independently flip all bits with probability one half.

| Quantity | A | B |
|---|---:|---:|
| Representative | `1111010011000010` | `0000011010110111` |
| Ideal squared speed sum | 1360 | 1360 |
| Ideal speed sum | 0 | 0 |
| Probability of even parity at positions 0,1,2,4 | 6/16 | 10/16 |
| Failing pairs in each ring | 0 | 4 |
| Probability of transmission | 1 | 29/30 |

In both strings the counts of pairs of ones at offsets zero through eight are $(8,4,4,4,3,4,3,4,4)$. Reverse offsets give the rest. Uniform rotation therefore makes every pair law agree. In spin coordinates $s_i=2b_i-1$ the global flip kills every odd moment. Expanding the three indicator factors $(1+a_i s_i)/2$ for signs $a_i$ leaves just the constant and pair terms after averaging. Thus every triple agrees. In fact each consecutive four-bit window separately has uniform law in both ensembles, as the histogram check including complements shows. A nonconsecutive four-bit parity distinguishes them.

At zero phase error each individual speed consequently has the same law. The expected squared speed difference at *each fixed pair* also agrees, since it is quadratic in the spins. Even before averaging rotations the mean over unordered pairs agrees by $\sum_{i<j}(v_i-v_j)^2=16\sum_i v_i^2-(\sum_i v_i)^2$. The threshold distinguishes how energy is distributed across encounters. These energy equalities use ideal speeds. The success probabilities survive the stated errors.

With faithful inheritance, independent uniform pairs at fresh sites and initial fractions $p,1-p$, the share of A among successful transfers is $p/(p+(1-p)29/30)>p$ for $0<p<1$. After $L$ stages the odds are multiplied by $(30/29)^L$. This describes the distribution conditional on continued transmission. With a single successor per parent it gives no absolute population growth.

## Can small changes reach a winner?

Use the number of failed pairs as cost. The following are statements about the graph of **possible** single-bit changes of the inherited label. The contact mechanism itself makes no mutations.

* 57,664 starting rings have a strictly improving path to a winner, including the empty path.
* Allowing neutral steps raises that to 64,128. The remaining 1,408 require a setback.
* For each start minimise the largest cost along a path to any winner, then subtract its starting cost. This extra cost is zero for 64,288 starts, one for 992, and two for 256. A path can initially improve and later get worse without ever exceeding its starting cost. This explains the different zero counts.

The check searches backward from all winners. For the last calculation it visits the lowest current maximum first, extending to a neighbour by taking the larger of that maximum and the neighbour's cost. The first visit is optimal because extending a path cannot reduce its maximum. Reachability alone gives neither a discovery time nor the probability that a population will take such a path.

## Reproduction and scope

From this directory, using Python 3.10+ and the Workshop Lean 4.36.0 environment, run

~~~sh
python3 -B check_ray_spectrum.py
file="$PWD/RaySpectrum.lean"
(cd ../../lean/mathlib && lake env lean -j1 -DwarningAsError=true "$file")
~~~

Lean checks 15 results including the scalar energy identities, error propagation, threshold, injection equivalence, response inequality and finite witness counts. The Python check independently counts all 7,864,320 ring and pair combinations, compares 696 subsets of up to three bits, and searches the mutation graph. The spring solution, ensemble argument, hardware assumptions and application of the prior transfer bounds are written reasoning. The model assumes elapsed time and dissipative phase recovery. A reversible spring and an externally supplied capture mechanism do not explain the origin of irreversible records.
