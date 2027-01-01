# Can two independently wired receivers discover a common phase ladder?

[Lean file](ShearLoop.lean) · [Exact checks](shear_loop.py) · [Earlier contest](SHEAR_RACE.md) · [R1 shear model](https://github.com/todd866/nine-fourths/blob/722da13ac6eb6cf0e12391ff0fb7a421cfb3c145/docs/papers/pulse-r1/PHASE_ROWS.md)

A receiver gets a noisy three-way signal and earns a return by driving a constant load. It can turn itself off, misroute contacts, choose different phases for the two ends of a connection, or read the same wave at irregular times. What gets selected?

* Maximum return forces the correct coarse wiring, gain and matching of phases. There is a strict path from a single reading to full capacity. At three thresholds a change on either bank alone cannot raise the return. A joint change can.
* Among full winners the least shear damping forces equally spaced readings. **This still leaves many different probe rates.** Minimising total rate among ties selects exactly $1:m:m^2$ up to a permutation. The same ladder grows one rung at a time in the prefix contest below.
* The sample capacity $M=m^3$ and matrix side $N$ are independent inputs. At minimum damping the required inverse viscosity scales as $m^4$. The winning address count is $N^3/M$. It scales as $R^{9/4}$ **only on the slice $N\asymp R$** when the damping budget is used at this order.

This is a selection theorem for a specified apparatus. It uses ordinary time, a shared shear, three banks, digit coding, a source of variation and a rule for retaining successful receivers. It does not derive those resources from unforced turbulence. The two banks here mean the row and column sides of the receiver. The environment has three input matrices.

## Where the task comes from

Consider three sets of $N$ sites. On each trial one site per set becomes active, independently and uniformly. They carry independent fair signs $x,y,z$. Every edge between consecutive sets carries a fresh independent fair sign except the three edges joining active sites. These carry $xy,yz,ezx$, where $e$ is an independent sign of mean $0<\gamma\le1$. Call the three arrays $A,B,C$. The receiver gets neither active indices nor an answer key.

Even conditional on the selected indices, **every pair of complete arrays has the independent fair law**. Multiplying a fair edge by the independent twist preserves this. The three active signs jointly have probability $(1+\gamma abc)/8$ for values $a,b,c$. Averaging over the active sites gives the density relative to independent signs

$$1+\frac{\gamma}{N^3}\operatorname{tr}(ABC).$$

Thus a product of one entry from each array has mean $\gamma/N^3$ if it follows a closed triangle and zero otherwise. Every trilinear output $U$ has exactly its independent-input second moment. Flipping every sign in $A$ negates the tilt and leaves $|U|^2$ unchanged. Distinct monomials are orthogonal under the independent law.

This is a real restriction on the environment. Its contact geometry already carries the cyclic relationship. A population can discover which ports realise that relationship. We have supplied the reason that triangles pay.

## Receiver and accounting

Choose any divisor $d$ of $N$, with $b=N/d$, $B=b^3$ coarse addresses and $D=d^3$ fine triples. Suppose $m\ge2$ divides $N$. For each address $q=(I,J,K)$ choose any incoming triple $(U_q,V_q,W_q)$ from $B$ possibilities. For fine triples $r=(i,j,l)$ and $s=(i',j',l')$ the channel is

$$Z_{qrs}=A[Ii,U_qj']\, B[Jj,V_ql']\, C[Kl,W_qi'].$$

Here $Ii$ denotes the single index $dI+i$. Array $B$ is distinguished from the address count by its indices. Outgoing rows distinguish addresses even for a many-to-one incoming map. A channel closes exactly when $r=s$ and the incoming triple is $(J,K,I)$. Let $\rho$ be the fraction of addresses wired this way. Incoming sockets may be relabelled by fixed unknown permutations of the coarse indices.

Allow $1\le H\le M$ readings at distinct arbitrary times $0\le t_1<\cdots<t_H=T$, with positive weights $p_j$ summing to one. A shear of positive integer wave number $k$ provides six unit phases. The row and column banks independently choose three positions in $[0,1]$ and three initial offsets in turns. For row settings $y,\theta$ put

$$F_{jr}=\exp(2\pi i\,r\cdot(\theta+k t_j y)).$$

Use independent settings for $G_{js}$. A zero position allows a constant signal. Let $C_0=F^*\operatorname{diag}(p)G$, choose any real gain $g$ including zero and output $U=g\sum_{qrs}(C_0)_{rs}Z_{qrs}$. This idealises phase normalisation above a fixed amplitude floor. It gives both banks the same reading times.

Reward the reduction in squared load mismatch relative to silence, subtract a per-job overhead $\mu>0$, and divide by occupied addresses. Returns can be negative. Write $X=N^3gC_0$, $a=\gamma\rho$ and $c=N^3\mu$. Then

$$\frac{N^6}{B}\big(1-\mathbb E|1-U|^2-\mu\big)
= W-cD,\qquad W=2a\,\operatorname{Re}\operatorname{tr}X-\|X\|_F^2.$$

Indeed $\mathbb E U=aB\operatorname{tr}X/N^6$ and $\mathbb E|U|^2=B\|X\|_F^2/N^6$. The factor $N^6$ only rescales comparisons at fixed $N$. A physical work interpretation would require a transducer and a full energy account. The score assumes accurate long-run comparisons.

## The maximum and its equality conditions

Assume $0<c<\gamma^2$. For the orthogonal projector $P$ onto the range of $X$ and $r_0=\operatorname{rank}X$,

$$W=a^2r_0-\|X-aP\|_F^2\le\gamma^2\min(D,H).$$

Expand the square using $PX=X$. The upper bound after overhead increases up to $D=M$ and strictly decreases beyond it. It is attained. Take $d=m$, all contacts correct, $g=\gamma/N^3$, $H=M$, uniform weights, $F=G$, zero offsets, positions $(1,1/m,1/m^2)$ and times $t_{j+1}=j/(mk)$ for $0\le j<M$. The digit frequencies give all $M$ Fourier residues once. Therefore every winner satisfies

$$D=H=M,\qquad \rho=1,\qquad X=\gamma I.$$

The zero digit fixes $g$ since $(C_0)_{00}=1$. Each diagonal entry of $C_0$ is now a positive weighted mean of unit numbers equal to one. Every summand is one, so $F=G$ in every slot. The square table $\operatorname{diag}(\sqrt p)F$ has orthonormal columns and thus orthonormal rows, forcing $p_j=1/M$. The receiver outputs $\gamma\operatorname{tr}(ABC)/N^3$ for **all** inputs. Varying $C$ can extract the entries of $AB$. One scalar observation does not deliver the whole matrix.

**Controls.** With $\gamma=0$ the best signal is silence. If $c\ge\gamma^2$ no device has positive net return. The viable range of a fixed $\mu$ therefore shrinks with $N$. If $c=0$ and $2m$ divides $N$, width $2m$ also ties. At the reference positions and times each residue occurs eight times by successive reduction modulo $m$. With gain divided by eight the scaled operator is $\gamma$ times a rank-$M$ projector. Positive overhead is doing real work.

## Which clock is cheapest?

Compare maximum-return designs first by shear damping and then by the sum of the six absolute phase rates. This is a priority order. A finite price subtracted from the original score may move its maximum. The rate charge can model finite bandwidth for tracking phase, but is an additional choice.

For two orthogonal rows a time $\Delta>0$ apart, one of the three sums

$$\sum_{j=0}^{m-1}\exp(2\pi i j k y_i\Delta)$$

must vanish, since the row inner product factors. Thus $m k y_i\Delta$ is a positive integer and $k y_i\Delta$ is not an integer. As $y_i\le1$, every gap is at least $1/(mk)$. In particular $kT\ge L=(m^3-1)/m$. The damping exponent apart from $4\pi^2/R$ is

$$J=k^2(T+T^3/3)=k(kT)+(kT)^3/(3k).$$

For each $k$ the reference schedule attains the lower limit. Strict increase with $kT$ forces $t_1=0$ and every gap minimal. Optimise $kL+L^3/(3k)$ over positive integers by testing the neighbours of $L/\sqrt 3$. It is at least $L^2$ and at $k=m^2$ at most $4m^4/3$. The minimum inverse viscosity required at fixed amplitude floor $0<\delta<1$ is $4\pi^2\min J/\log(1/\delta)$.

At uniform gaps an offset cancels between slots. Lags of $1,m,m^2$ slots need, respectively, a position of $1$, a positive multiple of $1/m$ below one, and a positive multiple of $1/m^2$ that is not a multiple of $1/m$. These must be distinct. The second bank agrees even in position since the difference in each phase increment is an integer of magnitude at most $1/m$. The [earlier residue argument](SHEAR_RACE.md) gives all position triples in units of $1/m^2$ as permutations of

$$(a,mb,m^2),\quad 1\le a<m^2,\quad 1\le b<m,\quad \gcd(a,m)=\gcd(b,m)=1.$$

Here $a,b$ are just integer multipliers. There are $6m\varphi(m)^2$ ordered triples per bank before the final cost comparison. For example $(3,2,4)$ at $m=2$ ties $(1,2,4)$ in both return and damping. Only the smallest positive multipliers minimise total rate. The exact ladder is conditional on this extra preference. Common offsets remain free.

## How to reach it from one reading

**Learning the wiring.** With the hardware fixed and $\operatorname{Re}\operatorname{tr}X>0$, repairing a single coarse address improves the scaled score by $2\gamma\operatorname{Re}\operatorname{tr}X/B$. Even a single reading with all positions and offsets zero and positive gain works. Starting with every address wrong, propose a uniformly random address and uniformly random replacement triple. Retain strict improvements. With $s$ errors the success probability is $s/B^2$, so the expected number of proposals is $B^2\sum_{s=1}^B 1/s$. This permits changing a whole triple. If two sockets are wrong at one address, changing only one of them cannot strictly improve the score there.

**Growing the clock.** Fix $d=m$, correct wiring and $k$. Start at time zero with zero offsets, uniform weights and one reading. Hold these conventions fixed, allowing both sets of positions to change independently. At each stage offer one extra reading at any new positive time and reoptimise the gain. Keep existing times. Compare as above. For any $1\le h\le M$ readings the upper bound is $W\le\gamma^2h$. The following table gives every least-rate choice among the shortest maximisers, up to matching permutations of the two banks.

| Readings $h$ | Positions on each bank | Scaled gain $N^3g$ |
| --- | --- | --- |
| 1 | $(0,0,0)$ | $\gamma/D$ |
| 2 through $m$ | $(1,0,0)$ | $\gamma h/D$ |
| $m+1$ through $m^2$ | $(1,1/m,0)$ | $\gamma h/D$ |
| $m^2+1$ through $m^3$ | $(1,1/m,1/m^2)$ | $\gamma h/D$ |

To see sufficiency, use the first $h$ times $j/(mk)$ starting at $j=0$. Every positive slot lag below $h$ is killed by one of the active digit sums, according to how many times $m$ divides it. The rows are orthogonal with squared norm $D$. Hence $F^*F/D$ is a rank-$h$ projector and $X=\gamma F^*F/D$. Each extension increases the scaled score by exactly $\gamma^2$ at fixed overhead.

For necessity, equality implies $X=\gamma P$ with rank $h$. Write $X=\lambda F^*G$, where $\lambda=N^3g/h\ne0$. From $X^2=\gamma X$, cancel the injective $F^*$ on the left and surjective $G$ on the right to get $GF^*=(\gamma/\lambda)I_h$. Both first rows are ones, so the scalar is $D$. Equality in every diagonal inner product forces identical rows across banks. The gap argument now forces the shortest schedule. Each newly available lag $1,m,m^2$ forces one more distinct rate. Their separate lower bounds are simultaneously attainable, and the unused positions minimise cost at zero. This proves the table even when all earlier positions may be revised.

**The coordination barrier.** At $h=1,m,m^2$ one bank frozen at its selected positions has at most $h$ distinct columns for any future times. Even changing every setting on the other bank cannot increase joint rank above $h$. No such mutation improves the return. Opening one new rate on both banks does. This is a strict improvement path for a population that can propose joint changes. It is not a claim about the probability of assembling the apparatus. Some early scores can be negative. With $c<\gamma^2/D$ all these correctly routed stages are profitable. On a finite menu including the displayed choices, repeated proposals with positive probability bounded below for every choice find a stage maximum almost surely if the stage is held open. Exact continuous optima need not be hit by random draws.

## Where the two exponents still separate

The contest selects $d=m$ because it has $M=m^3$ readings available. The least damping calculation gives $R_{\min}\asymp m^4$. At that scale, if $N\asymp R_{\min}^{\alpha}$ with $m$ dividing $N$, the number of addresses is

$$B=N^3/m^3\asymp R_{\min}^{3\alpha-3/4}.$$

For $N=m^2$ it has exponent **$3/4$** in inverse viscosity, or **$3/2$ in matrix side**. For $N=m^4$ both are $9/4$. This distinction matters when changing the side. At the optimum $k\asymp m^2$ and $T$ is of order one, so the carrier length is of order $R_{\min}^{-1/2}$ in unit shear. This differs from the Kolmogorov cutoff $R^{-3/4}$.

No step charges for every scalar product, generates the whole receiver from a fluid, explains why the side should saturate a record, or derives the matrix multiplication exponent. The [R1 discussion of sharing between readings](https://github.com/todd866/nine-fourths/blob/722da13ac6eb6cf0e12391ff0fb7a421cfb3c145/docs/papers/pulse-r1/PHASE_ROWS.md#how-much-must-the-readings-share) still applies.

## Verification scope

Run the [reproduction commands](README.md#reproduce-the-results). The standard-library program enumerates 4,096 sign inputs for three twist means, all 64 by 64 second moments, 15,625 pairs of phase settings at width two and 1,421,875 single-insertion trials on a half-gap grid. The insertion test uses the exact row equality criterion, with all previous times retained. It tries every pair of rate triples on the width-two grid. Separate integer lag checks at widths two through six count 12, 72, 96, 480 and 144 full tables respectively before the rate preference. The zero-overhead ties are tested at even widths two through eight.

The 20 Lean theorems check the odd-tilt and mean calculations under the supplied sign and moment hypotheses, the projector identity and equality case under projector and rank bounds, phase matching, spacing and cost inequalities, the frozen-bank bound, prefix score and scalar comparisons. The law of the contact process, the rank hypotheses, rectangular cancellation, shear physics, search and links between these steps are written arguments. No upstream claim about a singularity or arithmetic complexity is needed.
