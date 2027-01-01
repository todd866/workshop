# Can local contacts find the timing signal without a wired sensor?

[Lean certificate](ShearPair.lean) · [Reproduction code](shear_pair.py) · [Two-stroke competition](SHEAR_BID.md) · [Transport equation](SHEAR_TRIM.md)

A pair of contacts can discover where to measure a moving fluid. Initially both leads are detached. The first lead can land anywhere. The second can attach only beside the first, where their readings are identical. Each can then move by one site around the ring. The population earns work from the load. No reward checks where the contacts are, the sign of an error, or whether a cycle is complete.

**The same successful arrangement can be accessible or almost unreachable.** In a 120-founder example, charging a small recurring fee for each attached lead hardly changes the equilibrium probability of the best connection. It changes the time taken to assemble it by more than six orders of magnitude.

| Fee per lead per encounter | Mean proposals from empty to best | Stationary share of best |
|---|---:|---:|
| Zero | 2,281 | 98.525% |
| 0.01 of the work scale | 10.45 billion | 98.515% |

These are finite-chain calculations for the limiting work law with $R=1000$, defined below. Proposals are separated by fixation or extinction. They are neither births nor seconds. Both rows also charge for actuation. Directly introducing the finished pair would be advantageous in both rows.

The model replaces a prescribed spatial average with two selected point contacts. The differential actuator, six possible mounting sites, a distribution of errors, the closure rule and the population process are supplied. Nothing here constructs the actuator from an unstructured medium or derives physical time.

## What is allowed to change

Each of two labelled leads is detached or on one of six equally spaced sites. There are 49 ordered states. The drag maximum is at angle zero. Label the nearest site 0 for analysis and write the angles as $\alpha_j=\phi+j\pi/3$ with $|\phi|\le\pi/12$. This allows a 15-degree offset on either side. It excludes nearly tied nearest sites. The mutations do not consult the drag maximum.

1. From empty, attach either lead at any site. A lone lead may detach.
2. Attach a second lead at the same site as the first. Either lead in a coincident pair may detach. Separated leads must meet again to detach.
3. Each attached lead may move one step in either direction, independently of the other lead.

Each available move has proposal probability $1/12$. Unused probability holds. This symmetric graph has 108 undirected edges, consisting of 84 moves, 12 first attachments and 12 second attachments. The four possible directions of movement of a separated pair are all equally likely.

## The fluid provides a local signal

Take the two full, independently prepared strokes of [the work contest](SHEAR_BID.md). The first lasts $L=n+x$, with $n$ a large integer, $\theta=2\pi x$, symmetric $|x|\le1/4$ and $\mu=\mathbb E\sin^2\theta>0$. The diffusivity is of order $n^{-4}$. The contrast is $0<\gamma<1$. Denote the terminal velocity at site $j$ by $r_j$.

For attached leads $(i,j)$ let the fractional command be

$$d_{ij}=\frac{a\,\mathrm e}{2\gamma}(r_i-r_j),\qquad a=1/16.$$

Open leads give zero. Two founders with commands $d$ and $d'$ share the second duration $L'=L(1+(d+d')/2)$. Each receives $Y(L)+Y(L')$ and pays $\beta d^2$ for its own command plus a fee per attached lead. The velocity difference rejects a uniform background. Taking the sum and difference divided by $\sqrt2$ is an invertible, norm-preserving mixing of two ideal readings. Retaining only the difference, paying the load and copying a winner have no closed reversible implementation here.

Put $e_j=(\cos\alpha_j,\sin\alpha_j)$, $v=(e_i-e_j)/2$ for a connected pair, $v=0$ otherwise, and $h=(\sin\theta,1-\cos\theta)$. The [terminal profile](SHEAR_TRIM.md#a-signed-signal-in-the-fixed-frame) is

$$r_j=\mathrm e^{-1}\exp[-\gamma(e_j\cdot h)/(2\pi L)]+O(n^{-4}).$$

Consequently $2\pi Ld=-a\,v\cdot h+O(\theta^2/n+n^{-3})$. Keeping the factor $\theta^2$ matters for repeated use. Two contacts suffice even though their difference generally mixes both components of the first harmonic.

Normalise by $B_n=\mathrm e^{-2}\gamma^2\mu/(2\pi^2n^2)$ and subtract the common uncorrected return. By [the energy expansion](SHEAR_BID.md#from-velocity-to-a-selection-coefficient), the shared surplus for founders $v,w$ and the private actuation cost converge uniformly to

$$
W((v+w)/2),\quad W(z)=\frac{\mathbb E[\cos(\theta-a z\cdot h)-\cos\theta]}{\mu},
\qquad C(v)=c a^2\frac{\mathbb E[(v\cdot h)^2]}{\mu},
\quad c=\frac{\beta}{2\mathrm e^{-2}\gamma^2}\in[1/4,3/10].
$$

The normalised per-lead fee is $f$, so each attached lead costs $B_n f$ in work units. A fixed absolute fee would eventually exceed this scale as periods grow.

## Why local movement finds the pair

As in [the earlier contest](SHEAR_BID.md#can-response-invade-despite-the-private-cost), each of $M\ge12$ founders is scored against a uniformly chosen different partner in expectation. Reproduction is proportional to the exponential of $\lambda>0$ times the original expected score. A uniform founder is replaced. One adjacent mutant fixes or dies out before the next proposal.

The limiting work has gradient $(a,0)$ at zero. Symmetry makes $\mathbb E[hh^\top]/\mu$ diagonal, with entries 1 and at most 1 because $|1-\cos\theta|\le|\sin\theta|$ here. The Hessian of $W$ therefore has operator norm at most $a^2$. The cost lies between zero and $3/2560$.

On an edge moving the first lead closer to 0 or the second closer to 3, the change $\Delta v$ has length $1/2$ and first component at least $\sin(\pi/12)/2>1/8$. This follows by subtracting the endpoint cosines on a 60-degree arc. Every move of a fully attached pair is either such a move or its reverse. With either partner fixed, the shared surplus increases by at least

$$a\Delta v_1/2-a^2\|\Delta v\|/2\ge 3a/64.$$

At the first and last mutant counts the shared increments are multiplied by $(M-2)/(M-1)\ge10/11$. Subtracting the largest possible private cost increase still leaves $1/800$ in the limit. The difference is affine in mutant count. Thus for all sufficiently large $n$ the actual normalised advantage is at least $1/1000$ at every intermediate count, uniformly in $M$. Fees cancel on movement. This identifies the unique best attached pair as $(0,3)$.

In that pair $v=(\cos\phi,\sin\phi)$. Its homogeneous surplus before lead fees is at least $0.9a-a^2/2-3/2560>1/20$ in the limit. In a mixed encounter with a silent founder the active founder pays more. Yet installing a finished pair directly into a silent population would be favoured even at $f=0.01$. Either half of the full response improves shared work by at least $(0.9-a)a/2=67/2560$. After the partner factor, actuation and two fees, more than $1/500$ remains in the limit. The mutation graph disallows that shortcut.

## Reaching the best pair from empty

With no lead fee, all attachment and detachment moves are neutral. The mean time to the first double attachment is exactly $14M$ proposals. The rest of the search admits a uniform bound.

Let $H$ be the integer table in [the Lean certificate](ShearPair.lean). It is zero at the target and 21864 at empty. For every other state $i$, Lean checks

$$\sum_{j\sim i}(H(i)-H(j))=1128.$$

It also checks reciprocity, the degree bound and the sign of every change in $H$ along double-contact movements. Thus the neutral expected hitting time is $MH/1128$. For every decrease of $H$ on an active movement edge, fixation is at least $1/M$ by the [birth-death formula](SHEAR_SEED.md#a-finite-contest-with-no-preferred-sign). For increases it is at most $1/M$. All other transitions keep neutral fixation. Proposal probability is $1/12$ per edge. The conditional expected decrease of $MH/1128$ before arrival is therefore at least one. Stop at arrival, sum through any finite horizon and take the increasing limit of the truncated mean. From empty this proves

$$\boxed{\mathbb E T_{\rm best}\le(10932/47)M.}$$

The bound is independent of selection strength, for sufficiently large $n$. The certificate is checked state by state in Lean. Applying it to random paths is a written argument.

### Paying for the contacts before they work

For $f>0$, put $s=\lambda B_n$ and $R=sM$. An additional silent lead costs exactly $f$ in normalised units at every mutant count. The forward fixation probability and the ratio of reverse to forward fixation probabilities are

$$r=\left(\sum_{k=0}^{M-1}e^{ksf}\right)^{-1},\qquad y=e^{(M-1)sf}.$$

Let $A$ and $B$ be mean waiting times for a double attachment from empty and single, respectively. From empty all 12 proposals attach. From a single there is one proposal to detach, one to attach and all other choices retain the single count. The first-step equations give $r(A-B)=1$ and $rB+yr(B-A)=12$. Consequently

$$\boxed{\mathbb E T_{\rm best}\ge A=(13+y)/r\ge e^{2(M-1)sf}.}$$

This bound concerns reaching any double attachment. The first pair still has zero signal. The two steps depend on the rule requiring the leads to meet for attachment and detachment. If a second lead could attach anywhere, the first silent cost alone would still give a lower bound $1/r$, while the two-step formula would no longer follow.

### Why the population eventually favours the pair

The exact resident stationary weights are proportional to $\exp(s V)$ where $V=(M-2)W_n(v)/2-(M-1)(C_n(v)+kf)$, $k$ is the number of attached leads and the subscript denotes the exact normalised homogeneous work and actuation cost. This follows by summing score differences over mutant counts on each symmetric edge as in [the previous calculation](SHEAR_BID.md#when-selection-beats-drift).

Every other attached pair has a path of improving movements to the winner. Each movement increases $V$ by at least $(M-1)/1000$. For $0\le f\le0.01$ the winner also exceeds empty by at least $M/1000$ in the limiting work law, using the homogeneous margin and $M\ge12$. A single attachment has potential at most zero. Allowing for the uniform work approximation, the winner's gap over all alternatives is at least $M/2000$ for sufficiently large $n$. Its stationary probability is at least $1/(1+48e^{-R/2000})$. Thus strong selection can simultaneously make the eventual winner nearly certain and delay its discovery exponentially.

## Does the selected pair actually correct timing?

For nonzero $|\theta|\le\pi/2$, the ratio $(1-\cos\theta)/\sin\theta$ lies in $[-1,1]$. At the winning pair the coefficient multiplying $\sin\theta$ in $v\cdot h$ therefore lies between $\cos\phi-|\sin\phi|\ge0.7$ and $\cos\phi+|\sin\phi|\le1.25$. Since $\sin\theta/\theta\in[3/5,1]$, the ideal update contracts the absolute error by a factor at most $39/40$.

In repeated use by identical winners the $O(\theta^2/n)$ remainder is at most $|\theta|/80$ for large $n$. This gives a factor $79/80$ plus an additive $O(n^{-3})$ from diffusion. An additional raw differential error of order $n^{-5/2}$ gives total additive error of order $n^{-3/2}$ after the duration gain. The band stays invariant for large $n$. Geometric summation gives error $O(n^{-3/2})$ after $O(\log n)$ fresh strokes. This is a deployment calculation. Selection used only the first two strokes.

## Reproduction and limits

Run `python3 -B shear_pair.py` and follow the [pinned Lean instructions](README.md#reproduce-the-results). The 25 Lean declarations check the finite graph, potential table and scalar steps including both waiting-time identities. The continuous transport, selection, and probability arguments are written mathematics.

Python independently solves the neutral hitting system over exact fractions. It then checks 300 combinations of grid tilt, transport model, founder count, selection pressure and fee. The displayed example uses $M=120$, $\phi=10^\circ$, $\theta$ uniform on $\{\pm\pi/4,\pm\pi/2\}$ and $c=0.266$. The script computes the limiting scores and two finite zero-diffusion controls at $n=32,128$ with contrast 0.5, using nine terms of the spatial exponential average. The latter controls do not simulate positive viscosity. For the expensive searches at $M=120$, $R\ge500$, the linear solve is repeated with 60-digit decimal arithmetic on the same floating-point transition probabilities. Values are numerical estimates, not certified enclosures.

The selected quantity is the placement and polarity of a local measurement. The two leads can share a point and the signal is available only when both are present. Choosing that architecture, establishing synchrony between independent long circuits, and building a controller that pays for its own precision remain separate questions.
