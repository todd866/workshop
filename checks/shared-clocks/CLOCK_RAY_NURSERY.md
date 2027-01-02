# Can a shared rhythm outlast an unlimited sequence of imperfect handoffs?

[Stable regions](CLOCK_RAY_ISLAND.md) · [Lean](RayNursery.lean) · [Finite checks](check_ray_nursery.py) · [Index](README.md)

In this model one line of transmission eventually leaves the certified rhythm region with probability one. Give each active site **two** fresh contacts and the chance of a lineage staying inside forever is at least **2/7**, averaged over a uniform founder in one region. The handoff retains the receiver's own initial variation. No contact needs to reproduce the transmitter's exact phase state.

## What moves

Use the four RayIsland centres given by consecutive pairs of $-44,-16,16,44$ in cyclic order. A source at $c+x$ has deviation $Q(x)<10$ where $Q(u,v)=u^2+v^2-7uv/4$. Every fresh site has an independent state $z$ uniform in the same ellipse about zero. Free motion rotates those deviations in the quadratic norm. A fresh site stays near zero before contact.

At contact apply the modular shear

$$(p,z)\longmapsto(p,p+z\bmod 105).$$

The source stays unchanged. Subtracting it recovers the old receiver exactly. This is an invertible area-preserving translation on each receiver torus. It assumes access to both phase coordinates, a coupling and prepared sites. It need not conserve mechanical energy. A fully uniform receiver on the entire torus would remain uniform and independent of the source under this rule.

The child is certified if $Q(x+z)<10$. Then it starts in the same phase of the four-step record and keeps that record forever under the isolated map. The sum cannot wrap into a different copy of the target ellipse since each component of each deviation has magnitude below 7. Noncentral children are aperiodic almost surely. We count only paths certified at every link. A failed certificate does not establish loss of the actual rhythm.

Each site has one or two outgoing contacts on a tree of fresh sites. No success test is needed in the shear. Failed branches can keep moving but are excluded from the event being bounded. Contacts may be separated by arbitrary numbers of free steps fixed independently of fresh states. Depth counts handoffs. Reading this as simultaneous agreement thereafter requires matched crossing rates or a shared crossing sequence. Producing those rates is a separate problem.

## One line eventually fails

Transform the ellipse linearly to the unit disk $D$ by completing the square and scaling. Free steps become orthogonal. In these coordinates the receiver adds a uniform disk increment. In the frame of the current displacement, a disk of radius $1/4$ centred at distance $3/4$ along the outward direction gives projection greater than $1/2$ almost surely. This has probability $1/16$. Two such steps in succession force exit, even with intervening rotations. Survival for $2n$ links is at most $(255/256)^n$.

## Why two contacts suffice

Write $\mu$ for uniform probability on $D$. The one-contact operator is

$$Kf(x)=\int_D {\bf1}_{|y-x|<1} f(y)\,d\mu(y).$$

Let $f_n(x)$ be the chance of a certified path of length $n$ from $x$. Starting with $f_0=1$, independence of fresh subtrees gives

$$f_{n+1}=1-(1-Kf_n)^2.$$

These functions are radial, so parent rotations before either contact do not affect the recursion. The functions decrease with depth. Offspring success depends on the inherited deviation. Near the boundary even the expected number of certified children is below one, since the disk overlap fraction there tends to $2/3-\sqrt3/(2\pi)<1/2$.

The mean single-contact chance is

$$a=\int_D K1\,d\mu=1-\frac{3\sqrt3}{4\pi}>\frac7{12}.$$

Indeed at radius $r$ the overlap area is $L(r)=2\arccos(r/2)-r\sqrt{4-r^2}/2$. Integrate $2rL(r)/\pi$ from zero to one by parts using $L'(r)=-\sqrt{4-r^2}$ and $r=2\sin t$. The strict comparison uses $\pi>78/25$.

Here the symmetry of the contact matters. Put $M_j=\int_D K^j1\,d\mu$. Since the kernel is symmetric, $M_{2j}=\int_D(K^j1)^2\,d\mu\ge M_j^2$. Hence $M_j\ge a^j$ for powers of two. Simply treating the mean number of children as an independent branching rate would skip this issue.

Suppose the mean $m=\int_D f_n\,d\mu$ falls below $2/7$ at some depth. At every later depth $i\ge n$, $Kf_i\le m$, so $f_{i+1}\ge(2-m)Kf_i$. Also $f_n\ge4^{-n}$ everywhere, since each overlap contains the disk of radius $1/2$ about $x/2$. Iteration along powers of two gives

$$1\ge\int_D f_{n+j}\,d\mu\ge4^{-n}[(2-m)a]^j.$$

The base exceeds one, a contradiction. The decreasing events therefore have limiting probability at least $2/7$. Finite branching turns paths of unbounded depth into an infinite path. This is a bound for a uniform founder within a certified region. It does not guarantee that every branch succeeds or that a finite substrate lasts forever.

## Verification and limits

Lean checks the shear arithmetic, quadratic identity, probability inequalities, dyadic induction and growth contradiction. The geometric integral, operator symmetry and infinite-tree argument are written proofs. Python independently constructs three finite disk models with 109, 249 and 437 states. It verifies a positive vector below its own branching update by integer inequalities. Monotonicity therefore certifies survival in each finite model. These lattices are controls, not a discretisation proof of the continuum bound.

The two contacts, receiver preparation and available substrate are inputs. No claim is made that the earlier load surplus pays those costs. This establishes conditional propagation of a dynamical pattern before exact state copying. It does not establish a historical mechanism for abiogenesis.

~~~sh
python3 -B check_ray_nursery.py
file="$PWD/RayNursery.lean"
(cd ../../lean/mathlib && lake env lean -j1 -DwarningAsError=true "$file")
~~~
