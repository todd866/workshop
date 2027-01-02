# How much hidden memory does equal action need?

[Lean](ActionReturn.lean) · [Reproduction](check_action_return.py) · [Joint reliability](ACTION_DRIFT.md) · [Reversible mixer](ACTION_SCALE.md)

A reversible thermal mixer with fresh inputs loses the equal-action optimum at finite loss. A fixed reversible network with memory can recover it over any prescribed finite window. If the returning amplitude keeps its sign, covering $H$ steps exactly requires and suffices to have $H$ auxiliary real modes in the model below. The design is supplied. The construction does not explain why it would evolve.

## What the reader needs

Take one signal oscillator and auxiliary oscillators of the same frequency. Work in a rotating frame in energy-normalised coordinates with the same real orthogonal update $Q$ on both quadratures once per radian. This preserves energy, is symplectic in these equal-frequency coordinates and reverses by transpose. Each frequency family has its own network. Put a binary sign on a known quadrature with amplitude $\pm\sqrt E$. All auxiliary quadratures start independent, centred, with variance $T>0$ in these units. This variance is an energy scale. The budget below counts signal preparation and resets only. The thermal background, apparatus and phase reference are supplied separately.

At step $k$ let $a_k=e_0^\top Q^k e_0$ and $R_k=a_k^2$. Orthogonality gives squared signal $E R_k$ and noise variance $T(1-R_k)$ from the rest of the first row. No Gaussian assumption is required. Require squared signal at least the noise variance. For $R_k>0$ the minimum energy is

$$E_k=T(1/R_k-1).$$

This is a quadrature signal-to-noise test. It replaces the unwrapped phase error criterion of ActionDrift. At a static site with lapse $N>0$, use local energy and variance $E/N,T/N$ and coordinate angular rate $u=N\omega$. The test and action $(E/N)/\omega=E/u$ are unchanged. This assumes common redshifted thermal variance.

## Selection by a deadline

Use a common time $t$ with integer counts $k=ut$. Give a team credit only when all roles pass. Charge one ideal reset per role as in [the budget model](ACTION_BUDGET.md). Among successful teams, more leftover substrate earns more descendants. The cheapest allocation meets each threshold exactly. Equivalently, at the minimum total budget it is the only successful allocation. No comparison of actions enters this scoring rule. This is the fully collective case with fixed rates, not an evolutionary search over networks.

For a fresh auxiliary per step use the reversible rotation with rows $(c,s),(-s,c)$ and power retention $r=c^2$ strictly between zero and one. Variance obeys $V_{k+1}=rV_k+(1-r)T$, initially zero, so $R_k=r^k$. Fresh inputs can be implemented on a finite window by shifting a tape of distinct ports. With $z=r^{-k}$ a slow and double-rate pair need $T(z-1)$ and $T(z^2-1)$. The fast role needs **more than twice** the energy. Enforcing common action costs an extra

$$\frac T2(z-1)^2.$$

At half power in the slow channel, separate minima are $T,3T$. Equal action needs $1.5T,3T$. Weak accumulated loss hides this discrepancy to first order.

## Which return law restores equality?

Fix the same response across roles and allow every positive integer step count at the deadline, including one. Equal optimal action requires $E_k/k$ constant. With $d=1/R_1-1>0$ this is equivalent to

$$R_k=\frac1{1+dk},\qquad J_* = T d t.$$

Thus the requirement determines a power response. It still leaves the time, thermal variance and loss parameter free. At two steps this response already exceeds the fresh-port prediction $R_1^2$. At every step it is decreasing, so passing at the deadline covers earlier tests on undisturbed trajectories.

## A finite reversible realisation and its price

Choose positive amplitudes $a_k=(1+dk)^{-1/2}$. The Gram matrix of the first $H+1$ orbit vectors must have entries $G_{ij}=a_{|i-j|}$ by orthogonality. It is strictly positive definite. To see this, take a standard normal $Z$ and $r=\exp(-d Z^2/2)$. Rescaling the Gaussian integral gives $\mathbb E r^k=a_k$. For each $0<r<1$ the vectors

$$v_i=r^i e_0+\sqrt{1-r^2}\sum_{j=0}^{i-1}r^{i-1-j}e_{j+1}$$

have inner products $r^{|i-j|}$ by the geometric sum checked in Lean. They are independent by their nonzero triangular diagonal. Averaging the strictly positive quadratic forms gives strict positivity of $G$. The average proves existence. No random parameter is drawn during operation.

Full rank forces at least $H+1$ total modes. Conversely take Cholesky rows for $G$ in that dimension. The shift of rows $0,\ldots,H-1$ to rows $1,\ldots,H$ preserves their Gram matrix and extends to an orthogonal transformation by matching unit normals. Its first row vector in the orbit is $e_0$. The same transformation is iterated throughout the window. There is no guarantee after step $H$.

Even allowing arbitrary amplitude signs, put $n=H+1$. The actual orbit Gram matrix has trace $n$ and squared Frobenius norm

$$n+2\sum_{k=1}^{n-1}\frac{n-k}{1+dk}\le n(1+2\log(1+dH)/d)$$

by integration of a decreasing function. Cauchy–Schwarz on its nonzero eigenvalues gives a total mode count of at least $n/(1+2\log(1+dH)/d)$. Thus no fixed finite network in this class can maintain the exact law forever. This is a dimension requirement for a specified linear readout. It is neither a heat cost nor a theorem about all reversible dynamics.

## Checks and boundary

Lean checks the rotation, variance step, threshold algebra, lapse cancellation, octave penalty, tight budget, reciprocal response, two-step comparison, common ratio, geometric sum, separation and final scalar rank inequality. The ensemble calculation, optimisation interpretation, positive definiteness, extension, integral estimate and spectral argument are written proofs. Python checks 3,200 exact comparisons and constructs 24 fixed maps by reflections through horizons up to 64. The maximum numerical error across power, norm and orbit coordinates was below $10^{-13}$.

~~~bash
python3 -B checks/shared-clocks/check_action_return.py
cd lean/mathlib
lake env lean -j1 -DwarningAsError=true ../../checks/shared-clocks/ActionReturn.lean
~~~
