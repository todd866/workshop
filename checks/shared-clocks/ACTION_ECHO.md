# Can a light echo time the shell clock without losing the Bell witness?

[Lean](ActionEcho.lean) · [Numerical checks](check_action_echo.py) · [Stationary model](ACTION_NESTED.md)

In the stationary model, rescaling action and the time label together leaves the conditional states unchanged. Here we add an independent delay by requiring a radial echo to finish within one reading interval. The same echo can carry information about which mass branch was present. How long can the pulse be and how short can it be?

## Round trip in each branch

Use geometric units, inner radius $r$, outer radius $2r$, and middle Schwarzschild mass $mr$, with $0<m<1/2$. An ideal radial pulse leaves the outer shell, reflects instantly at the inner shell and returns. Neglect pulse backreaction. Setting the radial Schwarzschild line element to zero gives $|dt|/r=y\,|dy|/(y-2m)$ at radius $ry$ in the middle region. Convert coordinate time to outer static proper time by multiplying by $\sqrt{1-m}$. See [Helsinki GR lectures, section 7](https://www.mv.helsinki.fi/home/syrasane/gr/gr_lectures_7_2026.pdf#page=3).

$$D(m)=2\sqrt{1-m}\int_1^2 \frac{y}{y-2m}\,dy
=2\sqrt{1-m}\left(1+2m\log\frac{2-2m}{1-2m}\right).$$

The proper delay is $rD$. Lean checks strict integrand ordering including the redshift factor. For the numerically selected root in the previous note the four dimensionless delays are approximately 3.521342, 3.963406, 4.064029 and 4.650763. Write $D_3$ for the last and $a,b,c$ for consecutive differences.

## When the echo becomes a record

Assume a coherent test channel that attaches to each branch a unit rectangular amplitude of duration $rw$ translated by its delay, with no extra phase, deformation or other branch tag. The overlap of two such normalised pulses is $O(d)=\max(0,1-d/w)$ at dimensionless separation $d$. This ideal compact pulse is a mathematical probe with no finite bandwidth constraint.

Condition on the first odd reading of the outer register and trace over the echo. The inner density matrix is the projector on $(1,i,-i,-1)/2$ multiplied entrywise by the pulse Gram matrix. Its fidelity with that target is

$$F=\frac{2+O(a)+O(b)+O(c)+O(a+b)+O(b+c)+O(a+b+c)}8.$$

Every pure product state has fidelity at most one half by the complex inequality in Lean. Convexity extends that bound to all separable mixtures. When $w\le\min(a,b,c)$ the four pulses are orthogonal and the reduced state is exactly $I/4$. This loss of access occurs even without erasing the echo.

Set $q=(2a+3b+2c)/3$. Provided $a+b,b+c\le q$, the five shorter separations contribute at the crossing while the longest does not. Lean proves for all positive widths under those hypotheses

$$F>1/2\quad\Longleftrightarrow\quad w>q.$$

This locates the witness boundary. Entanglement could survive below it.

## A geometric price for a serial reading

Identify the reference phase label with outer proper time and require the last trailing edge to return by the next tick. These are additional protocol assumptions. From the previous shell spectrum the tick is $KH/r$ with $K=\pi/(2\sqrt 2 s)$. A qualifying width exists exactly when

$$\exists w>q,\quad r(D_3+w)\le KH/r
\quad\Longleftrightarrow\quad H/r^2>(D_3+q)/K.$$

For the chosen root, $q\simeq0.786488$ and the limiting ratio is about **0.0145098**. At fixed radius the delay breaks the freedom to rescale the clock arbitrarily. Scaling $r$ by a factor and $H$ by its square preserves the test across geometrically similar systems. This comparison also scales their masses. In SI the dimensionless ratio is $GH/(c_{\rm light}^3r^2)$.

This supplies a feasibility condition for a population required to make that reading. There is no derivation of that requirement from competition, no optimum above threshold and no determination of a universal action. The clock basis and the identification with proper time remain postulates. A dynamical preparation and readout preserving the full gravitational constraint remain open.

## Verification

~~~bash
cd lean/mathlib
lake env lean -DwarningAsError=true ../../checks/shared-clocks/ActionEcho.lean
python3 -B ../../checks/shared-clocks/check_action_echo.py
~~~

Lean checks the pointwise comparison, product overlap bound, narrow limit of the fidelity, monotonicity, strict threshold and deadline equivalence. The metric integral, channel and density matrix arguments are written. Python reconstructs the nested spectrum, checks the gap hypotheses numerically, integrates overlaps by partitioning the pulse endpoints at 2,000 widths and tests eight scaled deadlines. The decimal constants lack rigorous interval certificates.
