# Can the load correct its own timing error?

[Lean bounds](ShearTrim.lean) · [Numerical check](shear_trim.py) · [Other fluid clocks](README.md)

A moving fluid crosses a fixed spatial pattern of drag. The total work tells us how well the trip went. One spatial component of the remaining velocity also tells us **which way to change the duration**. This distinction matters if a population inherits only a rough speed.

In this model, an initial error of up to a quarter turn can be corrected without specifying the desired integer turn count. The correction has a cubic error bound down to a floor set by diffusion, the sensor and the actuator. A control with reversed sign moves away from alignment.

**What is supplied.** A periodic transport speed, a reset to a uniform profile for each trial, a fixed load, a complete circuit, a signed spatial readout, its gain, and an actuator which updates the next circuit duration. The fluid carries the correction signal. The feedback wiring and reset remain external assumptions. This is a scalar transport calculation. It does not establish spontaneous feedback, selection of a long period, or matrix multiplication by an unforced flow.

## A signed signal in the fixed frame

Measure position $\xi$ modulo one and time in fast turns. During one slow circuit of duration $L\ge1$, let a smooth periodic profile satisfy

$$
r_t+r_\xi=\delta r_{\xi\xi}-\frac{1+\gamma\cos(2\pi\xi)}{L}r,\qquad
r(0,\xi)=1,\quad 0<\gamma<1,\quad \delta\ge0 .
$$

The brackets below are spatial averages. At the circuit end read

$$
m=\langle r(L,\xi)\cos(2\pi\xi)\rangle,\qquad
S=-\frac{2\,\mathrm e L}{\gamma}m,\qquad
L_{\rm next}=L-S .
$$

Here $\mathrm e=\exp(1)$. The cosine uses the physical drag pattern, at rest in the laboratory. In particular $m$ can also be obtained by subtracting mean velocity from drag-weighted mean velocity and dividing by $\gamma$. Only the current setting and terminal readout enter the update.

**Signal estimate.** For every such circuit,

$$
\left|S-\frac{\sin(2\pi L)}{2\pi}\right|
\le 102L\delta+\frac{1}{27L^2}. \tag{1}
$$

To see the sign, first put $\delta=0$. Along the characteristic ending at $\xi$ the exact profile at time $t$ is

$$r^0(t,\xi)=\exp(-t/L-b),\qquad
b=\frac{\gamma}{2\pi L}\left[\sin(2\pi\xi)-\sin(2\pi(\xi-t))\right].$$

At $t=L$, $\langle b\cos(2\pi\xi)\rangle=\gamma\sin(2\pi L)/(4\pi L)$. Both the constant and quadratic terms of $\exp(-b)$ have zero projection on the cosine. For the quadratic term, a half-turn leaves $b^2$ unchanged while the cosine changes sign. With $|b|\le\gamma/(\pi L)$ the cubic remainder is bounded by $|b|^3/2$. After the gain this contributes at most $\gamma^2/(\pi^3 L^2)<1/(27L^2)$.

For positive diffusion, $0<r^0\le1$ and

$$\|r^0_{\xi\xi}\|_\infty
\le 4\pi\gamma/L+4\gamma^2/L^2\le 17\gamma/L.$$

The difference $r-r^0$ starts at zero and solves the same damped transport equation with source $\delta r^0_{\xi\xi}$. At a positive maximum the spatial derivative vanishes and diffusion and damping are nonpositive. Comparing both signs with the barrier $17\gamma\delta t/L$ gives $\|r-r^0\|_\infty\le17\gamma\delta$ up to $L$. Multiplication by the gain proves (1).

## A controller without a target integer

For analysis only, fix an integer $n$ with $|L_0-n|\le1/4$. Write $x_j=L_j-n$. Suppose on this band the applied correction differs from $\sin(2\pi L_j)/(2\pi)$ by at most $\epsilon\le1/64$. This includes (1) and any readout or actuator error in units of turns. Periodicity and $0\le u-\sin u\le u^3/6$ for $u\ge0$ imply

$$
|x_{j+1}|\le7|x_j|^3+\epsilon
\le\max(8|x_j|^3,8\epsilon).
$$

Hence the band is invariant and the assumed bound can be applied again. Put $q_0=1/4$ and $q_{j+1}=8q_j^3$. Induction gives

$$
|x_j|\le\max(q_j,8\epsilon),\qquad
q_j=2^{-(3+3^j)/2}.
$$

Three corrections give $q_3=1/32768$. The controller uses no rounding operation. The exact sine rule has fixed points also at half turns. An initial period in the basin of a short cycle can remain there. A constant load removes the spatial signal. For a positive error up to a quarter turn, adding the ideal signal instead of subtracting it increases the error.

## What precision does this actually save?

Let $T$ be a scale parameter with $n\asymp T$ and $\delta\asymp T^{-4}$, and allow the whole quarter-turn band to finish before any cutoff. The deterministic error in (1) is $O(T^{-2})$. After $O(\log\log T)$ fresh calibration circuits, an applied error floor of $O(T^{-3/2})$ suffices for

$$
|L-n|=O(T^{-3/2}),\qquad
|1/L-1/n|\le 2|L-n|/n^2=O(T^{-7/2}).
$$

Thus an inherited speed within the quarter-turn basin, of width of order $T^{-2}$ in speed, can reach the much narrower interval. With fixed contrast, a sufficient worst-case precision of the **raw** mean $m$ is $O(T^{-5/2})$, since the gain grows like $T$. A fixed noise level is outside this guarantee. Actuation error occurs after sensing and must also fit the budget. The calculation moves precision from inheritance to feedback. It does not eliminate it.

## How close is the corrected work to ideal?

The normalised fraction transferred to drag over one complete circuit is

$$
Y=\frac2L\int_0^L\langle(1+\gamma\cos(2\pi\xi))r^2\rangle\,dt
=1-\langle r(L)^2\rangle-2\delta J,\qquad
J=\int_0^L\langle r_\xi^2\rangle\,dt .
$$

This identity follows by multiplying the equation by $2r$ and integrating. For $\delta>0$, multiply the equation for $p=r-r^0$ by $p$ and integrate over space and time. Nonnegative damping and terminal energy give
$\int\langle p_\xi^2\rangle\,dt\le-\int\langle p_\xi r^0_\xi\rangle\,dt$.
Expanding the square of $r_\xi$ now gives $J\le\int\langle (r^0_\xi)^2\rangle\,dt\le4\gamma^2/L$.

The minimum principle gives $r\ge\exp(-(1+\gamma)t/L)$ by comparison with spatially uniform maximal damping. Thus for $q=\log r$ the spatial mean at the end is
$\langle q(L)\rangle=-1+\delta\int_0^L\langle q_\xi^2\rangle\,dt=-1+O(\delta/L)$.
Here $q$ solves the log-transformed equation with the extra term $\delta q_\xi^2$. The terminal deviation $\|q(L)+1\|_\infty$ is $O(|L-n|/L+\delta)$ using the explicit inviscid profile, (1)'s profile comparison and the lower bound on $r$. Taylor expansion of $\exp(2q)$ about $-1$, with Jensen's inequality for the lower bound, therefore gives

$$
0\le 1-\mathrm e^{-2}-Y
=O\left(\delta/L+|L-n|^2/L^2+\delta^2\right)
=O(T^{-5})
$$

after correction. In the scaling $T=\mathrm{Re}^{1/4}$ this is a sufficient work-deficit estimate of order $\mathrm{Re}^{-5/4}$ **per corrected stroke**. The choice $n\asymp T$ is an input. The energy and time spent on the preceding strokes could reverse a competitive comparison at this scale. A speed inherited outside the long-cycle range, a truncated stroke or a faulty phase sensor needs a separate analysis.

## Reproduction and limits

Run `python3 -B shear_trim.py` and follow the [Lean instructions](README.md#reproduce-the-results). The 13 Lean declarations verify scalar trigonometry, the noisy recurrence, the envelope iteration and the conversion to speed. The transport estimate, work bound, calibration and scale argument above are written mathematics.

The Python check integrates Fourier coefficients of the transported profile in the moving frame and rotates the terminal coefficient back into the laboratory. It supplies no integer to the update. The test harness knows the nominal integer to set diffusivity and to score the answer. For $\gamma=1/2$, $\delta=n^{-4}$ and offsets in sixteenths from $-1/4$ to $1/4$, the measured correction had the expected sign in all 32 noncentral cases. The largest change over all 36 cases between four modes per side with 32 steps per turn and six modes with 64 steps per turn was below $7.8\times10^{-8}$. An independent spatial quadrature checks the inviscid sign. These are finite numerical tests without certified discretisation errors.

| Initial period | Error after one correction | Error after four |
|---:|---:|---:|
| 15.75 | −0.09236 | −7.06 × 10⁻⁷ |
| 16.25 | +0.09238 | +4.12 × 10⁻⁷ |
| 127.75 | −0.09085 | −1.54 × 10⁻¹¹ |
| 128.25 | +0.09085 | +1.53 × 10⁻¹¹ |
