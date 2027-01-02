# Which oscillator records determine the global AdS₃ wave law?

[Lean proofs](AdSWave.lean) · [Independent checks](check_ads_wave.py) · [Static disk](ADS_MODES.md)

**Four specified mode profiles determine a normalized wave operator within the class below. Infinitely many co-rotating profiles alone do not.** One wave travelling the other way removes a continuous ambiguity. This is an inverse calculation in fixed coordinates, with the radial profiles available. It is not reconstruction from boundary amplitudes alone.

## The sector shared with AdS/CFT

Take a periodic angle $\phi$, a real phase parameter $t$, and a radial label $0<r<1$. Write $s=r^2$, $u=1-s$. Consider the reversible modes

$$\Phi_{k,\sigma}=u r^k e^{i\sigma k\phi-i(k+2)t},\qquad k=0,1,\dots,\quad \sigma=\pm 1.$$

Include $k=0$ only once. Each complex amplitude rotates unitarily. Square-summable amplitudes give an infinite-dimensional family with absolutely convergent interior evaluations by Cauchy–Schwarz. Polynomial factors from any fixed number of derivatives are harmless on compact interior annuli. These integer frequencies repeat, so an instantaneous record cannot distinguish successive turns.

The input matches [Hamilton, Kabat, Lifschytz and Lowe, Eq. (4)](https://arxiv.org/pdf/hep-th/0606141) with boundary dimension two, scalar dimension $\Delta=2$, radial overtone zero and $r=\sin\rho$. Here $\Delta(\Delta-2)=0$. The two signs give the two angular orientations. This is a sector of a free massless scalar. The spectrum and radial envelope come from that choice. The result asks how much of the local wave law those data force.

## Inverse problem

Allow only a linear, stationary, circularly symmetric, second-order operator of the form

$$\partial_r^2+\frac P r\partial_r-\frac A u\partial_t^2+
\frac{2H}{su}\partial_t\partial_\phi+\frac B{su}\partial_\phi^2.$$

All four real coefficients can vary with radius. No potential, radial cross terms or other first derivatives are allowed. The radial second derivative has been normalized to one. No signs are required. In particular the minus in front of $A$ fixes notation only.

Multiply the output on a mode by $r^2$ and remove the nonzero factor $r^k e^{i\sigma k\phi-i(k+2)t}$. The residual is

$$E_\sigma(k)=u k(k-1)-4sk-2s+P(uk-2s)+As(k+2)^2+2\sigma Hk(k+2)-Bk^2.$$

Lean verifies both radial derivatives and the reduced equation (**derivative**, **derivative2**, **wave**). Time and angle differentiation use the stated exponential convention. If the four residuals for $0,+1,+2,-1$ vanish, **unique** gives

$$P=A=B=1,\qquad H=0.$$

Here $+2$ means angular index two and frequency four. The difference $E_+(1)-E_-(1)=12H$ first fixes the mixed term. **recoverP**, **recoverA** and **recoverB** then recover the other three coefficients. **signForced** checks the Lorentzian signs. Every mode in both towers now solves the equation. The four tests require the profiles throughout the radial domain, not four field samples.

## Why the opposite orientation matters

For any real $q$ choose

$$P=1+2q,\quad A=1+q,\quad B=1-q,\quad H=-(1+s)q/2.$$

Then every positive-orientation residual vanishes. The reverse wave gives $E_-(1)=6(1+s)q$. The tangential block has negative determinant because $K=sAB+H^2=s+(1-s)^2q^2/4>0$. These rivals remain Lorentzian. Even requiring $t$ to be timelike in the inverse metric allows small nonzero $q$.

There are actual metric representatives on the annulus. Let $M$ be the normalized inverse matrix of the principal part, with $M^{rr}=1$. Set $g^{-1}=M/D$. Then $J=\sqrt{|\det g|}\,g^{rr}=\sqrt{D}\,su/\sqrt K$. For smooth $q(r)$ choose $J=r\exp(2\int_{r_0}^r q(v)\,dv/v)$ and $D=J^2 K/(s^2u^2)$. The normalized scalar wave operator has radial drift $J'/J=P/r$. This is a written construction. It need not solve Einstein's equation.

## Recovering the same disk

With both orientations $J'/J=1/r$. **radialFlux** proves $J/r$ constant on the open interval. Write this positive constant as $L$. Since $K=s$, the metric is

$$ds^2=L^2\left[-\frac{dt^2}{1-r^2}+\frac{dr^2}{(1-r^2)^2}+\frac{r^2d\phi^2}{1-r^2}\right].$$

This is global AdS₃ in the stated coordinates. The above metric interpretation uses the minimally coupled scalar Laplace–Beltrami law. With $r=2x/(1+x^2)$, Lean checks the spatial coefficients become $4L^2(dx^2+x^2d\phi^2)/(1-x^2)^2$. This agrees with the earlier oscillator disk. The feature coordinate $x$ and the wave coordinate $r$ differ. Agreement of metrics does not identify the microscopic degrees of freedom.

## Boundary transport

Remove the factor $u$ and approach the boundary. Each radial profile tends to one after this rescaling (**traceLimit**). Thus Fourier analysis of the complex rescaled boundary field at fixed time separates the two angular signs and recovers their amplitudes, with a common zero mode. For square-summable coefficients this is an $L^2$ limit by dominated convergence on the squared coefficients. A real field including conjugate modes generally needs time information too.

For a convergent packet let $z=\lambda e^{i(\sigma\phi-t)}$ with $0<\lambda<1$. The series with weights $(k+1)\lambda^k$ gives

$$e^{-2it}\sum_{k\ge0}(k+1)z^k u r^k=e^{-2it}\frac{u}{(1-rz)^2}.$$

Lean checks the infinite sum (**transfer**) and its rescaled boundary series $1/(1-z)^2$ (**cylinder**). This is one angular branch, not the full bulk propagator. Radial overtones, interactions, a CFT operator algebra and the origin of the frequency ladder remain outside the result. The mixed-term ambiguity shows concretely how adding a different relationship can be more informative than measuring infinitely many harmonics of the same kind.

## Verification

Run from the Workshop root with Mathlib built.

~~~sh
python3 -B checks/cut-readout/check_ads_wave.py
cd lean/mathlib
lake env lean -j1 -DwarningAsError=true ../../checks/cut-readout/AdSWave.lean
~~~

Twenty Lean declarations check the stated algebraic, differential and series steps. Python separately differentiates the expanded radial polynomial and evaluates 9,072 exact orientation tests. It compares 512 truncated mode sums with the analytic expression. The coordinate ansatz, physical dictionary, metric determinant calculation and convergence arguments for general packets are written steps.
