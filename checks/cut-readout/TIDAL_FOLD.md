# Can a smooth observation lose a direction and acquire unbounded curvature?

[Lean calculations](TidalFold.lean) · [What a clock can tell us at a Cauchy horizon](TIDAL_BRANCH.md)

Yes, if the metric of the record comes from the observation map and that map loses rank. In this example an entire circle becomes indistinguishable at one instant. The scalar curvature of the recorded geometry grows without bound on approach from either side. A smooth change of coordinates with a smooth inverse could never produce this effect.

## What stays regular?

Take the cylinder $\mathbb R\times S^1$ with flat metric $-dt^2+d\theta^2$. The translations $(t,\theta)\mapsto(t+s,\theta)$ exist for every real $s$ and have inverses given by $-s$. No trajectory ends at zero. Suppose the record takes values in flat spacetime with metric $-dT^2+dX^2+dY^2$ by the smooth law

$$F(t,\theta)=(t,t^2\cos\theta,t^2\sin\theta).$$

Use dimensionless coordinates. By assumption, distances and durations in the record come from the ambient metric restricted to the image. This is an extra physical rule. A detector that merely reports $F$ leaves the original metric unchanged.

The time tangent has first component one. The angle tangent has first component zero and spatial length $t^2$. The map therefore has rank two off zero and rank one at zero. At nonzero $t$ even the angle is recoverable with exact readings. At zero the underlying angle persists, and all angles give the same record. Different angles separate again after passage. A past reading at any nonzero time already identifies the angle, so there is no ambiguity given the complete past in this model.

## What diverges?

The induced quadratic form is

$$g=-(1-4t^2)\,dt^2+t^4\,d\theta^2.$$

Work only on $0<|t|<1/2$. Write $q=1-4t^2$, $d\tau=\sqrt q\,dt$ and $a=t^2$. A fixed-angle line reaches zero in finite proper time since $\sqrt q\le1$. In the coordinates $(\tau,\theta)$ the nonzero connection coefficients are $\Gamma^\tau_{\theta\theta}=aa'$ and $\Gamma^\theta_{\tau\theta}=\Gamma^\theta_{\theta\tau}=a'/a$. Using the sign convention with $\mathrm{Ric}_{\tau\tau}=-a''/a$ gives $\mathrm{Ric}_{\theta\theta}=aa''$. Thus

$$a'=\frac{2t}{\sqrt q},\qquad
a''=\frac{2}{q^2},\qquad
R=\frac{2a''}{a}=\frac{4}{t^2q^2}.$$

The spatial diameter $D=2t^2$ here means the **ambient chord** between opposite simultaneous readings. We obtain

$$R\longrightarrow+\infty,\qquad RD=\frac{8}{(1-4t^2)^2}\longrightarrow 8.$$

For a position error radius $\epsilon\ge t^2$, the spatial origin is consistent with every angle at that time. The curvature is intrinsic to the regular part of the induced metric. At zero the metric is degenerate and the curvature formula does not assign it a real value. Changing the observation law or its units can change the product law. Taking a direct product with a flat two-torus gives a four-dimensional example with the same scalar curvature and the same angular loss.

## What does this say about vacuum gravity?

The [basic vacuum target](https://github.com/openai/math/blob/a2bbc6fd79ca59f967fa6599169d1e688ca75185/lean/ComparatorChallenges/CosmicCensorship.lean#L709-L735) concerns curvature along causal geodesics and a smooth extension through a Cauchy horizon. The [stronger target](https://github.com/openai/math/blob/a2bbc6fd79ca59f967fa6599169d1e688ca75185/lean/ComparatorChallenges/CauchyHorizonBranching.lean#L1677-L1728) distinguishes exceptional emitters from the regular part of that horizon. The [tidal comparison](TIDAL_BRANCH.md) explains the different continuations. These are source statements. We have not replayed their proofs.

In that fully visible family every event in the development can signal out. A Cauchy horizon limits determination from initial data. It need not be an event horizon trapping signals inside a black hole. A black-hole collapse family with a trapped region would require a separate comparison. Neither the cylinder nor this classical vacuum comparison gives an evaporation law.

There is a decisive obstruction to identifying the models. In vacuum with zero cosmological constant the Ricci tensor vanishes, even when the Kretschmann scalar diverges. The cylinder already has nonzero Ricci curvature on its regular portion, and adjoining flat factors leaves it there. A vacuum explanation would have to produce a Ricci-flat regular image, the required tidal curvature and causal structure, and account for continuation past the regular horizon. A rank loss alone supplies none of these. The example also uses a pre-existing time parameter.

## Can this happen on the vacuum side?

There is a closer example in the literature. [Ovidiu-Cristinel Stoica, *Schwarzschild Singularity is Semi-Regularizable*](https://arxiv.org/pdf/1111.4837), *Eur. Phys. J. Plus* **127**, 83 (2012), Theorems 1.1 and 2.1 and Corollary 2.2, gives an analytic, degenerate representation. For Schwarzschild mass $M>0$ put $r=u^2$ and $t=Xu^4$. In the interior $0<|u|<\sqrt{2M}$ the usual vacuum line element becomes

$$g=-\frac{4u^4}{2M-u^2}\,du^2+(2M-u^2)u^4(4X\,du+u\,dX)^2+u^4d\Omega^2.$$

Its coefficients extend analytically to zero. The Jacobian of $(t,r)$ with respect to $(u,X)$ is $-2u^5$. Squaring this and multiplying by the Schwarzschild determinant gives $\det g=-4u^{18}\sin^2\theta$ away from the polar coordinate singularities. At zero the whole tensor vanishes. The transformation fails to be a diffeomorphism there. On either punctured side the Ricci tensor vanishes while the Schwarzschild Kretschmann invariant is $K=48M^2/r^6=48M^2/u^{12}$.

For a direct comparison take the radial timelike geodesic with zero conserved Killing energy in the interior. It has constant angles and $X=0$ on the chosen sheet. The Killing integral gives constant $t=0$ and unit normalisation gives $(dr/ds)^2=2M/r-1$. Its remaining proper time is

$$s=\int_0^{|u|}\frac{2v^2}{\sqrt{2M-v^2}}\,dv
\sim\frac{2|u|^3}{3\sqrt{2M}}.$$

Consequently $s^4K\to64/27$ and $s^2K\to+\infty$. With future parameter $-s$ this meets the local weighted divergence condition in the [timelike part of the cited comparator](https://github.com/openai/math/blob/a2bbc6fd79ca59f967fa6599169d1e688ca75185/lean/ComparatorChallenges/CosmicCensorship.lean#L709-L717). The proper-time comparison is a calculation here. It gives no visibility or branching conclusion. Schwarzschild has a black-hole horizon.

The example separates smooth tensor coefficients from an invertible Lorentzian metric. It gives no regular Lorentzian continuation at zero, no independent dynamics retaining the missing distinctions, and no derivation of a higher-dimensional source. Extending this argument to the claimed visible vacuum family would require its own map, evolution law and causal analysis.

## Verification

With Lean 4.36.0 and Mathlib at `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`, run `lake env lean -j1 -DwarningAsError=true /absolute/path/to/TidalFold.lean` from the Mathlib project. Lean checks the quadratic form on the supplied tangent vectors, the angular zero criterion, the proper-time derivative calculation, the product identity and both punctured limits. The manifold, connection, interpretation of the scalar, causal discussion and comparison with the vacuum targets are written arguments.
