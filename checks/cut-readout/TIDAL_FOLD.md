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

## Verification

With Lean 4.36.0 and Mathlib at `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`, run `lake env lean -j1 -DwarningAsError=true /absolute/path/to/TidalFold.lean` from the Mathlib project. Lean checks the quadratic form on the supplied tangent vectors, the angular zero criterion, the proper-time derivative calculation, the product identity and both punctured limits. The manifold, connection, interpretation of the scalar, causal discussion and comparison with the vacuum targets are written arguments.
