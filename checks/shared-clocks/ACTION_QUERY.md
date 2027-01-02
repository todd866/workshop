# What makes phase rate cost capacity?

[Lean](ActionQuery.lean) · [Reversible reservoir](ACTION_BATH.md) · [Exchange test](ACTION_EXCHANGE.md)

The reservoir charged a string of aggregate rate $z$ exactly $\lceil z\rceil$ slots. This note obtains that integer as the minimum number of bounded interactions needed for a particular coherent readout. The physical choice of readout and the identification of calls with reserved slots remain premises.

## From many phases to one output

An unknown phase increment $\theta$ is available only through interactions. On one branch of a two-branch superposition, $k$ sites acquire phase $x\theta$ each and $m$ acquire $\theta$ each. The reference branch is unchanged. Their product is

$$\exp(ix\theta)^k\exp(i\theta)^m=\exp(i(kx+m)\theta).$$

For equal branch amplitudes a Pauli Y readout in this logical two-state basis has expectation $\sin((kx+m)\theta)$. A single shot need not return that expectation. Lean checks the complex product identity. The quantum preparation and choice of readout are supplied. The argument also admits a classical rotating signal. For related bounds on sequential and parallel resources see [Giovannetti, Lloyd and Maccone](https://arxiv.org/abs/quant-ph/0509179).

## Exact serial cost

Begin in any fixed state in a pseudometric space. Each serial interaction satisfies

$$d(G_t(a),G_s(b))\le d(a,b)+|t-s|.$$

Thus a call can introduce one unit of sensitivity to the unknown parameter. It cannot amplify pre-existing state distance. Parameter-independent isometries can be absorbed into the calls. The scalar output is 1-Lipschitz. Direct access to a clock reporting the unknown parameter would invalidate the premise.

After $n$ calls the output is $n$-Lipschitz in the parameter. Exact reproduction of $\sin(z\theta)$ requires $n\ge |z|$ by the derivative at zero. Conversely take $n=\lceil|z|\rceil$ and use $n$ translations of the phase register by $(z/n)\theta$ followed by sine. Each translation has an inverse. Zero rate needs no calls. This construction assumes continuously tunable coefficients and a known target rate. It can also be read as rotations on a circle. Lean uses the real phase register.

**The minimum is exactly $\lceil|z|\rceil$ even when arbitrary internal state spaces are allowed.** The lower bound allows irreversible nonexpanding maps too. Accuracy $\epsilon$ just at $\pm\delta$, $\delta>0$, gives the weaker bound $n\ge(\sin(z\delta)-\epsilon)/\delta$. The exact ceiling need not survive error.

## Connection to the gravitational comparison

Use $x=Nu/(Mv)$ and $y=NE/(MF)$ for two positive local rates $u,v$, local energy gaps $E,F$ and static lapses $N,M$. Reserve one unit of the finite reservoir per serial call required to support a configuration's phase signal. The remaining units can be split between two counters. For the exchange of two disjoint excitation strings, the product calculation applies to each string separately with rates $kx$ and $m$.

The theorem `ActionQuery.static` uses the minimum over all admissible protocols as the charge. It imports both earlier proofs. Under uniform sampling of the two-counter shell, absence of a positive mean energy drop in every allowed decoupled swap across every finite assembly and sufficient capacity is equivalent to

$$E/u=F/v.$$

The comparison holds even for irrational rate ratios. A common numerical value remains free. The lapse, phase gates, memory protocol and ability to perform driven swaps are hypotheses. This does not identify the gap with the generator of the supplied phase gate, establish net work after preparing and detaching the register, or derive a metric.

## Two ways the conclusion changes

* If only identical individual signals are requested, arbitrarily many independent devices can reproduce them in parallel at the same depth as one. Charge only the maximum depth across excited sites and allow unlimited width. For $x>1$ the one fast site then has fewer reservoir completions than any nonempty bundle of unit-rate sites. Choose $m>y$. The fast site has lower total energy and fewer completions, giving a positive drop even when $y=x$. Lean checks this obstruction. This changes both the requested observations and the resource accounting. Parallel construction of the coherent signal also needs its total calls counted if the serial bound is to apply.
* Opposite signed rotations cancel in the product. Two rates $z,-z$ need zero calls for that combined sine output even when each rate is large. The additive application uses positive rates.

The result explains one possible resource charge. Establishing why a physical population would reserve that resource for the coherent readout instead of maintaining cheaper individual signals is a separate selection problem.

From the Workshop root with Mathlib built

~~~sh
d=$(mktemp -d)
cp checks/shared-clocks/Action{Exchange,Bath,Query}.lean "$d/"
cd lean/mathlib
lake env bash -ec 'export LEAN_PATH="$1:$LEAN_PATH"; cd "$1"; for f in ActionExchange ActionBath ActionQuery; do lean -j1 -DwarningAsError=true -o "$f.olean" "$f.lean"; done' _ "$d"
~~~
