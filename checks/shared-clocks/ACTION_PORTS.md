# Can entangled sites share a clock without paying for local timing?

[Lean](ActionPorts.lean) · [Checks](check_action_ports.py) · [Timed writer](ACTION_STEER.md) · [Periodic clock](ACTION_TICKS.md)

A globally readable clock can leave every local state constant. Conversely, if every site can distinguish its own ticks perfectly, a bound on overlap between sites forces an energy charge even with arbitrary initial entanglement. The argument also covers a fixed processor implementing the earlier reflection gates on arbitrary inputs.

## Same energies, opposite local behaviour

Take two $m$-level registers, each with harmonic labels $0,\ldots,m-1$. For a primitive root $z=\exp(-2\pi i/m)$ compare the amplitudes at tick $j$

$$v_{ab}(j)=z^{j(a+b)}/m,\qquad u_{ab}(j)=z^{ab+j(a+b)}/m.$$

The two clocks have identical probabilities in every energy basis state. Both have mutually orthogonal global readings because each nonzero tick difference gives a vanishing geometric sum. In the product case either register alone carries the whole clock. In the second case summing over the other register gives $I/m$ at every tick. **hidden** proves the unnormalised row identity by root cancellation. Symmetry covers the other register. The joint phase can be undone by a fixed joint diagonal unitary.

## Pricing access without assuming independent clocks

Use units of $\pi\hbar$ for integrated mean excitation over one period $T$. A joint basis state $i$ has nonnegative harmonic label $q_i$ and energy $2\pi\hbar q_i/T$. The normalised amplitudes $v_i$ are arbitrary. Assume free diagonal evolution between the candidate read times.

For each port $a$, split $q_i=k_{ai}+b_{ai}$ into nonnegative local and outside labels. Suppose a self-adjoint test accepts tick zero with eigenvalue one and annihilates the other ticks. Require the test to commute with the outside evolution. This holds for a genuinely local test under a tensor sum of free generators. No factorisation of the initial state is needed.

Removing the outside phase leaves the same zero test. Self-adjointness now forces zero overlap with the initial state for every nonzero tick using just $k_{ai}$. The [spectral bound](ACTION_TICKS.md) therefore charges at least $m-1$ to that port. With $g$ ports and energy overlap bounded pointwise by $\sum_a k_{ai}\le d q_i$, **bill** proves

$$g(m-1)\le dC,\qquad C=2\sum_i |v_i|^2q_i.$$

Disjoint free clocks give $d=1$. Letting every port access a single clock gives $d=g$ and costs only one clock by this test. With groups of $d$ readers per clock and $d$ dividing $g$, the uniform spectra attain equality for individual access. This does not guarantee simultaneous nondisturbing control. The overlap condition is supplied, not derived from spacetime separation.

## What if the clock drives a gate directly?

The [Nielsen–Chuang programming argument](https://arxiv.org/abs/quant-ph/9703032) applies to a fixed deterministic processor acting correctly on arbitrary data. Compare tick zero and tick $j$ of the scheduled reflections. Remove the outside unitary from the input and output when it commutes with the processor. For an exact unitary data channel the residual state is independent of the data input by linearity. Preservation of inner products on equal and unequal basis inputs gives

$$q=\cos(j\pi/m)r,\qquad 0=\sin(j\pi/m)r,$$

where $q,r$ are the input and residual program overlaps. For $0<j<m$ both vanish. **programs** and **gateSpectrum** check this inference from the two inner-product equations. **spectralBill** then applies. The physical processor assumptions and reduction to those equations are written premises. Explicit time labels are unnecessary.

There is an important exception. For the intended blank trajectory alone, the same angular increment at every step reproduces every sampled state. **trajectory** checks this equality. It does not reproduce the reflection on arbitrary input or guarantee the same energy charge. A continuously interacting autonomous controller need not supply freely evolving programs of the kind assumed here.

## Consequence for a shell

Take one port per active site, writer charge $W$, total budget $B\ge W+C$, and the earlier reflection-path bound $n\le2mW$. Then $n\le2dB$. At the [fastest fixed-mass shell](ACTION_SHELL.md), $G=c=1$, $R=3M$, $T=R/N$ and $\pi\hbar B/T\le fM$ give

$$\pi\hbar n\le2dfNR^2.$$

Thus the area bound for this restricted write survives initial entanglement when exact local timing and bounded overlap hold. Nothing here bounds arbitrary entropy, noisy control or a pre-existing timing distribution outside the ledger.

## Reproduce

From Workshop with Mathlib built

~~~bash
python3 -B checks/shared-clocks/check_action_ports.py
d=$(mktemp -d)
cp checks/shared-clocks/Action{Budget,Response,Period,Shell,Ticks,Steer,Ports}.lean "$d/"
cd lean/mathlib
lake env bash -ec 'export LEAN_PATH="$1:$LEAN_PATH"; cd "$1"; for f in ActionBudget ActionResponse ActionPeriod ActionShell ActionTicks ActionSteer ActionPorts; do lean -j1 -DwarningAsError=true -o "$f.olean" "$f.lean"; done' _ "$d"
~~~
