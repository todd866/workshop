# Can three shared bits replace postselection?

[Lean](ActionBinary.lean) · [Numerical checks](check_action_binary.py) · [Stationary reference](ACTION_WINDOW.md)

In the million-reader example, keeping every trial gives 81.42% individual agreement with a fixed X measurement. Announcing one of eight axes raises this to 99.04%. The announcement alone gives zero information about the binary answer. Readers need a pre-agreed phase frame. Their errors can be correlated.

## All outcomes

Use the state and notation of [ActionWindow](ACTION_WINDOW.md) with even $L=m+1\ge4$. Pad the reference with one unused level. Choose the Fourier basis with phases $t_j=-\pi/2+(2j+1)\pi/L$ in layer order so outcome $j$ leaves amplitudes $x_i e^{\mathrm{i}\,i t_j}$ on the Dicke layers (the exponent uses the imaginary unit times the layer index times the angle). Orthogonality gives probability $1/L$ for each outcome. Counting single-site flips gives equatorial expectation $V\cos(t_j-\alpha)$ at angle $\alpha$, where

$$V=\frac2g\sum_{i=0}^{m-2}x_ix_{i+1}\sqrt{(g-a-i)(a+i+1)}.$$

Assign answer + to the first half and − to the second. Fixed X gives bias (twice agreement minus one) $2V/(L\sin(\pi/L))$ by summing absolute cosines. Sending $j\bmod(L/2)$ lets every reader use the first angle in that antipodal pair. The answer stays fair conditional on the message. Every outcome gives bias $V$ after accounting for its sign.

## How much can a different binary measurement improve fixed X?

Keep the symmetric window, allowing any normalised real layer amplitudes. A binary reference measurement has effect difference a Hermitian contraction. Its real part $B$ suffices for X. The bias is the sum above with each summand multiplied by $B_{i,i+1}$. Conjugate by diagonal signs chosen recursively along the chain so that $x_ix_{i+1}B'_{i,i+1}\ge0$. This preserves contraction. For $z_i=x_i\exp(\mathrm{i}\,i t)$, the profile $z^*B'z$ is a cosine polynomial bounded by one in magnitude, degree at most $L-2$, with first coefficient $b_1=2\sum_i |x_ix_{i+1}B_{i,i+1}|$. Each square root is at most $(g+1)/2$, so the original bias is at most $(1+1/g)b_1/2$.

Sample the profile at $2\pi j/L-\pi/2$ and multiply by cosine. Only the first harmonic survives summation since the product has degree below $L$. Thus $b_1 L/2\le 2\cot(\pi/L)$. The fixed-X agreement ceiling is

$$\frac12\left(1+(1+1/g)\frac{2}{L}\cot(\pi/L)\right).$$

For the sine amplitudes and fixed $L$, $V$ tends to $\cos(\pi/L)$ as $g$ grows, so the shifted Fourier construction attains this ceiling in the limit. At $g=10^6,L=16$ the numerical ceiling is 0.814209032467 and the construction gives 0.814209032461.

## Why eight messages?

Now fix that Fourier protocol. Encode the eight axes deterministically and use one equatorial setting per message. For two different axes sharing a setting, the angular errors differ by a nonzero multiple of $\pi/8$ modulo $\pi$. Thus the absolute cosine of their difference is at most $\cos(\pi/8)=\sqrt{2+\sqrt2}/2<0.924$. The sum of squared cosines is at most 1.924 by the cosine addition identity. Even allowing sign changes, their absolute cosines sum to at most 1.97 by Cauchy–Schwarz. With $V\le0.981$ from the window bound, agreement is at most $(1+0.981(7.97/8))/2<0.99$. Eight messages suffice by the earlier local lower bound. This is a three-bit fixed-length minimum in this class.

For the specified answer convention the best angle for each group points along its vector sum. Enumerating all 4,140 partitions numerically gives 98.8037% with seven messages and 99.0393% with eight. Small controls use explicit state vectors for even populations through ten.

## Which resource is priced?

If a single shared uniformly random axis register must be reset without side information in the [symmetric memory model](ACTION_BUDGET.md), its ideal reset cost is $3k_BT\ln 2$. Sending the message does not itself require that reset. Copies, control, frame preparation and timing are separate resources. This protocol assumes quantum kinematics and supplies no universal action scale or evolutionary origin for the frame.

Lean checks harmonic extraction, grid sums, the collision penalty and the message lower bound given the separation and bias hypotheses. The measurement reduction, angular separation, attainability and limit are written arguments. Python uses floating point.

~~~bash
python3 -B checks/shared-clocks/check_action_binary.py
d=$(mktemp -d)
cp checks/shared-clocks/Action{Window,Binary}.lean "$d/"
cd lean/mathlib
lake env bash -ec 'export LEAN_PATH="$1:$LEAN_PATH"; cd "$1"; lean -j1 -DwarningAsError=true -o ActionWindow.olean ActionWindow.lean; lean -j1 -DwarningAsError=true ActionBinary.lean' _ "$d"
~~~
