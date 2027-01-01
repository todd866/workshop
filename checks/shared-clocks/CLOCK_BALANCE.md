# Cancelling two clock readings without cancelling the joint phase

The shift in the material clock need not survive a longer sequence. Three additional pulses with zero mixed action can cancel both materials' integrated mixed impulses and first moments. This is a leading-order result for two collective observables. The locally resolved state of the apparatus is a different question.

## Which records are being closed?

Let F_A=Q_A″ and F_B=Q_B″ be the spatially integrated forces on the material clocks from the other register, at the order bilinear in the two sources. Use impulses I=∫F dt and moments M=∫t F dt. With zero initial perturbation the late reading is Q(T)=TI−M. Both I and M must vanish for an enduring return of that reading.

Use the smooth TT construction at radii 1,2,3,4 with the matched smearing. Write G_j for an even, real, smooth, unit-integral base pulse g of width at most one convolved with j copies of the even radius kernel of half-width 1/32. Each pulse block has compact field response. Space the blocks far enough apart for their fields and drives to have disjoint time supports. Shift all times together if needed.

## The two sides of the signal

Take the original shift by six and fifth derivative at B. In common units absorbing the coupling and tensor factor, the forces are

    F_B(t) = G₃⁽⁵⁾(t−2) G₃⁽⁶⁾(t−2),
    F_A(t) = −G₁(t−3) G₅⁽¹¹⁾(t−3).

For the second line the response from B at a is B_a*B_(d−b)*h in the box notation, where h=g⁽⁵⁾(t−6). Only its leading corner at 6−a−d+b overlaps the differentiated A profile at +c. The derivative of B_c*g there has negative sign. The A port at c has its latest derivative near time 1 while the B response there starts near time 3. The independent shifts at a,b,d give five kernel factors, and c gives one.

Both forces integrate to zero by parity. The mixed action is −‖G₃⁽⁵⁾‖² in these units. The B moment is half the action. The A moment depends on the smoothing. The exact spline example gives moments about −5.29975 and −0.5 in units of the absolute action.

## A pulse with impulse and no mixed action

In each correction use g at A centred on T and g at B centred on T+6s, with orientation s=±1. Remove the fifth derivative. The same overlap calculation, or its time reflection, now gives

    F_B(t) = s G₃(t−T−2s) G₃⁽⁶⁾(t−T−2s),
    F_A(t) = −s G₁(t−T−3s) G₅⁽⁶⁾(t−T−3s).

Each product is even around its own centre. The mixed action vanishes because after one integration by parts its surviving integrand pairs an even profile with a fifth derivative, odd about the same centre. This is exact for either order.

The unscaled B impulse is −s‖G₃⁽³⁾‖² by three integrations by parts. The A impulse is opposite since the even convolution kernel is self-adjoint and its six factors can be split three each. The norm is nonzero by compact support and unit integral. Scaling the B drive by a signed real amplitude therefore gives any B impulse j. The associated moments are −(T+3s)j at A and (T+2s)j at B. Signed amplitudes are supplied. Increasing the common density to satisfy the principal bounds, or splitting a large drive into weaker blocks, requires physical resources. The schedule here uses density adequate for the finite chosen amplitudes.

## Three corrections

Suppose the initial impulses are −k,k and moments a,b. Use (T,s)=(40,+1),(80,+1),(120,−1), with B impulses

    z = (−k−a−b)/2,    y = (a+43k−74z)/40,    x = −k−y−z

in chronological order x,y,z. The final impulses vanish and the moments are

    a−43x−83y−117z = 0,    b+42x+82y+118z = 0.

With k=0 and only positive orientations, restoring the impulses would preserve the sum a+b. It is nonzero in the example. Reversing one ordering removes this obstruction. The action adds across the disjoint field histories, so the original mixed phase survives.

## Checks and limits

[Lean](ClockBalance.lean) checks the schedule, single-order obstruction, endpoint and amplitude algebra, and two finite-sum identities for symmetry and centring. The [rational calculation](clock_balance.py) uses a centred twelve-box spline and narrow box radius filters. It integrates both forces and their first moments by pieces and recomputes the complete sequence. The four final mixed quantities are exactly zero (output). The smooth profile argument is analytical. Gemini review timed out.

Only the spatially integrated bilinear responses are cancelled. Self effects, local clock variations, elastic waves and higher gravitational orders could retain a record. This calculation neither proves full quantum coherence nor establishes a thermodynamic erasure cost.
