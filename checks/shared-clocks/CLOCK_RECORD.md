# A clock record can pass while the joint state fails

Use the mass-one field and sharp cube of Window match.
There are two separate questions. Can unequal time filters pass the
projected comparison? Can the same comparison pass on the full state
of field and clocks? For this construction the answers are yes and no.

## Reversible clock coupling

Prepare three independent oscillator pointers. Let Q be a position
quadrature and couple by the unitary exp(i σ Q H₀), with H₀ the free
field energy and σ=√(log L)/L. Conjugation multiplies a transition
of energy gap d by exp(i σ Q d). This models a controlled translation
with a supplied interaction strength. It does not derive chronology.

Give the two Hamiltonians and the target shift their own pointers.
Compress the resulting comparison operator to the initial pointer
state on both sides. Independence makes products on distinct pointers
factor, giving precisely the earlier independently filtered comparison.
A Gaussian position distribution of variance v gives filter
exp(−v r²/2) at r=σd. A pure pointer with wave function the square
root of a mixture density gives the corresponding mixture of filters.
No irreversible step is needed to define the joint unitary. Compression
is a matrix element, not deterministic restoration of the pointers.

## One assignment can be fooled

Take filters X=exp(−r²/2), Z=exp(−2r²) and Y=(X+3Z)/4 for the first
input, target and second input respectively. Their position variances
are 1, 4 and 13/4. The leading bulk amplitude in Window match is
proportional to 4Y−X−3Z, which vanishes identically.

For sufficiency also control the remainder. In each complete pair of
orientations with gaps d and E−d replace the normal filter by 1 and
the pair filter by its value at σE. The normal error is O(σ²) since d
is bounded. The two linear pair errors combine to
O(σ |Y′(σE)|/w) for the Y paths, using the opposite-gap and product
estimates of Window match. This is O(σ² exp(−c σ²w²)) because
|Y′(t)| ≤ C |t| exp(−c t²). The second derivatives give the same
bound with adjusted constants. The X paths obey identical estimates.

There is a further issue. The two unfiltered path sums need to be
proportional to 4 and 1 beyond leading order. Write p=k+(i+j)/2,
R=√(p²+T). The two products in P(i,j) have arguments reflected about
p after exchanging the endpoints. Taylor expand at that midpoint.
For any fixed offsets a,b the normal factor is
R/2 + p(a+b)/(4R) + O(1/R).
The pair factor at offsets a,b is

    −(a−b)² T/(16 R³) [1 − 3p(a+b)/(2R²) + O(1/R²)].

These follow from the rationalized blocks. The offsets in the second
product are the negatives of the first, up to exchanging arguments
within each symmetric factor. Thus the first corrections cancel and
P(i,j)=−j² T/(16 R²)+O(R⁻²) before filtering. Subtract the exact
unfiltered identity times Z(σE). The remainders multiply Y−Z or X−Z,
each bounded by C(σR)² exp(−c σ²R²). The leading terms cancel.
This gives O(σ² exp(−c σ²R²)) per complete pair and O(√σ) in norm.
Incomplete paths are O(L²) in count with bounded products, each
filtered by at most exp(−σ²(2L−O(1))²/2), hence vanish in norm too.

Swapping the two input pointers while keeping the target gives
4X−Y−3Z. Passing both assignments forces X=Y=Z pointwise by the
annulus argument. The swap exchanges filters on fixed spatial harmonics,
not the order of a commutator.

## Retaining the pointers changes the conclusion

Consider the full operator applied to the vacuum times a normalized
pointer state. For commuting pointer coordinates the same four paths
apply before compression, with unitary phase factors. At shift −1,
k=L, the cutoff discards both paths through k+1. With
t=T/(L²+T), the two surviving absolute coefficients approach 4t/16
and t/16, while the target approaches 6t/16, uniformly up to O(1/L).
The reverse triangle inequality leaves at least t/32 for sufficiently
large L on L/2≤|u|≤L. This bound is independent of the phases, even
for correlated pointer states. There are order L² orthogonal field
pairs in that annulus, so the full error norm is at least order L.

For the passing assignment the projection onto the initial pointer
state vanishes in norm in the limit. Pythagoras puts at least order L
of error amplitude in the orthogonal pointer space. This is a statement
about a cutoff-dependent unbounded operator, not a probability or a
fundamental anomaly. It rules out repairing this sharp projection by
commuting time translations alone. Altering the regulator or permitting
feedback that changes transition magnitudes is a different problem.

## Checks

[Lean](ClockRecord.lean) checks six algebra and norm steps. The Fock
and asymptotic arguments are analytic. [Pair sums](clock_record.py)
include a separate scalar implementation using unrationalized coefficients
at L=8. An earlier vectorized trial returned identical norms for the two
assignments and failed its check. Its cause was unresolved. The retained
implementation agrees with the direct scalar sum to relative tolerance
10⁻¹⁰. At L=128 the table gives 0.136 compressed,
140.73 swapped, and a full-state lower bound of 8.88 for either.
