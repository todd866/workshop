# Can finite fuel select a common clock and diverse private periods together?

[Lean](KitMixer.lean) · [Enumeration](kit_mixer.py) · [Private rotor coverage](KIT_ROTOR.md) · Depleting cells

Two rotors compete as a pair for useful output. In this model every
maximiser shares a two-contact public rhythm while its private periods
have no further common factor. The crucial premises are balanced binary
emissions, simultaneous local encounters, depletion and some retention
of relative phase. No score counts synchronisation or distinct periods.

## One encounter

Give the two circular tables a total of 4m+2 slots, m ≥ 1. Each contains
equally many plus and minus signs. Thus lengths are 2a and 2b, with
a+b=2m+1. The signs can appear in any order. A contact addresses one
cell (i,j) of a common square bank of side 4m+2 using the two current
indices. Advance both indices by one cyclically. No elapsed duration
is assigned. The opportunity to advance together is supplied.

Every cell initially has two equal pulses, total energy one. Swap them
into empty packet ports, apply signs uᵢ and vⱼ, then mix into amplitudes
(uᵢ+vⱼ)/2 and (uᵢ−vⱼ)/2 on a first visit. Repeats deliver zero.
The first port drives a load and the second exits elsewhere. The two
energies sum to one on first visits. Retaining both packets allows the
normalised mixer, signs, swap and address advance to be inverted.
Fresh cells, blank packets, fixed input phases and access to only one
output port are assumptions. Comparing useful energy does not establish
reversibility of a downstream consuming load.

Allow 2m(m+1) encounters per team, starting with fixed offsets absorbed
into the tables. The bank is equally stocked for all teams. It is
externally replenished between trials. There is no replenishment within
one. Disjoint teams may run in arbitrary interleavings.

## Why the winning periods share exactly one factor of two

There are lcm(2a,2b) = 2ab/gcd(a,b) distinct addresses before repetition.
Each can give at most one useful unit. Since a+b is fixed and odd, ab
is maximised only at m and m+1. These are coprime. Alternating signs
with matching starts achieve the full 2m(m+1). Every maximiser must
therefore use these lengths and deliver full energy on every visit.

At this split every pair of indices of matching parity occurs exactly
once. Full transmission requires all signs in each parity class on
both sides to coincide. Balance forces opposite signs on the two
classes. Thus the emitted rhythm is forced up to a common sign, and
each public phase occurs with m(m+1) different private address pairs.
This is finite state diversity, with deterministic evolution. The
shared factor two is enabled by the balance premise. The optimisation
selects use of that factor and rules out further common factors.

For example m=8 gives periods 16 and 18 with 144 useful units across
144 encounters. Both lengths and the reduced periods 8 and 9 are
composite. Literal prime periods are unnecessary.

## Can a population get there by small changes?

Fix the winning lengths, a=m and b=m+1. Let x,y count positive signs
at even indices. The odd counts are a−x and b−y. The energy is

    W = 2[xy + (a−x)(b−y)] = ab + (2x−a)(2y−b).

An individual may swap two of its own entries, keeping balance. Raising
x by one changes W by 2(2y−b). Lowering it gives the opposite change.
The same formula holds with roles exchanged. If each receives a fixed
positive share of useful output, any individually improving swap raises
team output. At a stop, a biased partner forces a full best reply.
Both partners cannot be unbiased since one half-length is odd. Therefore
every maximal strictly improving sequence ends at one of the two
alternating conventions. The integer gain is at least two, so at most
ab improvements suffice. This assumes comparison of candidate yields
and acceptance of improvements. It does not derive the hardware split
by mutations. With a=2,b=4 the parity score alone would admit a neutral
centre, but the coprime coverage formula does not apply to that split.

## A sharp dependence on inherited phase

Shift one table's starting position by an odd offset with probability
(1−r)/2 and an even offset otherwise, 0 ≤ r ≤ 1. At the winning split
the shift either exchanges parity classes or preserves them. Thus

    E[W] = ab + r(2x−a)(2y−b).

For every r>0 the same strict improvements and optima survive in
expectation. Each favourable swap improves the pair's expectation by
at least 2r. The hardware result survives too. Other coprime splits
earn at most (1+r)ab, strictly below the best. Noncoprime half-lengths
visit at most ab cells, also strictly below the best.

At r=0 the winning split still maximises expected output but its tables
all tie. Phase retention is an input. With finite samples and trial
costs a small bias may be unusable. If balance is removed, lengths
15 and 19 with constant equal signs also fill the entire 144-contact
budget for m=8. If both mixer outputs are useful, all signs tie again.
If cells refill immediately, identical short alternating tables suffice.
The choice of budget matters too. A short exposure may end before
competing pairs revisit any cell.

## Verification

Lean checks eleven scalar results including the hardware bound, lcm
identity, equality conditions, swap incentives and random offset average.
The orbit argument and finite improvement proof are analytical. Python
enumerates 174,968 ordered hardware/table choices for m=1 through 4,
finding four winning choices at each size including left-right exchange.
It checks 95,808 parity-count states through m=64. This is a new contest.
The earlier closed path's travelling signal and the earlier triangle's
founder thresholds are not used here.
