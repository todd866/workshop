# Can a shared rhythm survive competition without fixing private motion?

[Lean](KitRescue.lean) · [Integer bounds and controls](kit_rescue.py) · [Independent starts](KIT_PILOT.md) · Predictive cancellation

A switch remembers which of two ports delivered the first pulse. Paying
for that switch is initially disadvantageous. Can a finite minority
survive long enough for better signalling to change the outcome?

In a constructed three-site example, starting with five payers in each
pool of 100 gives the following bounds on takeover of **both** pools.

| Learning opportunities per site between copying events | Lower bound by deadline | Upper bound even with unlimited time |
|---|---:|---:|
| Fixed initial tables | — | 0.1251% |
| 1 | 58.280% | 92.354% |
| 4 | 83.182% | 92.354% |
| 16 | 90.207% | 92.354% |

The lower bounds count only paths that also complete learning. Each
uses at most 3,000 proposals per site and 16,000 further copying events
per pool. The larger batches allocate more learning before each copying
event. These are bounds, so differences between lower bounds alone do
not establish a ranking of actual probabilities.

At full alternation both sites can continue to emit opposite signs.
The predictable difference makes the second output port useful. The
timing of public signals is locked. Their absolute signs and the paths
through private addresses need not coincide.

## What can the receiver learn from one trial?

Take the [two-port mixer](KIT_MIXER.md). The three sites on a path
have balanced cyclic sign tables of lengths 30, 26 and 22. Each contact
advances the two local indices by one. One fresh unit of fuel is
available per distinct address pair. A matched pair of signs sends that
unit to the sum port, a mismatch to the difference port. Both outputs
together conserve energy. A trial starts at independent uniform offsets.
At first the load uses the sum port. A sponsor pays for a switch that
uses whichever port received the first pulse for the rest of the trial.
The switch cannot recover a missed first pulse.

On a link of half-lengths a and b put h = ab. There are 2h contacts
before the pair of indices repeats. Let u and v be the sums of the signs
at even indices. Coprimality makes the orbit cover every address pair
of the initial relative parity. The number of matches is w = h ± uv.
Let d be 1 for a first mismatch and 0 otherwise. Gross work W is w if
d = 0 and 2h − w − 1 otherwise. Hence

    |W + d − h| = |w − h| = |uv|.

This score has known parity, the parity of h. An additive error strictly
below one unit in magnitude on the integrated reading leaves a unique
nearest integer of that parity. At one unit the rounding guarantee
fails. The first bit and the orbit length are exact. This does not
allow a separate one-unit error on every pulse.

A fixed sum port sees w and can learn the same magnitude. The advantage
of remembering d comes from routing future pulses. Averaging over
uniform offsets as in [the first-comparison calculation](KIT_PILOT.md)
gives mean work h without the switch and h + G with it, where

    G = u²v²/h − 1/2.

The fee is 1/2 per switched trial. The selected port contains a positive
even number of pulses before accounting for the possible first miss.
Thus 1 ≤ W ≤ 2h and even a sole payer can afford the fee from its half.

## Variation and learning

Each site starts with absolute bias one. It samples one plus and one
minus position uniformly and proposes swapping the entries. Compare the
old and proposed tables on the same incident link with the same neighbour
table, using one fresh trial of each. Offsets can differ. Keep a proposal
only if its decoded score increases. The neighbour's absolute bias is
nonzero since all half-lengths are odd. A strict increase therefore raises
expected switched output on every incident link. It leaves expected
passive output unchanged. This decision uses the known work formula.

One swap changes bias by at most two. A strictly improving swap cannot
reverse its sign. At absolute bias 1+2j the probability of advancing
one level is

    ((floor(a/2) − j)/a)².

There are floor(a/2) − j minority entries in each parity class.
Only swapping two such entries improves the score. Each site uses
independent proposals. Use the tables at the start of each proposal
round for its comparisons. The three absolute biases consequently
follow independent chains. No ordering of accepted moves can select
a preferred absolute sign.

Learning uses a shared site table, independent trial fuel and an
earmarked test budget of at most six full trials per proposal round.
A sponsor can be supplied for each comparison while all pools survive.
The two fixed-port tests would also suffice. There is no charge to one
type's reproductive yield for this common infrastructure.

## Competition and its limits

Each link has its own pool of N = 100. Set r = 1/100. At each copying
event sample one focal uniformly per pool. With probability r give its
partner the same sponsorship type, otherwise sample independently with
replacement. Either payer activates the switch. Divide gross work
equally and split the fee among payers only. The focal copies its type
to one uniform slot with probability equal to its realised net work
divided by h. The slot can be its own. All draws including starting
phases are fresh and independent between pools. The physical lottery
uses actual work. Only the learning readout is noisy.

With k payers and p = k/N the conditional mean payer and free-rider
yields and the two transition probabilities are

    D = h/2 + G/2 − 1/2 + (r + (1−r)p)/4
    F = h/2 + (1−r)pG/2
    P₊ = p(1−p)D/h                   P₋ = p(1−p)F/h.

The remaining probability holds k fixed. Both endpoints absorb. At
initial bias G = 1/h − 1/2 and D < F. At saturation G = h − 1/2 and
D > F at every interior count on these links. First copy with the
current tables, then allow a batch of B proposal rounds. End learning
on saturation, extinction of either pool, or the 3,000-round cap.
Copying continues with fixed tables. Missing the cap is discarded
only from the lower bound. Success requires takeover in both pools.

| Initial payers per pool | B = 1 | B = 4 | B = 16 | Eventual ceiling | Frozen tables, eventual chance (approx.) |
|---|---:|---:|---:|---:|---:|
| 1 | 6.754% | 15.386% | 20.948% | 23.762% | 0.004824% |
| 5 | 58.280% | 83.182% | 90.207% | 92.354% | 0.125019% |
| 10 | 87.669% | 98.242% | 99.391% | 99.616% | 0.522733% |

The batch columns give strict lower bounds. With one payer, even the
best case has a substantial risk of failure. With zero, recruitment is
impossible. No mutation recreates extinct payers.

## How the bounds are checked

For fixed G, the probability of eventual fixation is the increasing
function f with f(0)=0, f(N)=1 and successive increments in ratio
P₋(k)/P₊(k). The balance equation makes f harmonic. Positive transition
probabilities at all interior states give eventual absorption. The
product for the two initial rows gives the frozen control.

At both endpoints of the allowed G interval, the checker verifies
nonpositive drift of the saturated fixation function at each of the 198
interior link states. Each transition is affine in G. This proves the
upper comparison throughout the interval, by iterating the expected
value inequality and bounding the probability of fixation by each
deadline.

For the lower bound begin with the indicator of k = N and apply the
saturated transition operator backwards 16,000 times. Then, for each
earlier copying event, take the pointwise minimum of the two endpoint
operators applied to the preceding vector. Nonnegative probabilities
and affine interpolation give a lower bound for any intervening gains.

Pre-draw the proposal streams, continuing them virtually even after
extinction. The streams determine the magnitudes and hence the gains.
Conditional on those streams the two copying chains are independent
until a loss, which already precludes joint success. If the last site
finishes at proposal t, use the product of the two lower bounds for
ceil(t/B) earlier copying events. Average these products over the
finishing distribution. Ties go to the first site in path order.
The truncated distribution covers more than 0.999997 of the mass.
Transition probabilities and harmonic ratios are rational. Backward
vectors and arrival masses round down at scale 10¹⁸. Printed decimals
are for display. The asserted bounds use integers or fractions.

## How many private paths can give the same public pulses?

Here allow a larger class of routes **after** full alternation. Hold
the first addresses, centre path and entire alternating signal fixed.
The centre visits 26 indices cyclically. A leaf of length 2a uses
the required parity at every contact, leaving a choices. Each centre
residue recurs a times in 26a contacts. No fuel cell repeats precisely
when the leaf uses a permutation of its a choices for every residue.
This rule can be implemented with a local post count modulo 26 and
a separate order for each row. Knowledge of the centre period and
storage for the orders are supplied.

The first row has one entry fixed, leaving (a−1)! orders. The other
25 rows have a! orders each. For the two leaves together the count is

    14! · 10! · (15! · 11!)²⁵, strictly between 2¹⁶⁹⁵ and 2¹⁶⁹⁶.

This counts paths over each link's first powered orbit. Signal and
delivered work agree contact by contact. A leaf that repeats one
address of each parity emits exactly the same signs but visits only
26 distinct cells. With matching starts the long link then delivers
26 units instead of 390, and the short link 26 instead of 286.
With opposite starts subtract one unit from each corresponding total.
Forward and reverse cyclic address orders both achieve the full counts.

The comparison shows why private address diversity can matter to work.
The path count measures freedom in choosing a programme. It does not
show that the population evolves arbitrary permutations or generates
1,695 new bits. Even one short cyclic programme suffices. The example
preserves an observable period and permits other motion underneath it.
Avoiding frequency locking itself requires a different test.

## Can prediction let the system refrain from responding?

Consider a **separate** disturbance experiment on the mature link. Start
a fresh trial. The first comparison supplies a fair bit d that normally
stays constant. Let A be the spent first cell and B the fresh cell due
when the centre next returns, 26 contacts later. The two have the same
index parity at each endpoint. No intervening contact uses either cell.

With probability q ≤ 1/2 an external disturbance swaps the contents of
A and B and flips the relative sign of the intervening probe at contact
two. The swap bit z is independent of d. The raw sign comparison on the
probe is y = d XOR z. The receiver can apply a compensating swap before
drawing B. Both swaps are reversible given their control bits. Only the
unit at the last draw is scored. The probe loss, if any, is identical
across the three controllers.

| Controller | Rule for compensation | Mean last draw at q = 1/4 |
|---|---|---:|
| Respond to the raw comparison | Swap if y = 1 | 1/2 |
| Ignore the comparison | Never swap | 3/4 |
| Retain the expected comparison | Swap if y differs from d | 1 |

If the raw comparison keeps coming in high, the third controller
can leave the fuel alone. An unexpected **low** then causes it to act.
This is selective response to a change within an ongoing shared rhythm.

Let a and b be the probabilities of intervening on raw observations
zero and one, with no other cue. Averaging over d gives expected work

    1 − q − (1 − 2q)(a+b)/2 ≤ 1 − q.

Thus the disconnected control is optimal throughout the raw-only class.
The calibrated controller recovers z exactly. With baseline-error
probability e and additional cost c in units of the final draw, it
beats the best raw-only controller exactly when e + c < q. A calibrated
output port could already supply this comparison physically. A second
memory register is unnecessary in that case.

The relation between the fuel swap and the sign flip is an explicit
coupling assumption. If the wire directly reports z, immediate response
is perfect. If the disturbance never moves fuel, ignoring the signal
suffices. This experiment neither explains the origin of the coupling
nor establishes that the predictive policy invades in the copying game
above. It isolates a benefit of an internal reference without requiring
the public oscillation to stop.

## Scope and reproduction

Run `python3 -B kit_rescue.py` here with assertions enabled. It checks
130,656 starting pairs, small swaps and fixed-start path families, the
two full-size route controls, 891 sensor comparisons and the probability
bounds. Check
`KitRescue.lean` in a Mathlib environment. Lean verifies the score,
fee feasibility, error tolerance, orientation, transition comparisons,
row criterion, combinatorial arithmetic and predictive correction. The stochastic reduction
and its application to the numerical bounds are analytical and
computational.

The mixer is reversible with both outputs retained. Selection uses
ordered copying opportunities, fresh fuel and replacement of old types.
Neither that resource supply nor the learning algorithm emerges here.
A forward copying process is an assumption. These results concern
coordination within that process, leaving the origin of succession open.
