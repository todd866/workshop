# Can remembering a failed exchange spread without a shared clock?

[Selection inequalities](KitForecast.lean) · [Exact group computation](kit_forecast.py) · [Memoryless bound](kit_blind.py) · [Previous handshake game](KIT_GAME.md)

A local warning can pay for itself even though widespread adoption
reduces average yield. This example removes the advance readiness
message. It retains independent uniform contacts on a triangle and the
previous kit inventory. It assumes local succession and a prepared empty
start. No site sees global encounter numbers.

## How a warning works

At each encounter both ends decide simultaneously. They learn afterwards
whether their own receipt was solo. A greedy site always takes when able.
A forecasting site does the same with one exception. When a solo receipt
completes a kit, remember which neighbour failed to take. If the very
next local contact is with that neighbour, skip it. Clear the warning
at the next local contact unless a new qualifying receipt replaces it.
Thus empty inventory has three versions, clear and two warning directions.

Against two greedy neighbours the named neighbour was blocked. Conditional
on meeting it again next locally, with probability 2/3 no unseen edge
has occurred and it is still blocked. Otherwise it has freed the slot.
With contact price 3/2, each paired receipt nets 1/4 and a solo nets
−1/2 to its recipient. The immediate expected return from taking on
that repeat is −1/4. The long-run comparison below includes the inventory
consequences. Mixed populations can generate false warnings by refusal.

## Is simply skipping enough?

Consider one mutant with two greedy neighbours. Allow any symmetric
stationary rule using only own inventory and contact side with fresh
randomness. Take with probability b when empty and a when completing,
and never when full on that side. Its long-run expected net yield is
at most 7/225. The warning rule earns 37/1089 before fees.

For the proof, keep only the mutant's signed inventory and that of its
clockwise neighbour. The third site never changes either decision,
so these nine states close. Score only the clockwise link at four times
actual reward. By reflection the total mean is half that scaled mean.
Solve the nine gain equations with bias zero at (−1,−1). Cramer's rule
gives total mean N/D with N the gain-column replacement determinant and
D twice the system determinant. As in the handshake game, summing the
bias differences proves the mean claim without a mixing assumption.

Each of six nonempty rows is affine in a and each of three empty rows
affine in b. Expand both determinants by row multilinearity, choosing
the zero or one endpoint in each row. Group the 512 choices by numbers
i,j of high endpoints. The weights are

    a^i (1−a)^(6−i) b^j (1−b)^(3−j).

The exact check finds all 28 coefficients nonnegative for D and 7D−225N.
The (6,3) coefficient of D is 4050, proving positivity when a,b > 0.
If either is zero at most one input can be taken from empty start.
Greedy attains equality. This excludes random thinning in this class.
It leaves asymmetric rules, other sensors and other memory schemes open.

## Who benefits?

Charge a fixed overhead 1/10000 per forecasting site per group encounter,
including idle encounters. This accounting assumption requires no counter
in the controller. Mean payoffs before the fee are

| Forecasters | Forecast | Greedy |
|---|---:|---:|
| 0 | — | 7/225 |
| 1 | 37/1089 | 811/27225 |
| 2 | 4009514/124411887 | 3529415/124411887 |
| 3 | 377/12407 | — |

The Python certificate checks 2,976 gain equations across all eight
assignments. One input earns one unit before charges. Scoring completed
kits instead changes cumulative reward by at most one per site.

Use the previous proportional copying rule with founder-cloned group
fraction r, otherwise independent draws at forecast frequency p. Define
d_i as forecast payoff with i other forecasters minus greedy payoff
with i other forecasters, before fees. The selection advantage is

    (1−r)[(1−p)² d₀ + 2p(1−p)d₁ + p² d₂] − r·2024/2791575 − 1/10000.

All payoffs are positive. Under random grouping the predictor spreads
from every interior frequency to fixation. Yet the all-forecast group
earns less per site than the all-greedy group even before fees. At
r = 4/5 the predictor disappears from every interior start. At r = 3/4
the advantage changes from positive to negative at a unique interior
frequency between 0.34079974 and 0.34079981. This is a fixed point of
proportional copying. The sign test alone does not exclude overshoot.

Lean checks six scalar results including strict decline and uniqueness
given the coefficients. Python verifies the coefficients independently
of Lean with exact fractions. The warning policy is inherited, with
no learning of its rule. The fee is illustrative. This is selection of
a short predictive memory within a specified contest. Neither reversible
implementation, bounded record skew nor emergence of chronology follows.
