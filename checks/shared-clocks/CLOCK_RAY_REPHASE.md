# Can selection find both a common beat and its phase arrangement?

[Delivery contest](CLOCK_RAY_TEMPO.md) · [Beat geometry](CLOCK_RAY_VERNIER.md) · [Lean](RayRephase.lean) · [Exact checks](check_ray_rephase.py) · [Index](README.md)

The previous contest supplied the phase slots. Here both speeds and continuous phases can change. Start anywhere, including an arrangement that delivers nothing. In this model the probability that the incumbent shares one beat speed and delivers every packet exceeds **87% after 50 contests**. This allows one replacement in a hundred on average to ignore the score. With the identical variation process and automatic replacement, the probability of even sharing one speed is below **17.3%** after every contest.

The mechanism combines local copying, variation and selective retention. An offspring gets many changes before it faces the delivery test. We do not require every intermediate change to pay. The comparison is between groups with the same packet budget and the same opportunities to vary.

## What competes

Keep the twelve sites and six two-site modules of RayTempo. Speeds are 100, 101 or 102. For each site the first 1,000 positive crossings cost one packet each. A crossing delivers if every beat one or two sites away lies more than $1/100$ turn from zero. All oscillators keep running through the trial. Group score is total deliveries out of 12,000. There is no separate score for having the same speed.

Let $\psi_i$ be the site phase in turns. The oriented beat is $s_i(\psi_{i+2}-\psi_i)$ modulo one, where $s_i$ repeats $+,+,-,-$. Its speed is the positive module speed. The initial site phases are arbitrary. A perfect score forces one common speed by the nine-crossing obstruction in RayTempo. A common speed alone does not prevent permanent collisions.

## Repairing a jam locally

Call a site jammed if a neighbour within distance two has the same speed and their oriented phases are within $1/100$ turn. All 1,000 packets of that site fail. A mutation centred on $i$ adds $t$ to $\psi_i$ and subtracts $t$ from $\psi_{i+2}$, where $t$ is uniform modulo one. This shift is invertible given $t$ and preserves the phase sum. It changes the three oriented phases at $i-2,i,i+2$ by $-s_i(t,2t,t)$.

Exactly ten undirected interference edges touch those three sites. Every affected edge has a nonzero relative coefficient of $t$ since the two outer sites are four apart. On each affected equal-speed edge the chance of a jam after the move is $1/50$. A union bound gives at least $4/5$ chance that none are jammed.

On an unequal edge, at most 40 of the 1,000 packets in either direction can be vetoed, irrespective of phase. The reduced ratio denominator $q$ belongs to $\{50,51,100,101,102\}$. Each complete period samples an evenly spaced grid, giving at most $(\lfloor q/50\rfloor+1)\lceil1000/q\rceil\le40$ vetoes, including the last partial period. Count a packet lost on several edges only once. Clearing all touched equal-speed jams at a jammed centre recovers its entire 1,000-packet block before charging at most $10\cdot2\cdot40$ losses on touched unequal edges. Other equal-speed edges remain unchanged. Thus with probability at least $4/5$ this move gains **at least 200 packets**. This is a separate local repair result. The population algorithm below never needs to locate a jam.

## A candidate without prescribed slots

Copy the incumbent to form a candidate. Apply the following independent variation stages.

1. Make 48 local speed changes. Each time choose a uniform module. With probability $3/4$ it copies a uniformly chosen adjacent module on the six-module ring. Otherwise it draws uniformly from all three speeds, including its present one.
2. At each of the twelve centres independently, apply the opposite phase shifts above with probability $2/3$ using fresh uniform $t$. The shifts commute.

For the first stage let $P_n(g)$ be the probability of agreement after $n$ changes from speed vector $g$. Start with the agreement indicator. To obtain $P_{n+1}$, sum $P_n$ over the 12 directed copies with weight $9/144$ each and the 18 module resets with weight $2/144$ each. Integer recursion over all 729 states gives

$$0.17<\min_g P_{48}(g)\le\max_g P_{48}(g)<0.173.$$

The reset is important. With copying alone even the worst starting assignment has over 81% chance of agreement after 48 changes. The noisy comparison keeps testing whether selection can retain a useful arrangement.

For the second stage condition on the subset of centres that moved. Call an edge covered when at least one selected centre shifts its endpoints by different amounts per unit of its random turn. Conditional on coverage the relative phase is uniform, by conditioning on every other turn. On a same-speed candidate with all 24 edges covered the probability of no jam is at least $1-24/50=13/25$. Correlations between edges are allowed.

Distance-one edges have six possible covering centres and distance-two edges have four. The direct union bound gives success above $7/20$ at common speed. The exact check sums over all 4,096 subsets, weighting a size-$k$ subset by $2^k/3^{12}$. Crediting only fully covered subsets and multiplying by $13/25$ gives a sharper lower bound

$$6202768/13286025>0.466.$$

Hence from every incumbent, including after any previous history, a fresh candidate has probability at least $q=0.079$ of perfect delivery. No starting phase distribution is required.

## Selection versus exploration

With probability $0.99$ keep the higher score, retaining the incumbent in a tie. Otherwise accept the candidate unconditionally. A perfect incumbent stays perfect with probability at least $0.99$. An imperfect incumbent becomes perfect with probability at least $q$. Thus for incumbent perfection probability $p_n$,

$$p_{n+1}\ge q(1-p_n)+0.99p_n,\qquad
p_n\ge\frac{79}{89}(1-0.911^n).$$

At 50 contests this exceeds 87%. The bound concerns the incumbent at that contest, not permanent fixation. Under strictly selective replacement the probability of still missing perfection after 56 contests is at most $0.921^{56}<0.01$. Under automatic replacement, condition on any incumbent and use the upper speed bound of 17.3% directly. The survival difference comes from comparing delivered packets.

## Scope and reproduction

~~~sh
python3 -B check_ray_rephase.py
file="$PWD/RayRephase.lean"
(cd ../../lean/mathlib && lake env lean -j1 -DwarningAsError=true "$file")
~~~

Eight Lean lemmas check local shift algebra and scalar bounds. The Python script checks neighbourhood coefficients, grid counts, coverage masks, speed transitions and numerical inequalities with exact arithmetic. The probability argument and link to the previous crossing bound are written. Percentages are analytical bounds supported by enumeration.

The trial structure supplies group boundaries, an incumbent copy, independent draws, comparable budgets, and the ability to retain one of two preparations. The variation and comparison machinery costs no packets in the score. The result does not establish that this machinery forms spontaneously, that a common beat is necessary among harmonic alternatives, or that the winning frequency is unique.
