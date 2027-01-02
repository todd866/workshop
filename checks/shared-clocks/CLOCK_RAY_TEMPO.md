# Can competition for successful transmissions select a common beat?

[Beat geometry](CLOCK_RAY_VERNIER.md) · [Lean](RayTempo.lean) · [Exact contest](check_ray_tempo.py) · [Index](README.md)

In a finite contest, a group can acquire a common beat by retaining changes that deliver more pulses for the same resource budget. The winning speed is never specified. **All 729 initial speed assignments converge to one speed in at most 18 accepted changes** under the main phase preparation and continued trials of available changes. Let each part keep changes according to its own receipts and 15 mixed assignments become traps.

This selects a common **period** while sites keep distinct phase slots. The geometry of those slots is supplied. Changing it can preserve the global optimum while preventing local selection from reaching it.

## Resource rule

There are twelve sites on a ring. A site proposes at each zero crossing of its oriented relative beat. A proposal delivers one standard packet if every other beat at distance one or two is more than $1/100$ turn from its own crossing. Otherwise the packet is lost. Each site spends exactly 1,000 packets. The beats keep running and obstructing neighbours after their own counted packets run out. Compare successful deliveries per equal allocation. This is a collision model with fixed packet energy and no charge for waiting. It measures neither throughput per second nor net energy after oscillator upkeep.

Pair sites $(0,2),(1,3),(4,6),(5,7),(8,10),(9,11)$ into six modules in that order. Each module supplies one speed to both its sites. The allowed speeds are 100, 101 and 102 in common units. For the main preparation the oriented phase at site $i$ starts at $(1+2i)/6$ turns modulo one. Each variation copies the speed of one neighbouring module around the six-module ring. No new value is introduced. Re-evaluate from the same phase preparation. A candidate replaces the resident exactly when it delivers more packets. The comparison uses no frequency target or phase agreement bonus.

This fits RayVernier. Use alternating base factors 1.05 and 2.15. At sites $2,3,6,7,10,11$ add the corresponding module speed times $10^{-8}$. The differences two sites ahead are positive on the first member of each pair and negative on the second. Reverse the negative beat orientations. To realise the initial phases as site differences, the signed differences must sum to zero modulo one on each parity cycle. They do, so successive addition constructs the site phases. A change of speed preserves this phase feasibility.

## Why mixed speeds lose packets

Take an edge with unequal speeds $u,v$. Sample the second phase at successive crossings of the first. Modulo one the sequence is $x+k(v-u)/u$. Reflect if necessary, giving step $d=|v-u|/u$ in $[1/102,1/50]$. Any starting phase works.

For each of the next nine integers above $x$, round the number of steps to that integer to the nearest whole step. The result lies between zero and 999 since $9/d\le918$. Each miss is at most $d/2\le1/100$. These nine indices are distinct since a point cannot be within $1/100$ of two different integers. Thus each end loses at least nine packets. Every mixed ring has such an edge by connectivity. No mixed ring can exceed **11,982** deliveries regardless of phases. The actual best mixed count in the main preparation is **11,802**. All three single-speed rings deliver 12,000 since neighbouring slots stay one third of a turn apart.

If whole groups reproduce in proportion to deliveries with faithful inheritance and no mutation, the odds of mixed groups against perfect groups contract by a factor at most $11982/12000=1997/2000$ per generation when perfect groups are present. That argument alone cannot discover a missing speed arrangement.

## Discovery and conflict

The exact check builds every one-module neighbour-copy alternative. It uses integer remainders at crossing $k$ with phase numerators $p_i,p_j$ in sixths. The neighbour's phase numerator modulo $6u$ is

$$((6k-p_i)v+p_j u)\bmod 6u.$$

A bit mask unions the four vetoes so a lost packet is charged once. Every mixed assignment has a better neighbour under group accounting. Strictly increasing scores exclude cycles. Processing the 729 assignments in decreasing score order gives a longest improving path of 18 changes. No particular proposal order is required provided an available improvement is eventually tried. This bound counts accepted changes only.

Under individual accounting the changing module compares just its own 2,000 packets. There are **119** distinct directed changes that help the module and hurt its group. For example,

$$ (100,100,100,102,102,100)\to(100,100,102,102,102,100). $$

The changing module rises from 1,920 to 1,922 receipts. Total deliveries fall from 11,585 to 11,526. Fifteen mixed assignments have no privately improving neighbour. Removing terminal vertices repeatedly also excludes private improvement cycles in this finite graph. The two comparisons place selection at different levels. They do not model simultaneous bargaining over the allocation.

## Negative controls

Change the initial phases to $(1+si)/6$ with the same speed choices. Each row below covers 729 assignments. A mixed trap has no strict group improvement in one permitted change.

| Phase step $s$ | Common-speed deliveries | Best mixed deliveries | Mixed traps |
|---|---:|---:|---:|
| 1 | 12,000 | 11,764 | 4 |
| 2 | 12,000 | 11,802 | 0 |
| 3 | 0 | 0 | 726 |
| 4 | 12,000 | 11,802 | 0 |
| 5 | 12,000 | 11,764 | 5 |

At step three the two sites of each module always collide. At steps one and five a common beat is still best but some mixed groups cannot discover it through improvements alone.

Keep step two and allow speeds 100 and 200 instead. **All 64 assignments deliver every packet.** At a slow crossing a fast neighbour is an odd number of sixths from an integer modulo one. At a fast crossing a slow neighbour is at least a twelfth of a turn away. Equal-speed neighbours remain separated. Harmonic coordination can therefore remove the advantage of adopting a single speed.

## Scope and checks

~~~sh
python3 -B check_ray_tempo.py
file="$PWD/RayTempo.lean"
(cd ../../lean/mathlib && lake env lean -j1 -DwarningAsError=true "$file")
~~~

Four Lean lemmas cover the step bounds, the rounded crossing witnesses, distinctness and the scalar odds bound. Python exhausts the speed graphs and controls. The ring reduction and interpretation are written. This experiment supplies the module boundaries, finite speed catalogue, phase preparation, faithful trial copies and comparison rule. It does not derive spontaneous phase sorting, a reversible implementation of competition or selection for a unique universal frequency.
