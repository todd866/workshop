# Can the exchange that pays for a shared clock also carry its signal?

[Previous model](CLOCK_RAY_RELAY.md) · [Lean](RayUnion.lean) · [Exact checks](clock_ray_union.py) · [Index](README.md)

A faster neighbour speeds a rotating group up. A slower one draws energy from it. Both encounters can send exactly the same energy into a collector. The direction of transfer at the group's shaft tells it which partner to connect to next.

In this example that distinction is worth the most **before the group has reserves**. When a pair of connections costs 0.99 units, nine consecutive decisions must be right to fund a tenth pair. A switch driven by the direction of the first exchange succeeds for every sequence. A switch with the whole past but a one-contact delay succeeds with probability at most **1/512** under independent fair inputs. After that, delayed feedback suffices indefinitely if fresh partners remain available. No fitness term rewards agreement.

## What the group can do

Start with one rotor with speed $u>1$. Measure angles in turns and choose units so that a rotor at speed $v$ has energy $v^2/2$. Each local transaction connects two more unit rotors, one after the other.

1. Pay $c$ up front to open both connections. The seed has exactly $c$ in its account. The only subsequent credits come from outgoing mechanical waves.
2. The first rotor runs at $u+a$, where $a$ is a fresh fair sign. On engagement the group experiences a torque. The second rotor is selected from two available ports, with speeds $u+b$ for $b=\pm1$. Commit once. No retry or sale of the unused option.
3. A responsive switch can use the sign of the torque at engagement. A delayed switch must commit without that sign, with no other information predictive of $a$. It can remember all earlier signs and actions. From a balanced start even the whole unsigned power trace in the first outgoing line gives no advantage. A separate view of incoming motion, timing correlated with sign, or an ability to try both ports would change this comparison.
4. Connect at the next coincidence of marks, at zero spring strain. An eligible rotor waits less than or equal to one relative revolution. The group mean lies strictly between the two supply speeds since the seed is still present. Thus each wait is finite for any initial phases. No common starting phase, external pulse train or fixed interval between transactions is required.

Here $u$ labels a prepared symmetric supply around the seed speed. The slow and fast supply ports are distinguishable. The switch need not count turns against a reference clock. The seed is a privileged starting site. The supply, gearing, routing possibilities and cash rule are assumptions. The signs describe energy flowing into or out of a moving shaft and imply no intent.

## Where the energy goes

An ideal differential exposes the mean of $m$ unit shafts. Use continuous lifts of the angles, agreeing at engagement. With old mean $q$, incoming angle $z$, set

$$Q=(m q+z)/(m+1),\qquad y=z-q,\qquad \mu=m/(m+1).$$

Kinetic energy separates into a free mean of inertia $m+1$ and a relative motion of inertia $\mu$. Further contacts act on $Q$ alone, so earlier relative motions can keep running. Equip $y$ with spring constant $\mu$ and an initially quiet outgoing line of impedance $2\mu$. For example a unit-speed string with tension and mass density $2\mu$ carries $y(t-x)$ for $0<x<t$ and zero beyond. Its boundary force is $-2\mu\dot y$ and its outward power is $2\mu\dot y^2$. With engagement speed difference $d$ and local age $t$,

$$\ddot y+2\dot y+y=0,\qquad y=d\,t e^{-t},\qquad \dot y=d(1-t)e^{-t}.$$

The group shaft initially receives power $2\mu\dot q\,d$. At balance $d=a$. In contrast, the wave power depends on $d^2$. Relative mechanical energy falls from $W=\mu d^2/2$ to

$$W(1-2t+2t^2)e^{-2t}.$$

This tail is positive at every finite age and tends to zero. Assume an ideal matched collector with finite travel delay, no reflection and unit conversion, crediting outgoing energy once. A nonzero tail matters at exact equality. A constant collection efficiency can instead be absorbed into the unit of account if the starter and fees are rescaled consistently.

After any finite run stops adding partners, all relative coordinates tend to zero. All shafts approach the same marked rotation modulo whole turns. Meanwhile every finite-age joint has $t=y/(y+\dot y)$ for $d\ne0$. The port alone misses the different ages of those contacts. This exact inversion becomes poorly conditioned at late times.

Reversing the spring and string motion would require incoming waves. An empty incident field, switches, the collector and the initial funding condition supply asymmetry. No microscopic reversibility theorem for this entire apparatus is claimed. The equations use physical time. A sequence of admissions is an internal order of events.

## The funding test

Let $s$ be the sum of all admitted signs. The mean speed is $u+s/m$. Write $H(m,s)=s^2/(2m)$ for the energy of mean drift in the frame moving at $u$. For a newcomer of sign $r$,

$$W(m,s,r)=\frac{m}{2(m+1)}(r-s/m)^2
= H(m,s)+\frac12-H(m+1,s+r).$$

The drift terms telescope. After $k\ge1$ pairs the limiting credit from all connections is $k-H(2k+1,s)$. After paying $kc$ from a starter account of $c$ plus those credits, **another pair can be paid for in finite time exactly when**

$$k(1-c)>\frac{s^2}{2(2k+1)}.$$

Indeed every finite collection falls short of its limit, and every strictly smaller target is eventually exceeded. Previous joints need not finish settling before the next opens.

Starting at $s=0$, taking $b=-a$ restores balance, returns one unit in the limit and keeps the mean speed at $u$ after every pair. Choosing $b=a$ returns just $m/(m+2)$ for this pair. The deficit is held in the moving group. It can become available again if the group can afford another pair. An early wrong turn can therefore strand a group despite its remaining energy.

## How long is a current signal essential?

Take $0<c<1$. Let $h$ count positive integers $k$ with $k(2k+1)(1-c)\le2$. These form an initial segment. Through pair $h$, any nonzero even $s$ stops the next payment. For each such pair there is exactly one successful sign for any precommitted choice, including one chosen from the whole history. Conditional success is one half, also for independent private randomisation. After $h$, it suffices to hold $|s|\le2$. Choose $b=-1$ when the previous $s>0$ and $b=1$ otherwise. From $s=-2,0,2$ this keeps the next sum in that set regardless of the new sign.

Thus the best delayed probability of **funding pair $n+1$** is exactly $2^{-\min(n,h)}$. A current switch can always succeed. It can even be disconnected after $h$ and replaced by the delayed rule. With independent symmetric sign errors of probability $e\le1/2$ in the first $h$ choices, following the reading and then switching to delayed control succeeds through that initial segment with probability $(1-e)^h$.

| Fee $c$ | Required balanced pairs $h$ | Best delayed chance to keep going past them |
|---|---:|---:|
| 0.25 | 0 | 1 |
| 0.90 | 2 | 1/4 |
| 0.99 | 9 | 1/512 |
| 0.999 | 31 | 1/2,147,483,648 |

At 0.99 the two sides of the cutoff give $9(19)/100=1.71$ and $10(21)/100=2.10$. At $c\ge1$ even a perfect switch cannot fund the second pair. If each sign is predictable from the past, the delayed device can match the responsive one. If only the unsigned reservoir is accessible, the two alternatives at balance are physically indistinguishable through that reservoir.

The switch can carry a positive price. For example, let the delayed design pay 0.99 per pair and the responsive design pay 0.995 including its switch. The latter still funds every finite prefix under perfect readings. This compares opportunities to expand with unrestricted waiting. It gives no throughput ranking, inheritance law or origin of the switch. Each successful group consumes more prepared rotors. No work is created from information.

## Reproduce

Run with Python 3.10 or newer in this directory. From a Mathlib project with Lean 4.36.0 use the absolute path to the Lean file.

```sh
python3 -B clock_ray_union.py
lake env lean -j1 -DwarningAsError=true /path/to/RayUnion.lean
```

[Python](clock_ray_union.py) compares 10,000 lab-frame balances with the relative formula, checks 50 exact fee boundaries and nearby values, optimises both strategies by finite recursion through 64 pairs at six fees, and enumerates 262,144 nine-choice schedule and input pairs.

[Lean](RayUnion.lean) checks 17 statements covering the relative solution and flux, positive tail, age identity, sign and energy comparisons, budget inequalities, delayed invariant and uniqueness in a forced binary tree. The gearing and string model, collector limit, cash induction, mapping to the tree, probability claims and phase convergence are written arguments. This is a constructed example of a resource transfer serving as a cue. It does not establish that all communication or intelligence began this way.
