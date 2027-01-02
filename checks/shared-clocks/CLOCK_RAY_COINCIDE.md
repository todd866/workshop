# Can sharing a receiver create a common clock without changing either local rhythm?

[One assembly](CLOCK_RAY_TRIP.md) · [Socket transitions](CLOCK_RAY_CLASP.md) · [Lean](RayCoincide.lean) · [Exact checks](check_ray_coincide.py) · [Index](README.md)

Two assemblies can acquire recurring joint registrations while each keeps its entire local timing law. Even with different release rates, one exact example raises the stationary probability of simultaneous readiness from 7.19% to 10.35%. The distinction lives in the relationship between the assemblies.

## What is shared?

Each assembly has four parts with two sockets each. Eligible free socket pairs on different parts bind at unit rate, excluding parallel bonds. Each bond releases at rate $r>0$. A complete loop $F$ registers at unit rate and restarts with an empty kit $O$. Use the seven states of the socket model linked above.

Choose a shared fraction $0\le u\le1$. When only one kit is ready it registers at unit rate. When both are ready, each has private rate $1-u$ and a single joint transition at rate $u$ registers both and restarts both. Binding and release events remain local.

For any function of just one kit the joint generator acts exactly as its original generator, since the two rates that reset a ready kit sum to one. Thus the projected Markov process has its original path law for any fixed initial marginal, including when the two kits have different release rates. Conditioning on a joint event can change what one sees.

Releases can empty both kits and bindings can construct any permitted pair. This finite irreducible chain has a unique stationary law. For $u>0$ the joint transition recurs with finite mean waiting time. Each occurrence starts both kits at $OO$, so the strong Markov property gives independent identically distributed intervals between successive joint events. These events provide a shared renewal clock if both receive them. There is no periodic drive. The receiver, continuous time and reset rule are supplied.

## Why joint readiness reinforces itself

Take equal release rates. Write $p$ for single-kit stationary readiness, also the registration rate $1/T(r)$ from the single-kit calculation. Write $P_t$ for the single-kit transition matrix. With row distributions and $Q_0$ the independent generator, only row $FF$ changes,

$$
Q_u-Q_0=u e_{FF}(\delta_{OO}-\delta_{OF}-\delta_{FO}+\delta_{FF}).
$$

Here $e_{FF}$ is the indicator column. Set $f=\pi_u e_{FF}$ for the stationary row $\pi_u$. Stationarity gives $\pi_u Q_0=-\pi_u(Q_u-Q_0)$. Independence under $Q_0$ then gives

$$
\frac{d}{dt}\pi_u e^{tQ_0}e_{FF}
=-u f [P_t(O,F)-P_t(F,F)]^2.
$$

The scalar on the left before differentiation starts at $f$ and tends exponentially to $p^2$. Indeed the independent chain has a positive transition matrix at unit time, hence contracts by a common positive mass. Integrating gives

$$
K=\int_0^\infty [P_t(O,F)-P_t(F,F)]^2\,dt,
\qquad f=p^2+ufK,\qquad J(u)=uf=\frac{up^2}{1-uK}.
$$

The integrand starts at one, so $K>0$. Taking $u=1$ gives $K<1$ since $p>0$. The fraction of each kit's registrations shared is $J/p$. It stays below one because states with just one ready kit have positive stationary mass.

For different rates the square becomes a product of two response differences. The sign argument needs separate justification. For rates $1/10$ and $1/16$ the exact stationary solves give $f(0)=0.07190204$ and $f(1)=0.10351150$ rounded, with all seven marginal probabilities unchanged on each side. This example shows compatibility with diversity. It does not show that diversity is optimal or that a population copies an attractor.

## Who pays for the channel?

Charge one work unit per actuation regardless of how many registrations it delivers, plus overhead $cu$ per unit time. At unchanged throughput the actuation rate falls from $2p$ to $2p-J$. The net saving is $J(u)-cu$. This is an assumed cost model, with no heat conversion inferred.

Since $J(u)/u$ increases strictly, every interior choice lies below the chord between the endpoints. Full sharing wins if $J(1)>c$, separate receivers win if $J(1)<c$, and the endpoints tie at equality. When $p^2<c<J(1)$, partial investment loses until $u$ crosses $(c-p^2)/(cK)$.

At $r=0.1$, $p=0.272096$ and $c=0.09$, break-even occurs at $u\approx0.60036$.

| Shared fraction | Joint rate | Joint share of each kit's registrations | Net saving per unit time |
|---:|---:|---:|---:|
| 0 | 0 | 0% | 0 |
| 0.25 | 0.019985 | 7.34% | −0.002515 |
| 0.50 | 0.043434 | 15.96% | −0.001566 |
| 0.75 | 0.071334 | 26.22% | 0.003834 |
| 1 | 0.105083 | 38.62% | 0.015083 |

Suppose participants pay $c/2$ even when unmatched and split the saving equally only when both participate fully. With probability $a$ match within type, otherwise at random. At participation frequency $x$ a participant meets another with probability $m=a+(1-a)x$. Its extra payoff is $(mJ(1)-c)/2$ against zero for nonparticipants. With a common baseline keeping fitness positive and proportional reproduction, an interior frequency grows exactly when $m>c/J(1)$, approximately 0.85646 here. A profitable pair can therefore fail to spread from rarity under random matching.

## Reproduction and scope

Run from this directory with Python 3.10+ and the repository Lean environment.

~~~sh
python3 -B check_ray_coincide.py
file="$PWD/RayCoincide.lean"
(cd ../../lean/mathlib && lake env lean -j1 -DwarningAsError=true "$file")
~~~

Python solves 22 rational 49-state balance systems, including 20 equal-rate cases. It infers $K$ from full sharing and checks the intermediate rates independently. Ten Lean results check the row algebra, square identity, scalar feedback solution and cost comparisons. The Markov projection, mixing, renewal and population arguments are written proofs. The model leaves open how a population could construct the channel itself or transmit an entire higher-order timing relationship.
