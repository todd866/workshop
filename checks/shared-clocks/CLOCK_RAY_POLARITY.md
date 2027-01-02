# Can service competition select a shared period with staggered phases?

[Operating dynamics](CLOCK_RAY_BEATLOCK.md) · [Storage](CLOCK_RAY_DUTY.md) · [Lean](RayPolarity.lean) · [Checks](check_ray_polarity.py) · [Index](README.md)

With random operating phases and slightly different speeds, a connector that favours separation can sustain continuous service with probability at least one quarter. Opposite wiring and no connector both fail eventually with probability one. A costly connector can therefore invade under sufficient assortment. Random pairing can instead leave it stranded below a frequency threshold.

## Competition with the same inputs

Use the two duplicate links, filters, six stores and per-link incident power of RayBeatlock. Each link has operating phase $s_i$ measured in turns and an optional terminal of polarity $\sigma_i=\pm1$. Let $p_i=(\cos 2\pi s_i,\sin 2\pi s_i)$. A common elastic element takes displacement $\sigma_1 p_1+\sigma_2 p_2$. Its quadratic energy is

$$V=(K/2)|\sigma_1 p_1+\sigma_2 p_2|^2=K[1+\sigma_1\sigma_2\cos(2\pi(s_1-s_2))].$$

Equal polarity favours staggering and opposite polarity favours coincidence. Either absent terminal leaves $V=0$. These are alternatives in a supplied phase transducer. Neither terminal carries an absolute time signal. The same-polarity choice is arbitrary up to simultaneous reversal.

Here $K=10^{-9}$, one tenth of the previous example. Draw phases independently uniform and speed gaps independently uniform on $[0.00998,0.01002]$, independently of terminal type. Use the same draws across treatments. Either connected pair has mean initial elastic energy $K$ over these phases, though individual realisations differ. Equipment cost below includes an allowance for setup. No net work is drawn from the conservative coupling.

Reward one unit if the duplicate task has continuous coverage from time 35 through a deadline $L$. A link covers the task when all its port demands are met. No reward depends directly on angle or speed. Waiting until 35 allows filter and store recovery even from empty stores. Assume initial filter norms at most one. Early interruptions do not permanently disable the equipment.

## Bounds common to the three treatments

Write $a=512\sqrt2$, $J(d)=\pi(ad^2/4+d)$ and $H(J(d))=d^2/4$. The autonomous reduced dynamics obey $\dot s_i=d_i/[\pi(ad_i+2)]$, $\dot J_i=-\partial V/\partial s_i$. Total action fixes $2J(r)=J(d_1)+J(d_2)$. The conserved excess above $2H(J(r))$ is

$$E=\frac{(d_1-r)^2+(d_2-r)^2}{2(ar+2)}+V.$$

At entry $r$ lies between the gaps. Since $9<ar+2<10$, the first term is below $K/5$. Thus $E<2.2K$ always, the sum of squared gap deviations stays below $44\times10^{-9}$ and both gaps remain between 0.009 and 0.011. In particular $|d_1-d_2|<0.0003$. Each period lies between 2700 and 3200. For the lifted difference $z=s_1-s_2$,

$$|\dot z|=\frac{2|d_1-d_2|}{\pi(ad_1+2)(ad_2+2)}<1/300000.$$

### A late coincidence forces an interruption

Suppose $z$ is an integer at some time after 35. Wait until link one is next at integer phase after at least three more units. This takes at most 3203 units. On the six-unit interval centred there, its phase is within $6/2700$ of an integer. Link two is within $6/2700+3210/300000<1/60$ of an integer as well.

Both links are deep in free flight. From the specified readout in RayBeatlock, at offset $x$ from a free centre the mean input vector has norm $|\sin((\pi ad+2\pi)x/2)|$. Since $\pi(ad+2)<32$, it is below $16/60$ throughout. After the first three units the exponential filter of mean lag $1/\sqrt8$ has output norm below $16/60+e^{-3\sqrt8}<0.30$. Even all six full stores plus both inputs over the last three units give less than the energy needed for one task,

$$6(2/9)+3(0.30^2+0.30^2)<3(2/3).$$

### Which pairs avoid coincidence?

**Same polarity.** If initial $z$ lies within $1/8$ turn of opposition, $V\le(1-1/\sqrt2)K<0.30K$. Therefore $E<K/2$. The gap stays more than a third of a turn from coincidence and the [Beatlock coverage proof](CLOCK_RAY_BEATLOCK.md) applies for every deadline. This set has probability $1/4$. It is a sufficient set. The lifted phase difference stays bounded here, so the two operating cycle counts keep pace.

**Absent.** The two constant rates differ almost surely. The lifted difference passes integers arbitrarily late.

**Opposite polarity.** Fix total action and use $p=(J_1-J_2)/2$. The kinetic excess $D(p)$ is even and strictly convex since $H'(J)$ increases strictly with $J$. It has minimum zero at zero. The relative Hamiltonian is $D(p)+K(1-\cos 2\pi z)$ and $\dot z=D'(p)$. Above $2K$ the momentum keeps its sign away from zero, giving repeated full rotations. Between zero and $2K$ the allowed interval around integer $z$ has two turning points with nonzero potential slope. The compact regular energy curve consists of two momentum branches meeting at those points. Its nowhere-zero flow traverses it periodically, crossing the integer every circuit. The equilibrium and separatrix energies have probability zero by the continuous phase draw conditional on the initial gaps. Hence late coincidences occur almost surely. Exact opposition at equal speeds is a counterexample without the random-start qualification.

## When a terminal spreads

Let $P_L,Q_L,U_L$ denote the three success probabilities for same, opposite and absent terminals respectively. Then $P_L\ge1/4$ and $Q_L,U_L\to0$ by continuity of probability for decreasing survival events. In particular some finite deadlines suffice for strict separation. This argument does not give a numerical deadline.

Each equipped participant pays $c>0$ even if its partner is unequipped. Each receives the pair reward plus a common baseline greater than $c$. With probability $A$ pair with the same inherited type, otherwise pair randomly. Let $x,y$ be the two equipped frequencies. Relative to absence the expected excess for the first polarity is

$$[A+(1-A)x](P_L-U_L)+(1-A)y(Q_L-U_L)-c.$$

Exchange $x,y$ for the other polarity. Assume faithful terminal transmission, new independent mechanical starts and proportional reproduction by expected payoff. With one polarity initially rare among unequipped types, it invades for all sufficiently long deadlines if $A>4c$. For example $A=1/2$ and $c=0.10$ suffice. At random matching a lone rare type loses for every positive cost. With only that polarity and absence, growth requires $x>c/(P_L-U_L)$ once $P_L>U_L$.

When both polarities are present, the payoff difference is $(1-A)(x-y)(P_L-Q_L)$. For long deadlines and $A<1$, the commoner polarity has the advantage. The model selects compatibility without preferring a particular absolute sign. Equally frequent polarities tie. This is a selection result among supplied designs. The benefit of staggering comes from the service law, while the quadratic element, assortment, renewal of starts and terminal inheritance are assumptions. Finite populations, evolution of the element itself and emergence of chronology remain open.

## Verification

~~~sh
python3 -B check_ray_polarity.py
file="$PWD/RayPolarity.lean"
(cd ../../lean/mathlib && lake env lean -j1 -DwarningAsError=true "$file")
~~~

Nine Lean lemmas check displacement algebra, initial and trajectory bounds, coincidence and shortage inequalities, and selection comparisons. The phase portrait, probability limits and economic reduction are written. Python checks 2,904 rational payoff cases and 64 initial conditions per treatment at two step sizes. For each step size all 64 opposite and absent trials cross an integer in relative phase, as do four same-polarity trials. The free controls use the exact linear trajectory over 100 million time units. Connected trials integrate the reduced system for up to eight million units. These counts diagnose crossings. They do not estimate task survival.
