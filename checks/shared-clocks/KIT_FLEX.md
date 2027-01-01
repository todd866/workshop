# Can a shared clock win when either partner can run arbitrarily far ahead?

[Lean proof](KitFlex.lean) · [Exact checks](kit_flex.py) · [Earlier hard constraint](KIT_AXIS.md)

Two oscillators can keep making independent moves. Their interactions make large differences between their counts unlikely. Neither a maximum lead nor alternating turns are imposed. **With the same budget of transfers, both partners can eventually receive more usable stock than under a strict one-step limit on the lead.** One partner would still keep more by disconnecting. Which arrangement spreads depends on how many founders share the second partner's output.

The example also changes its prediction with the supply. In groups of three, the flexible rule beats independent operation after 38 transfers and loses after 40, at uniform channel weights. Small changes in the weights leave a wider transition interval. In groups of two it wins at both lengths.

All comparisons are of expected receipts. These are statements about a specified stochastic system, including its preparation and reproduction rule. They do not identify the clock of spacetime or establish how the hardware first appeared.

## What changes in a single interaction?

Place two adjacent stacks of unit packets at each of two sites. Both sites start with $M$ input packets and $M$ output packets. Write $x,y$ for their respective net changes in output. Count a transfer in either direction as one use of the substrate. Each site has $2M$ packets throughout. Every input packet at site 1 has one possible internal label, and each output packet has five. At site 2 the respective numbers are two and one. Labels have equal energy.

A transfer converts the top input packet into an output packet, or does the inverse. Output slots sit beside their counterparts at the other site. When **both** slots at the same depth are occupied, the joint packet pair has eight possible internal states. A new joint state is chosen whenever a pair is completed. Breaking it removes that label. Hence the number of joint labels in a configuration is determined by $M+\min(x,y)$. A site needs only to test occupancy opposite the slot it is filling or clearing. No one consults a time index or a difference counter.

Every microscopic edge has its reverse. A move that removes a label has several possible predecessors when we look only at its result. This is a reversible graph with reciprocal edge weights. It is not a claim that the projected random transition is a bijection. At fixed heights the number of microscopic configurations is

$$
5^{M+x} 2^{M-y} 8^{M+\min(x,y)} .
$$

Start with any labels in the middle layer. Each site may carry any finite number of rotors, with independent initial phases and different angular increments. For a transfer at that site rotate by those increments, or by their negatives on retraction. Choose an adjacent microscopic state with probability proportional to the contact weight on the edge. The same weight applies on reversal. For example one can use

$$
g_e=999+\tfrac12 |e^{i\phi_1}+e^{i\phi_2}|^2=1000+\cos(\phi_1-\phi_2)
$$

with the phases evaluated at the endpoint before the corresponding **advance**, including for a retraction. Each angle may itself be an integer combination of several local phases. This modulates opportunities for transfer without changing packet energies. We allow any factors between 999 and 1001. The main bounds even allow nonreciprocal choices in that interval. The reversible example uses reciprocal ones.

Here are the move counts before weighting. Each entry counts actual microscopic neighbours. When $x>y$, only the second site would complete a pair by advancing. Either retraction can choose any input label of its own type.

| Arrangement | $x+1$ | $x-1$ | $y+1$ | $y-1$ |
|---|---:|---:|---:|---:|
| Independent, or linked at equal heights | 5 | 1 | 1 | 2 |
| Flexible with $x>y$ | 5 | 1 | 8 | 2 |
| Flexible with $x<y$ | 40 | 1 | 1 | 2 |

The **independent** alternative lacks joint labels. The **strict** alternative has the same labels as the flexible one and blocks moves beyond $|x-y|=1$. Every two strict transfers return to equal counts, possibly by undoing the first. The restriction is on counts, and implies no equality of physical angles. At a tie either site can lead.

The stochastic rule chooses an order among possible transfers. It can be realised by competing exponential contacts, with no need for any site to see the jump number. We compare after $N$ actual transfers with $M>N$, so no stack endpoint is encountered before the comparison. This is an external budget for comparing resource use. It gives no site a schedule. A model charging for seconds, blocked requests or installing the junction can rank devices differently. The prepared stacks provide an entropy gradient. At stationary equilibrium on a finite closed weighted graph detailed balance gives zero net current.

## What keeps the counts together?

At a nonzero gap the chance of moving further apart is at most $11/25$ throughout the allowed range of weights. For example when the first site leads the bound follows from $7(1001)/(7(1001)+9(999))<11/25$. The other side has only 2 outward against 42 inward channels. At zero the next step always separates them.

Write $D=|x-y|$. In the unbounded interior model, from any finite starting discrepancy the expected number of transfers until agreement is at most $25D/3$. Indeed, before the first meeting the expected decrease is at least $3/25$. Stop at the meeting or after $n$ transfers, sum the inequalities and let $n$ grow. Repeat after each separation. For finite stacks the same argument bounds the chance of missing a meeting over a window that stays interior.

Starting equal, at **every fixed transfer number**,

$$
\Pr(D\ge k)\le (11/14)^{k-1}\quad(k\ge1),\qquad \mathbb E D\le14/3 .
$$

To see this, start an auxiliary walk $W$ in the geometric law with ratio $11/14$. At each move add one with probability $11/25$, otherwise subtract one, clipping at zero. Adjacent probability flows balance, so this law is stationary. With the same uniform random draw for both walkers, every outward move of the nonzero gap is an upward move of $W$. Hence $D\le1+W$ persists even through zero.

Nevertheless the unlimited system **almost surely exceeds every fixed lead**. Every finite string of advances by the same site has a uniform positive conditional chance. Starting at repeated meetings, try such strings on disjoint blocks. The failure probability decays geometrically in the number of trials. This is a distinction between a bound at each specified reading and a bound that holds forever along a path.

### Do the phases collapse too?

A common count can coexist with arbitrarily many independent initial phases. In the interior limit let the vector of all turn increments in turns, together with 1, be rationally independent. At a meeting with $x=y=j$ the whole phase vector is $\phi^0+j\alpha$ modulo one. These meeting states visit every open phase box infinitely often almost surely, even with the permitted feedback.

By [irrational rotation on a torus](https://www.math.uni-bonn.de/ag/ana/WiSe1516/multiple_recurrence/ergodic-theory-lecture-notes.pdf#page=15) every start has a positive shift into that box. Compactness gives a finite uniform bound on the required shift by taking a finite subcover of the translated boxes. From a meeting, a bounded number of alternating advances can realise that shift, with uniformly positive probability. Retry after disjoint blocks at later meetings and apply the argument to a countable base. This proves density, without asserting uniform sampling under feedback. The angular freedom is supplied in the initial conditions. It is not created by the process, and the reachable set from one preparation remains countable.

For a phase record of the common count, take the local angular readouts $\theta x,\theta y$ modulo $2\pi$. Their mean phase difference in chord distance is at most $14|\theta|/3$ by the gap bound. The readout convention is supplied. The private phases may use unrelated turns.

## Which group grows?

Let $X,Y$ denote expected **net** output per transfer for the two sites of a founder. Keep the first stock private and divide the second equally among all $f$ founders. Physical receipts include both initial stocks, a common offset. The following rates are for constant weights, with the stock enlarged as needed to compare longer windows.

| Rule | First site | Second site |
|---|---:|---:|
| Independent | $4/9$ | $-1/9$ |
| Strict, even budget | $323/1134$ | $323/1134$ |
| Flexible, limiting | $19/64$ | $19/64$ |

The first two rows follow by counting one move and two moves respectively. The next section derives the third. The second site's output changes sign when the pair links. The first sacrifices private output by participating. Reversal of either transfer is possible at all interior states where the forward edge exists.

Draw $f$ founders independently per group from a large population. Each founder carries one pair, whose wiring copies faithfully in proportion to total receipts. For two types let $a,b$ be the differences in their first and second net rates and let $z$ be the population fraction of the first type. In output units per transfer, a group with fraction $U$ gives a founder of indicator $I$ the baseline plus $aI+bU$. Thus

$$
\bar w\Delta z=(a+b)\operatorname{Var}(U)+a\,\mathbb E[U(1-U)]
=z(1-z)(a+b/f).
$$

We used $\operatorname{Var}(U)=z(1-z)/f$. The terms compare groups and compare founders inside each group. Equivalently, conditioning on one's own type changes only one's own contribution to the pool. This also ranks types in a mixture of all three by $X+Y/f$. This compares population expectations, without guaranteeing an outcome for a small random population.

Against independent operation at constant weights the flexible advantage tends to $65/1152$ for two founders and $-5/432$ for three. **No term pays for agreement or penalises a lead.** Success depends on which packets arrive where. The mechanism assumes paired output slots with extra internal states, the value of output relative to input, the resource window and copying. These assumptions are doing physical and evolutionary work. In particular a benefit from joint labels is possible even at constant contact weight, so this example does not require interference.

### The finite theorem

[KitFlex.ranking](KitFlex.lean) proves the following for every even $N\ge65{,}536$ starting with equal heights. Each rule may have different, arbitrarily varying contact factors between 999 and 1001. The flexible pair beats the strict pair on **both** outputs. Relative to independent operation the first output falls and the second goes from negative to positive. The flexible rule wins with two founders and loses with three. Since the shared difference is positive, increasing the number of founders further can only hurt the flexible rule in that comparison.

The key calculation is a corrected count, in units of $1/128$,

$$
 Z(x,y)=
 \begin{cases}
 80x+48y & x\ge y,\\
 45x+83y & x<y .
 \end{cases}
$$

At constant weights the expected change of $Z$ is 38 at **every** state. For example at equality the changes are $80,-45,83,-48$ with weights $5,1,1,2$. Direct row inequalities give $38-1/4\le\mathbb E[\Delta Z\mid x,y]\le38+1/4$ throughout the allowed weight box. Also $\mathbb E[\Delta D^2\mid x,y]\le1$ and $|Z-128x|,|Z-128y|\le83D$. Since $498D\le D^2+62001$, iterating the two upper bounds for $\pm6Z+D^2+62001$ gives

$$
 |X-19/64|,\ |Y-19/64|\le (5/2+62001/N)/768 .
$$

Lean proves these inequalities by induction on the actual expected-receipt recursion. The proof uses error at most $1/200$ for each flexible rate and $1/400$ for each independent and strict rate. The strict calculation considers all four intermediate states separately. The policies may depend on the remaining horizon and current heights, which includes fixed initial phases evolving by signed turns. Even if microscopic labels affect rates, conditional averaging at each depth and height still gives a feasible row. Indeed a convex mixture of normalised rows is a normalised row obtained by averaging the factors with coefficients proportional to the mixing probabilities divided by the row masses. At a strict intermediate state one may also condition on the first step.

In the unbounded model, fluctuations of $Z$ about the sum of its conditional increments are sublinear almost surely. For example bounded martingale differences have variance of the partial sum at most a constant times $n$ by orthogonality. Chebyshev and summability along $n=k^2$, then bounded increments between squares, prove the claim. The geometric tail gives $D/n\to0$ almost surely. Both net counts therefore advance at least $(38-1/4)/128$ per transfer in the limit inferior, despite repeated reversals. At constant weights both rates converge to $19/64$. The selection of a useful positive output and the prepared multiplicities break the directional symmetry in this model. A permanent irreversible register would require a further mechanism.

### How long is long enough?

The stronger geometric tail gives a shorter **analytical** threshold. For $N\ge400$ each flexible rate is within

$$
1/512+83(14/3)/(128N)
$$

of $19/64$. At $N=400$ this plus $1/400$ is already strictly below $19/64-323/1134$. For the three-founder comparison use $128(x+y/3)-4Z/3\le128D/6$, by the two definitions of $Z$. The total possible increase over the limiting margin is at most

$$
\tfrac43(1/512+1/400)+14/(18N)<5/432.
$$

The two-founder and private signs follow directly from the individual bounds.

For shorter budgets [the checker](kit_flex.py) computes worst-case intervals for each expected linear combination. Track the signed gap and remaining budget. For each permitted move add its immediate reward to the future value at the next gap. A ratio of affine functions with positive denominator takes its extrema on the row box at corners, by varying one coordinate at a time. Enumerate all 16 corners. Round lower bounds down to multiples of $10^{-14}$ after every move, and upper bounds up by negating the reward. This covers an adversary choosing fresh weights at each state, a larger class than reciprocal phase feedback. Comparing different policies by their separate worst cases is conservative.

| Even budgets from 2 through 400 | Constant weights | All permitted feedback |
|---|---|---|
| Flexible beats independent at two founders | All | All |
| Flexible beats independent at three founders | 2 through 38 | Guaranteed 2 through 34 |
| Independent beats flexible at three founders | 40 onward | Guaranteed 46 onward |
| Flexible beats strict on both individual outputs | 188 onward | Guaranteed 198 onward |

The remaining even budgets from 36 to 44 at three founders are unresolved by the uniform bounds. At $N=32$ the advantage lies between 0.00066 and 0.00281, and at 64 between −0.00464 and −0.00250. The competitive reversal precedes the point where both receipts exceed the strict comparator. The blanket signs from 198 onward combine the checks through 400 with the analytical bound above. The Lean theorem has its own larger threshold.

## Does greater freedom always help?

No. Generalise the output and input label counts to $(p,q)$ and $(t,u)$, and the number of joint states to $r$. Use uniform edge weights. Set

$$
A=p+u,\quad B=q+rt,\quad D=t+q,\quad E=u+rp,\quad J=rpt-qu.
$$

Here $D$ denotes a channel count. Assume $A<B$ and $D<E$. These are the two inward drift inequalities. They do not imply $J>0$. Counts can stay together while retreating.

Consider a trip from equality until the next equality. Its first direction is positive with probability $A/(A+D)$. On that side, conditional on moving outward the expected change of the first output is $p/A$. Conditional on moving inward it is $-q/B$. Each outward crossing is paired with an inward crossing. Thus the expected first receipt per move on these trips, defined as expected total receipt divided by expected length, is $J/(2AB)$. The negative side gives $J/(2DE)$. The second output has the same full-trip gain.

If the positive lead is capped at $k\ge1$, the expected number of outward crossings conditional on a positive trip is

$$
S_k(A/B)=1+A/B+\cdots+(A/B)^{k-1}.
$$

The first outward crossing occurs once. At each next depth, the expected outward count is the inward count there times the outward to inward odds, and each inward count equals the outward count one level earlier. Finite caps give finite mean return, and without a cap the inward drift gives finite mean return as above. Write $S_\infty(z)=1/(1-z)$. With a negative cap $l$ the limiting per-site receipt per transfer is

$$
\frac{J}{2}
\frac{U/(AB)+V/(DE)}{U+V},
\qquad U=A S_k(A/B),\quad V=D S_l(D/E).
$$

This follows by taking the ratio of the sums of rewards and lengths over independent successive trips. The last incomplete trip is negligible since independent identically distributed integrable lengths divided by their index tend to zero almost surely, by summing the tail probabilities. Bounded receipts per transfer give convergence of expectations too.

For symmetric caps $k=l$ the sign of the improvement on raising the cap is the sign of

$$
J(AE-DB)(DE-AB).
$$

Indeed the ratio of the two partial geometric sums is a weighted average of the successive powers of $(A/B)/(D/E)$. If the two sites have identical alphabets all symmetric caps give the same limiting receipt per transfer. With $(p,q,t,u,r)=(2,1,1,3,5)$ the strict comparator beats unlimited flexibility despite positive common output. Charging by elapsed time would require a separate analysis.

For the main example $(5,1,1,2,8)$ every increase of a symmetric cap improves the limit. **An asymmetric rule does better still.** Let the first site lead without restriction and the second by at most one. Its rate is $418/1407$, just above $19/64$. This assigns different privileges to the ports. The unrestricted rule is consequently not optimal over all possible wiring. The parameter example was selected by searching small integers for a reversal between two and three founders. Counts in a parameter grid are not frequencies in nature.

## Reproduction and scope

The Python checker enumerates 2,247 complete microscopic states and 6,486 undirected edges for capacity two per site. It checks both directions and the projected multiplicities. It compares the closed form and trip calculation on 42,140 inward-drifting tuples with all five integers from 1 to 9. Among positive-output tuples the flexible alternative beats, ties and loses to the strict one in 21,032, 1,206 and 16,098 cases respectively. It also runs the finite comparison for every even budget through 400, both at constant weights and over the feedback box.

The 20 Lean results check the three receipt recursions, finite comparison, local inward probability bound and scalar selection identity. The graph interpretation, density, hitting arguments, stationary comparison, stronger threshold and population assumptions are separate from those formal results. In particular the model supplies adjacent compatible slots and the ability to copy wiring. It does not show spontaneous assembly of these ports out of unrelated material, a preferred frequency, emergence of a unique first event or indefinite work from a closed finite system.

Use Python 3.10 or newer. Run the Lean command in an environment with Lean 4.36.0 and Mathlib at `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`, passing the source by path if needed.

```sh
python3 -B kit_flex.py
lake env lean -j1 -DwarningAsError=true KitFlex.lean
```
