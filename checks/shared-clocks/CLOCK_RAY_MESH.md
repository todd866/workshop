# Can local oscillators assemble a shared clock by exchanging connections?

[Selection and survival bounds](CLOCK_RAY_LINKS.md) · [Underlying oscillator population](CLOCK_RAY_FLUX.md) · [Lean](RayMesh.lean) · [Exact checks](check_ray_mesh.py) · [Index](README.md)

**Two groups can have the right parts and still be unable to assemble them.** In this model six rotors control nine local exchanges. A relationship among four switches determines whether an arrangement can change into another. Every observation of up to three positions can have the same history in two populations, even though only one population can assemble all nine links by exchange.

The earlier model supplied a distribution of exchange instructions. Here the exchange comes from local oscillator phases. Repeating it also exposes a limitation. Unequal speeds alone do not guarantee new arrangements.

## Two founders and six actuators

Keep [RayLinks](CLOCK_RAY_LINKS.md) unchanged after assembly. Two founders start with clear oscillator wiring. At each of nine positions exactly one founder has local feedback and the other pools its slice of energy. Write the first founder's settings as a three-by-three binary array $X$, with 1 for local feedback. The second founder has the complement. Compare

$$A=\begin{pmatrix}1&0&0\\1&0&0\\0&1&1\end{pmatrix},
\qquad B=\begin{pmatrix}1&0&0\\0&1&0\\1&1&0\end{pmatrix}.$$

Both pairs split their links four and five. The three rows even have the same individual counts in both examples.

At each row and each column put a rotor with its own local phase reference. One half-turn selects exchange and the other selects no exchange. For instance, compare powers proportional to $1+\sin\theta$ and $1-\sin\theta$ at two interference ports. Adopt a half-open convention on the boundary. Each actuator applies its decision once to its three positions. With row signs $r_i$ and column signs $c_j$, the resulting first array is

$$Y_{ij}=X_{ij}\oplus r_i\oplus c_j.$$

An exchange swaps real settings between the founders. At the bit level this complements the cell. Two exchanges cancel, all six operations commute and replaying the same commands restores the starting pair. This reversibility concerns routing. The signs or the rotor states must remain available for reversal. Sensing, storing and issuing commands are not shown to be thermodynamically reversible.

There is no master frequency or privileged actuator. A trial still needs a contact, a consistent sign across the three positions served by each actuator and a way to know when all six commands have arrived. Evaluate the result only after the trial. Intermediate states during the swaps are not candidates for release.

## A four-position obstruction

The XOR of the four corners of any rectangle stays constant. Each row or column operation changes zero or two of them. Conversely, if all such parities vanish then

$$X_{ij}=X_{i1}\oplus X_{11}\oplus X_{1j}.$$

Use the first column as the row commands and the first row relative to its first entry as the column commands. This clears every cell. Complement the row commands to fill every cell instead. Applying this argument to the XOR of any two arrays gives a complete reachability criterion.

A has vanishing parities. B has odd parity on rows 1 and 2, columns 1 and 3. No choice of frequencies, number of trials or order of intact row and column operations can remove it. A single exchange confined to an individual cell can change the parities and invalidate the obstruction. Among all 126 four-link arrays, 9 can reach a uniform array, 81 can get within one cell and 36 can get only within two.

## What can three positions tell us?

At a fresh contact with independent uniform initial phases, the six signs are independent fair bits. For any fixed set of at most three cells, the corresponding edges between the row and column vertices form a forest. The smallest possible cycle has four edges. Assign vertex bits recursively from the roots so their XOR across each observed edge equals the difference between A and B at that cell.

Shift the corresponding initial rotor phases by half a turn. This preserves their joint law and flips precisely the chosen vertex bits **at every trial**, provided each phase advances independently of its initial offset and trial times are unchanged by the shifts. The two arrays now agree on the observed cells for the entire sequence. Thus their unrestricted sequences of completed trials have identical laws on each such subset. The argument covers fixed rotor advances and the reset between attempts described below.

This statement concerns post-exchange cells. It does not hide the initial arrays, actuator signals, intermediate steps, the release decision, or the time at which the experiment stops. The latter can itself convey the missing global information.

## One exchange and its population consequence

There are 64 sign choices. Both signs of all six actuators can be reversed together without changing a single cell. Count the first founder's final links.

| Count | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 |
|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| A | 2 | 0 | 0 | 12 | 18 | 18 | 12 | 0 | 0 | 2 |
| B | 0 | 0 | 6 | 14 | 12 | 12 | 14 | 6 | 0 | 0 |

Send the pair straight into the previous low-density branching experiment after one trial. Keep its 640-contact limit, memory survival of 0.99 per contact, maintenance cost of 3.5 per local selector per bid, birth mutation probability 0.001 and continuing supply of fresh sites. The single exchange is unpriced here. No later exchanges occur.

With nine links, one founder has survival probability at least 0.004. With $k<9$, survival requires reaching nine at some birth. If $h_i$ is the earlier upper mean at level $i$, the probability is at most

$$U_k=\prod_{i=k}^{8}\frac{h_i(9-i)}{9000(1-h_i)}.$$

This bound counts first crossings starting at each level, allowing all downward moves. The earlier proof and the assumptions behind the mean table are needed. For a pair use $U_k+U_{9-k}$ when neither founder has nine.

A therefore gives at least $(4/64)0.004=0.00025$ probability of indefinite survival. For B the count table and the crossing bounds give less than $0.00001122$. The lower bound for A exceeds **22 times** the upper bound for B. The ratio is large because the absolute probabilities being compared are small. The parity obstruction applies to the assembly stage only. Mutations later can escape it.

## Repeated exchange without a simultaneous update

For another trial, undo the previous six commands, retain the same starting array and advance each local phase. Each actuator can finish and wait. The trial index counts completed handshakes. There need be no shared duration. A local rotor advancing by $\alpha_i$ turns in its active interval uses sign

$$s_i(n)=\lfloor2(\phi_i+n\alpha_i)\rfloor\bmod 2.$$

* **A failure.** Taking each next half-turn crossing as the next local command flips all six signs together. The mask repeats forever, even with six distinct speeds.
* **A finite guarantee.** Set $\alpha_i=2^{-(i+1)}$ for $i=0,\dots,5$. For any starting phases, all 64 sign vectors occur in the first 64 trials. Put $a_i=\lfloor2^{i+1}\phi_i\rfloor$. The sign is $\lfloor(a_i+n)/2^i\rfloor\bmod 2$. Any two trial indices differ by $2^i$ times an odd integer for some $i<6$. That sign must flip, proving injectivity. The frequency ratios are designed. No one rotor needs to read another's phase.
* **An aperiodic example.** Take $\alpha_i=\log p_i/\log17$ for $p_i=2,3,5,7,11,13$. Unique factorisation rules out every nonzero integer combination of these advances being an integer. Every sign vector is eventually visited from every starting phase, as shown below. This supplies no useful short deadline and gives no reason for natural selection to prefer primes.

For the last claim, choose signs $\epsilon_i=\pm1$ favouring a desired half of each circle. Use the trigonometric polynomial
$$G(x)=\prod_{i=0}^5[(1+\epsilon_i\sin(2\pi x_i))/2]^{32}.$$
Outside the desired open box it is at most $2^{-32}$. Its constant coefficient is $(\binom{64}{32}/4^{32})^6>2^{-32}$ by the cosine power expansion. Along the orbit every nonconstant Fourier term has average tending to zero by the finite geometric sum formula. The limiting average exceeds the outside bound, forcing a visit. This proof also works for any advances with the same integer independence.

## A resource-triggered stopping rule

Give each founder a separate preview load at each attempt, with the same clear-wiring energy $F$ and allocation as in RayLinks. The first founder has $239F/250-3.5k$ available after maintenance. The second pays for the complementary count using its own clear wiring. The gross amount before maintenance is between 387 and 388. If either can pay 386 units, release **both** founders. This occurs precisely when one pools all its slices, leaving the other with all nine links. The resource threshold is chosen to have this property. It does not derive the threshold from oscillator dynamics.

Use at most 64 trials with the prescribed dyadic advances and release the final pair regardless of funds on timeout. Allow independent pair loss of 0.001 per trial before release. No preview work is used for later bids. This adds at most 128 preview loads plus the supplied switching hardware and control. For A, any offsets give survival probability at least $0.999^{64}\cdot0.004>0.00375$. B remains between two and seven links throughout the completed trials, hence survival is below $0.0000595$ even granting free previews and no attrition. This gives a factor above **60** with no random initial phase assumption.

The mechanism replaces a sampled exchange mask with six local oscillator decisions. The geometry of the connections, complementary starting stock, handshake, trial resets, power supplies and downstream copying remain inputs. This is a model of a collective opportunity to transmit. It leaves the origin of the architecture and physical time open.

## Reproduce

From this directory with the Workshop mathlib environment available, run

~~~sh
python3 -B check_ray_mesh.py
file="$PWD/RayMesh.lean"
(cd ../../lean/mathlib && lake env lean -j1 -DwarningAsError=true "$file")
~~~

Lean checks 15 statements including commutation, rectangle invariance, reconstruction of a corner, both count tables, arbitrary-offset schedule injectivity, and scalar release and survival estimates. Python checks all 512 layouts, 720 actuator orders, 129 low-order restrictions, finite schedule arithmetic and the polynomial comparison. The forest coupling, oscillator interpretation, aperiodic argument and transfer of the earlier branching results are written proofs.
