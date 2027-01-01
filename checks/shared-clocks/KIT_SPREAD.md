# Can a shared clock form before the local signals fade?

[Lean steps](KitSpread.lean) · [Exact checks](kit_spread.py) · [Earlier carrier model](KIT_CONTOUR.md) · [Delay comparison](KIT_DELAY.md)

Two regions use opposite settings. At their boundary a fair local interaction makes one side copy the other. The boundary moves until one convention covers the line or a contact loses too much of its stored signal. Each contact has its own period and its own energy store. There is no population clock scheduling the encounters.

**At 64 sites, the same copying rule and the same initial signal energy give a 78.05% chance of connecting the line in one device and a 0.00545% chance in another.** Both devices conserve energy including their outgoing waves. The difference is what they do with the shape of the wave left inside each contact.

The 64-site comparison gives each seam 16 times its minimum operating energy. The reward in the population comparison is for delivering a payload end to end. A recurring timing signal comes with the successful route. The model starts with two coordinated regions, a path, physical time and prepared resources. It addresses how local clocks can join.

## What the contact does

Arrange $n$ cells on a path. Initially the first $x$ have setting 0 and the rest have setting 1, $0<x<n$. Each of the $n-1$ seams has a freely running rotor. When its phase crosses zero it compares the neighbouring settings. Equal settings need no action. At a mismatch a fair, independent bit selects which endpoint attempts to copy its neighbour. An adjustable cell copies. A rigid cell refuses. Neither setting has a priority. A visit below means a **mismatch** at the named seam. A previously exhausted seam stays closed and no longer copies.

The contact has stored real amplitudes $u$ in a row of internal modes and a fresh input $v$ from outside. Initially $u$ is a single occupied bin and $v=0$ on every encounter. Measure energy in units of the minimum needed to hold a switch open. Give every seam the same initial energy $B\ge1$. For neighbouring settings $a,b$ let $S$ shift one bin cyclically and use
$$
 (u,v)\longmapsto
 \left(\frac{u+v+S^{b-a}(u-v)}2,\ \frac{u+v-S^{b-a}(u-v)}2\right).
$$
The first output stays, the second leaves. The two equal splitters and intervening shift form an orthogonal map. Reversing the shift gives the inverse on both outputs. A match leaves the stored wave unchanged. A mismatch applies $(I+S)/2$ up to translation. After the mixing step, close the seam permanently if the retained energy is below 1, including on the final copying step. The copy uses the pre-encounter settings.

The binary operation has a reversible implementation with side information. For a chosen target, XOR its old setting with its neighbour's and swap the difference into a blank history bit, then XOR the neighbour back into the now blank target. Keep the choice, the old mismatch flag and any change in the working switch. A refusal uses the identity on the settings. The record of a changed switch and the outgoing fields must be retained to undo the entire action. One can put the flags on outgoing lines at the local contacts, using reversible controlled writes to blank inputs. This is an open preparation with incoming blank modes and outgoing records. It supplies the time direction. Reversing only the visible line would omit part of the state.

## Two devices with the same copying rule

In the first device amplitudes reaching the same bin add. After $m$ visits the profile, up to translation and the initial amplitude, is $2^{-m}\binom mj$. Squaring and summing gives the retained fraction
$$
 e_m=\frac{\binom{2m}{m}}{4^m},\qquad
 \frac{e_{m+1}}{e_m}=\frac{2m+1}{2m+2}.
$$
The first equality follows by taking the middle coefficient of $(1+z)^m(1+z)^m$. The fraction radiated on the next visit is $1/(2m+2)$ of the remaining energy. The broadening pulse overlaps more strongly with a one-bin translation of itself. If $K$ is the last affordable visit, $K+2$ bins suffice through the first failure. Infinite resolution is unnecessary. With too few bins the profile wraps around and this calculation can fail. In two bins the first split already leaves a constant profile that never loses energy again.

In the second device, after every mismatch apply the orthogonal sum and difference rotation on the two occupied bins. It takes the equal pair back to the initial bin, leaving the other empty. This can be done on exactly the same device using the shift direction to select the other bin. Every visit now halves the remaining energy. The rotation conserves energy. It changes the next encounter. A different control appends an orthogonal label to each arm at each mismatch, keeping matching arms unlabelled. Those two contributions occupy disjoint subspaces and also retain $2^{-m}$ after $m$ visits. Distinct tags require extra state. The rotation control avoids that requirement.

Both devices use ideal switches and noiseless phase operations. Their **stored signal energy** is compared here. The costs of making the devices, keeping phase accuracy, preparing the other inputs, transporting records and implementing the controller are outside the comparison.

## How the clock forms

A seam transmits a travelling wave in either direction exactly while its settings match and its store is live. Otherwise it reflects both inputs. Both scattering rules are permutations. Give each cell a positive one-way transit time $\tau_j$, reflect at the two outer ends, and take ideal propagation without dispersion or loss. This timing channel is separate from the contact stores. It can already contain travelling signals inside each component. Choose the cell lengths so the two initial round-trip times are incommensurable. Initially no signal goes around the whole line.

When every seam transmits permanently, the two travelling directions concatenate into one circuit of duration
$$
 T=2\sum_{j=1}^n\tau_j .
$$
Following a right-going ray to the far end and a left-going ray back visits every directed cell once. Any permanently closed seam splits that circuit. Thus the terminal line admits a common travelling waveform exactly when all stores survive and all settings agree. In the successful state the field translates on this circuit. A nonconstant pulse with a unique maximum per circuit gives one tick on each return at a chosen directional port. Other ports read it at fixed phase offsets. For example, use distinct pulse heights in the initial segments and follow the unique tallest crest, excluding simultaneous arrivals at a switch change. Every crest is routed intact. A constant field supplies no tick. A repeating pattern can have a shorter primitive period.

No site determines the sum of transit times. The private rotors continue at their original frequencies. With rationally independent frequencies their joint motion has no period for two or more rotors. There is also an extensive set of independent starting phases. For any fixed successful sequence of boundary choices, changing the offsets changes the wait until the next relevant contact but preserves the sequence of boundary positions. Each visit waits at most one local period. With finite capacity $K$ and all cells adjustable, at most $(n-1)K+1$ visits decide the outcome. At a common later physical time the rotor offsets still range over the full product of circles, since each underwent its own translation. This need not provide any advantage for rotor diversity. Identical periodic triggers with a tie rule could also let the boundary move. The detected clock is an emergent circuit period in physical time. The existence of time, an irreversible record and the initial two domains are separate premises.

## How many visits must a seam afford?

For adjustable cells the interface position is the number of zeros. Exactly one seam disagrees. Its next firing moves that number left or right by one, irrespective of all other rotor phases. We can therefore first sample an unrestricted fair walk on $0,\ldots,n$ until absorption. Write $L_i$ for the number of departures from $i$. The physical success event is exactly $\max_i L_i\le K$. Even a final agreement reached with one failed store loses the route. The two directions have equal winning probability in the balanced case by reflection. Without a resource cap the probability of zeros winning is $x/n$, by the linear harmonic function on the interval. A single founder has no intrinsic directional advantage.

Let $n$ be even and $x=n/2$. The smallest $K$ giving at least half success lies between $n/4$ and $2n+1$.

* **Necessary.** After each departure from the centre the chance of exiting before returning is $1/x=2/n$, by the same harmonic function on either half. Consequently success is at most $1-(1-2/n)^K\le 2K/n$.
* **Sufficient.** Continue the walk by reflecting at zero until it hits $n$. This can only add visits to the original stopped path. Give each interior site an independent tape of fair choices. Let $D_i$ count downcrossings from $i$ to $i-1$, with $D_n=0$. Flow balance forces $D_{i+1}+\mathbf1_{i\ge x}$ upward departures at $i$. If this number is $u>0$, the last departure is up. Read the local tape through its $u$th up. The expected number of downs before it is $u$, since each waiting block averages one down. For $u=0$ the site is unvisited. Descending from $n$ uses a fresh tape at each step, so the conditional mean of $D_i$ equals $D_{i+1}+\mathbf1_{i\ge x}$. The reflected walk reaches $n$ almost surely, since every block of $n$ steps has at least $2^{-n}$ chance to finish.
* Stop this descending scan the first time a count reaches $n$, freezing its value thereafter. Summing the conditional mean increments gives expected stopped value at most $n-x$. The chance of reaching $n$ is therefore at most $(n-x)/n=1/2$. Otherwise $L_i$ in the extended walk is bounded by $D_i+D_{i+1}+1\le2n+1$ for all $i$. This controls the busiest seam with no independence assumption on the visit counts.

Induction on the energy recurrence gives $1/(4m+1)\le e_m^2\le 1/(m+1)$. Consequently the minimum equal initial energy **per seam** for half success grows as $\Theta(\sqrt n)$ with spreading and $2^{\Theta(n)}$ with refocusing. The corresponding total stocks multiply these by $n-1$. The hardware size can grow with $n$. These estimates compare the first-passage problem for the specified line, initial interface and devices.

## Exact finite results

For the probability of exiting right, use the reflected calculation and require $D_1=0$. That condition is equivalent to never reaching zero. With $u>0$ required ups, exactly $\binom{u+d-1}{d}2^{K-u-d}$ length-$K$ tapes give $d$ downs and end the used prefix with an up, provided $u+d\le K$. With $u=0$ all tapes work with zero downs. Multiply and sum the counts from right to left, divide by $2^{K(n-1)}$, then add the reflected answer with starting point $n-x$ for exiting left. This counts choices without discretising the rotor times.

| Sites | First cap giving half success | Success one visit lower | Success at cap | Minimum spreading stock | Minimum refocused stock |
|---:|---:|---:|---:|---:|---:|
| 4 | 1 | 0 | 0.500000 | 2 | 2 |
| 8 | 4 | 0.439682 | 0.566003 | 3.657 | 16 |
| 16 | 10 | 0.485301 | 0.540106 | 5.675 | 1,024 |
| 32 | 23 | 0.497100 | 0.522406 | 8.547 | 8,388,608 |
| 64 | 50 | 0.492965 | 0.505133 | 12.565 | $2^{50}$ |

The stock columns use $1/e_K$ and $2^K$, respectively. Displayed decimals are rounded. At 64 sites with $B=16$ the visit caps are 81 and 4. The exact probabilities fall in $(0.78054,0.78055)$ and $(0.00005445,0.00005446)$.

## Which strategy gains share?

Use two equally numerous types of lines, all with the same balanced initial settings. One type contains only adjustable cells. The other has half adjustable cells and half rigid cells, with rigid endpoints of opposite settings. This is an explicit assumption about assortment. The mixed line cannot transmit end to end permanently. A rigid line prepared with a common setting would already work.

Take a long-run supply of test packets launched at the ends. A transmitted packet pays every cell along the complete route $g>0$ in expected offspring units per assessment, with zero payment for a reflected packet. Count repeated transport after transients and treat the packets as externally supplied. An adjustable cell pays $c>0$ on either kind of line, reducing a baseline $b>c$. Let $p$ denote success in the adjustable line. In the mixed line the adjustable type loses $c$ relative to the rigid type. Across the two groups the three adjustable shares together earn $2(b-c+gp)+(b-c)$ against $3b$ for three equal shares of rigid cells. With faithful copying and pooling in proportion to **expected** output, the adjustable fraction rises exactly when
$$
 2gp>3c.
$$
At $c=g/3$, $B=16$, $n=64$, spreading clears this threshold and refocusing fails it. A second comparison needs no numerical walk calculation. Stop the descending scan at $n+1$ instead of $n$. For $n=64$ the chance of crossing that threshold is at most $32/65$. Otherwise at most $2n+1=129$ visits hit any seam. With $B=24$, $24^2>4(129)+1$ so spreading succeeds with probability at least $33/65$. Refocusing permits only four visits, hence at most $4/32$ success by the centre bound. This again reverses selection at the same cost ratio.

This is one selection step for the ability to change a setting. Neither label is directly rewarded. The population rule, return path geometry, useful payload, initial resources and grouping are supplied. The calculation does not show that a population evolves the mixer or that more private complexity always wins.

## Verification

Run `python3 -B kit_spread.py` with Python 3.11 or later. The exact tape recursion is compared with 105 small state-space calculations. The code checks 10,920 routing tables, both directions of the mixer, the alias control, the three energy rules and the finite selection comparison. A separate pooled walk control illustrates why counting total steps gives another answer.

Run `lake env lean -j1 -DwarningAsError=true /absolute/path/to/KitSpread.lean` from Mathlib at `fc4f59e577feb1a4956671bc04ac18aaaf8cd842` with Lean 4.36.0. The 22 declarations cover port algebra, the squared binomial profile, the energy recurrence and bounds, geometric union bound, local count inequality, stopped expectation accounting, path criterion and selection arithmetic. The field construction, emergence of the binomial profile from repeated shifts, walk reduction, conditional means, asymptotic comparison and exact probabilities are written or computational arguments.
