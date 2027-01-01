# When does a shared rhythm favour different private periods?

[Lean lemmas](KitDelay.lean) · [Exact replay and delay scan](kit_delay.py) · [Carrier model](KIT_CONTOUR.md) · [Carrier code](kit_contour.py)

Three sites send the same 492 pulses on every tour. What changes is the sign of each pulse. A receiver compares the signal with a delayed copy. If every delay in a long interval must supply power to the difference output, **only one of 358 affordable period triples can guarantee positive average power at every allowed delay**.

The three periods must be 5, 7 and 11. Even with those periods, the way each site uses its rotor matters.

| Rotor positions | Rule for first label | Worst fraction of incident power at the difference output |
|---|---|---:|
| Any other affordable triple | Any binary words | 0 |
| 5, 7, 11 | Parity of position | $226/1353$ (16.70%) |
| 5, 7, 11 | Words given below | $226/615$ (36.75%), optimal |

Here "worst" means the minimum of **period-averaged** fractions over delays from 1 through $D$ slots, with $290752\le D\le726879$. Individual slots can be dark. One known delay can reverse the ranking. Averaging over a complete cycle of delays removes the advantage altogether.

## What the sites can change

Use the three-site path in [the carrier construction](KIT_CONTOUR.md), two labels per packet, with the same port order except for this choice. Give each site a rotor with $b_i\ge1$ positions and a fixed binary word of that length. At height one, try the label at the current rotor position first and its complement second. Advance the rotor by one on the final pop from that height. The words and periods are heritable. Initial positions are arbitrary. The three rotors share a budget $\sum b_i\le23$ measured in positions, each holding a bit. Alternative storage architectures need their own comparison.

Reversal undoes the advance before reading the word and taking the preceding port. When a child excursion fills a site, its rotor stays fixed until the excursion returns. The two children differ in a label that no subsequent routing decision reads during that excursion. Swapping them therefore preserves the unlabelled order of visits, including the rotor advances. Induction up the tree gives a common schedule for every word. Each full tagged leaf is visited once per tour. An additive reward depending only on the current tagged leaf gives the same total to every contender.

Start the count at the empty move from 1 to 0. The sites do not test for that edge. The finite tree has 945 vertices. A tour takes $L=1888$ moves and advances each rotor $A=138$ times. A pulse occurs on arriving at a site with a full stack. Of 492 pulses, 452 include any specified site among the occupied stacks. These counts come from the tree traversal in the script.

## A receiver that can use order

Supply a pump and equal flight times. In each unit slot send zero without a pulse and otherwise send $x_t=(-1)^{\text{sum of top labels on occupied sites}}$. This assumes a readout of the joint sign. One could apply a sign flip per top label equal to one. The cost and physical routing of that readout are outside the model.

Split the signal equally, delay one arm by $d$ slots and recombine with matched phases. In steady periodic operation the two amplitudes are $(x_t\pm x_{t-d})/2$. Summing squared amplitudes over one complete period gives total energy $E=\sum_t x_t^2$ across both outputs. The fraction reaching the difference output is

$$
W(d)=\frac{\sum_t(x_t-x_{t-d})^2}{4E}
=\frac{E-C(d)}{2E},\qquad C(d)=\sum_t x_t x_{t+d}.
$$

Use cyclic indices. A lineage competes on $M_D=\min_{1\le d\le D}W(d)$. For example, split the input equally among $D$ essential loads with these delays. Production limited by the weakest load is proportional to $M_D/D$. With faithful copying and offspring weights $w=w_0+\alpha M_D$ for common $w_0,\alpha>0$, the ratio of two lineage frequencies multiplies by their weight ratio each generation. This selects among present alternatives without directly rewarding clock agreement. A population starting at (1, 1, 1) cannot get there by strictly improving one period at a time. Every first step still scores zero. The choice of essential loads is consequential.

## Why the budget forces the periods

Every rotor returns to its starting position after the following number of tours.

$$
P=\operatorname{lcm}_{i=1}^3\left(\frac{b_i}{\gcd(b_i,138)}\right).
$$

The signal can repeat sooner. At delay $PL$ the two arms agree exactly. Sorting the three periods for this calculation leaves 358 triples. The two largest return counts are 385 for $(5,7,11)$ and 154 for $(4,7,11)$. Lean checks the finite bound for all positive triples under the budget. Thus $D\ge154L$ rules out every other triple. At $D\ge385L$ every design fails. A constant word on any one of the winning rotors also fails because the other two return in at most 77 tours.

## Why the best guarantee is exactly 226/615

Consider delays of 77 and 154 tours. Both freeze the 7- and 11-position rotors. They shift the five-position rotor by one and two places respectively. At any fixed pulse involving that rotor, its top label on tour $j$ is its word at $138j$ plus a fixed position offset, possibly complemented. The offset counts earlier advances and the complement records which child was taken. The five residues occur equally often over 385 tours.

For a binary word of length five with $m$ ones, the four nonzero cyclic shifts together disagree with the original at $2m(5-m)\le12$ positions, counting multiplicities. Opposite shifts have equal distance, and distances are even. At least one of shifts one and two therefore disagrees at most twice. Only 452 pulses can respond. This gives

$$
M_D\le\frac{452}{492}\frac25=\frac{226}{615}.
$$

For attainment assign periods in site order 0, 1, 2. Put ones at the following zero-based positions and zeros elsewhere.

| Period | Positions | Disagreements for each nonzero cyclic shift |
|---:|---|---:|
| 5 | 0 | 2 |
| 7 | 1, 2, 4 | 4 |
| 11 | 1, 3, 4, 5, 9 | 6 |

All starting positions are covered by translations by whole tours, since 138 is invertible modulo each period and the periods are pairwise coprime. A full cycle has $N=385L=726880$ slots and $E=189420$. The exact scan finds maximum nonzero-lag correlation 50204 at 77, 154, 231 and 308 tours. Away from whole tours the maximum is 20732, attained for example at slot delay 100074. Substitution gives the claimed optimum. This exhibits one assignment of words and sites. Uniqueness concerns only the unordered period triple.

For rectangular slots and real delays $d=k+f$ with $0\le f\le1$, the two overlap lengths give $W(d)=(1-f)W(k)+fW(k+1)$. The same optimum holds throughout the stated range of endpoints. Allow delays tending to zero and the infimum drops to zero.

## How to make the advantage disappear

* Fix the delay at 77 tours. Parity on the five-position rotor now flips four of five residues. It delivers $452/615$, twice the displayed optimum design at that particular delay.
* Average uniformly over all $N$ cyclic shifts including zero for the 5, 7, 11 triple. Each tour has zero signed sum because full leaves pair under flipping the last deposited label. Thus $\sum_d C(d)=(\sum_t x_t)^2=0$ and mean $W=1/2$ for every choice of words.
* Collect both outputs. The total is unchanged for every delay. This model redistributes supplied energy. It gives no thermodynamic gain in a closed system.

The prime periods follow from the advance count, storage budget and delay range. This is an example of selection for private variation behind a common rhythm. It leaves the origin of the carrier, physical time, reproduction and the particular resource constraint open.

## Reproduction and proof boundary

Run `python3 -B kit_delay.py` with Python 3.11 or later beside `kit_contour.py`. The script replays both designs for 726880 steps each against the pulse template. It computes every cyclic correlation by integer polynomial multiplication with 24-bit coefficient spacing. At most $385\cdot492$ positive pairs enter a coefficient, so no carries cross coefficients. A separate direct shift and Hamming count checks every lag of the attaining design, including zero. Both methods use the same verified pulse train.

Run `lake env lean -j1 -DwarningAsError=true /absolute/path/to/KitDelay.lean` from a Mathlib checkout with Lean 4.36.0 and Mathlib revision `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`. The 11 Lean results cover the allocation bound and witnesses, reset divisibility, the five-bit obstruction, power identities and scalar inequalities including interpolation. The carrier reduction, physical interpretation and selection argument are written arguments. The full replay and attainment certificate are exact Python computations outside Lean.
