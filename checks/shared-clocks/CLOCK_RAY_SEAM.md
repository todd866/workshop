# Can a shared phase spread without copying the wiring?

[Random intake](CLOCK_RAY_INTAKE.md) · [Access](CLOCK_RAY_YIELD.md) · [Lean](RaySeam.lean) · [Exact checks](check_ray_seam.py) · [Index](README.md)

**Two assembly rules agree on every set of up to three coupling signs in each new ring. One permits indefinite propagation. The other dies out almost surely, even starting with the most successful wiring.**

Keep the energy, random intake, two attempts, fresh supplies and rejection rule of RayIntake. Change how each new ring gets its four gear orientations. No parent transmits its wiring. We compare two fixed ways to assemble fresh rings. The ability to build the connectors and the choice of assembly rule itself are supplied.

## Assembly from local orientations

Replace the alternating signs in the four mismatch springs by $s_j\in\{-1,1\}$, so $r_j=\psi_j-\psi_{j-1}-s_j\theta_j$. Keep the board sensors fixed in the physical primary coordinates.

* **Closed loop.** Give each of four junctions an independent fair orientation $z_j$. At each edge use the relative orientation $s_j=z_{j-1}z_j$ with $z_0=z_4$. One junction is shared between neighbouring edges.
* **Independent.** Give each edge its own independent fair sign.

Use fresh randomness for each ring, independently of the rotor states. In a closed loop each junction occurs twice in the product, so $\prod s_j=1$. Every compatible choice has two preimages. Either starting orientation determines the others successively. Any three edge signs therefore have the same joint uniform law under both rules. The fourth is determined on the loop. This closure is on the sign connectors. The auxiliary shaft chain still has its fixed origin.

The distinction also survives a change of physical convention. If one fixed connector reverses the sign on every loop, the product is always negative and the favourable transmitted phase reverses. No absolute polarity has special status.

## What changes in the mechanics?

Let $a_j=(-1)^{j-1}$. Reflect each primary coordinate and its velocity by $a_js_j$. This orthogonal change takes the local mechanical equations exactly to RayIntake's alternating form, leaving auxiliary coordinates untouched. It preserves the initial law, kinetic energy, all mismatch potentials, wave losses, acceptance and the transfer of the terminal phase. The work bounds and random founding argument apply unchanged. The mechanism still preserves three independent free rates per ring.

The sensors make the difference. Reflection flips a half-circle sign away from the zero-measure boundaries. The product of the four flips is $\prod s_j$. For transmitted sign $h=\pm1$, the time-averaged four-sign moment is thus $h\prod s_j/3$ by [RayYield](CLOCK_RAY_YIELD.md). All proper primary phase marginals stay uniform in the limiting contact law. Call a ring favourable if $h\prod s_j=1$. Then its two internal pairs are both unanimous with probability $1/3$, compared with $1/6$ otherwise. The two address bits remain uniform and independent of this readiness.

For the closed loop the entire plus argument of RayIntake now applies, including at least 10% survival from a mature ordinary plus group and a lower bound above 0.36% from the subsidised random start. The exceptional rate cutoff may be tightened because there are finitely many reflected sensor patterns. The sign relation is inherited through the terminal dynamics. Even among successful loops, the exact four gears can be redrawn independently each time.

## Why independent assembly loses

Let $a,b,c$ denote the three readiness probabilities. Of the 64 equally likely address triples, 12 have only the first edge matched, 12 only the second, 12 only the third and four have all three matched. Thus

$$P=\frac{a+b+c}{4}-\frac{ab+bc+ca-abc}{16}.$$

The table gives limiting access, an upper bound on the probability of continuing after two opportunities and the lever test for ordinary rates, and the weight used below.

| Favourable rings | $P$ | Continuation cap | Weight |
|---:|---:|---:|---:|
| 0 | $415/3456$ | 0.222 | 0.29 |
| 1 | $137/864$ | 0.286 | 0.41 |
| 2 | $169/864$ | 0.345 | 0.53 |
| 3 | $25/108$ | 0.400 | 0.67 |

Use sufficiently slow positive arrival rates and a sufficiently small maturity tolerance as in [RayIntake](CLOCK_RAY_INTAKE.md). Require an error of at most $1/1000$ per opportunity outside an exceptional set of rate probability at most $1/100000$ for each new group. The same finite Fourier approximation works simultaneously over the finitely many wirings and both signs. The relevant angles and rates can be taken in the reflected coordinates. The exceptional set does not require testing at assembly. The conditional continuation cap rounds up

$$ (99/100)^3[1-(1-P-1/1000)^2]. $$

The three lever angles have their usual independent uniform law conditional on the bid, the wiring and the projected free rates of the incoming rings. Indeed the three independent common end shifts of the stopped pairs change no velocity, mismatch, acceptance timing or wiring. Thus passing the angular test does not bias the prospective groups' rates or wiring. The intake stopping rule must respect this shift symmetry. Later contacts leave the original donor's free rates and wiring unchanged.

For either transmitted sign, every new group's favourable count has probabilities $(1,3,3,1)/8$. Give exceptional groups weight 100. The expected combined weight of two fresh groups conditional on continuation is at most

$$ 2\left(\frac{29+3(41)+3(53)+67}{800}+\frac{100}{100000}\right)=0.947. $$

The ordinary parent keeps its own weight $w$ on success. In every row the continuation cap times $w+0.947$ is at most $0.99w$. Even an exceptional parent which wins every bid gives expected outgoing weight at most $0.98(100)+0.947<99$ because the lever test still applies. Total expected weight therefore falls by a factor at most 0.99 per generation. Each surviving group contributes at least 0.29, proving extinction from every finite starting population.

A founder with three favourable rings has limiting expected output above one. That single number misses the loss of favourable combinations in the two fresh groups. Retaining one favourable parent per successful transfer cannot compensate indefinitely.

## Scope and checks

The positive lineage and the extinction comparison use the same operating regime. They require a continuing supply of hardware and energy, outgoing waves, slow independent opportunities, and the specified bid and failure rules. The model assumes that making either kind of sign connection has the same unpriced overhead. It gives a selection difference between architectures. It does not derive the formation of a physical loop from unrelated pieces, allow a lineage to switch assembly rules, or establish a universal need for this wiring.

[Lean](RaySeam.lean) checks nine results covering loop parity, reconstruction, the heterogeneous address calculation, the four access values, continuation bounds and weight decay. The mechanical conjugacy and stochastic reduction are written arguments. [Python](check_ray_seam.py) checks all 16 junction assignments, 8,192 independent wiring triples across the two transmitted signs, and 32,768 weighted board records using the physical sign cells.

~~~sh
python3 -B check_ray_seam.py
file="$PWD/RaySeam.lean"
(cd ../../lean/mathlib && lake env lean -j1 -DwarningAsError=true "$file")
~~~
