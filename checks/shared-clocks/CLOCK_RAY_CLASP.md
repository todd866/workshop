# Can local contacts assemble the loop that lets a shared phase spread?

[Sign closure](CLOCK_RAY_SEAM.md) · [Random intake](CLOCK_RAY_INTAKE.md) · [Lean](RayClasp.lean) · [Exact checks](check_ray_clasp.py) · [Index](README.md)

**Occasionally releasing a contact can rescue a lineage.** A triangle can leave a fourth part stranded. A release allows another attempt. Too much release breaks useful assemblies before they are taken up.

Four loose parts have two sockets each. Every available pair of sockets on different parts binds at rate one, except that two parts already joined cannot bind each other again. Each bond independently opens at rate $r$. A separate exponential capture at rate $h=10^{-5}$ freezes the assembly. A part needs both sockets occupied to transmit its setting. No transition rate checks the global shape.

| Release rate per bond | One assembly complete | Six complete | Limiting mean continuing groups, plus |
|---|---:|---:|---:|
| 0 | 86.67% | 42.37% | 0.505 |
| 1/1024 | 99.49% | 96.97% | 1.156 |
| 1/16 | 76.71% | 20.38% | 0.243 |
| 1 | 10.88% | 0.00166% | 0.000020 |

The mean uses slow resource arrivals, separate from the finite capture rate. The survival bounds below also hold at sufficiently slow positive arrival rates. These four cases do not locate an optimal release rate.

## How the geometry enters

A full simple graph of connections with degree two at all four vertices must be a four-cycle. Here full means all sockets engaged. All three possible cycles have the same law by relabelling. Each bond has one independent fair orientation shared by its two sockets, redrawn at formation. The sign of a part is the product of the orientations it touches. No sign is transmitted by a parent. Conditional on completion, the four signs have exactly the closed-loop distribution of RaySeam in any ordering. This follows because each bond contributes twice to the product and any compatible sign assignment has two orientation preimages.

For positive $r$, before capture the matching process satisfies detailed balance with weights proportional to $r^{-m}$ for a matching with $m$ bonds, ignoring orientations. Splitting that weight equally over the $2^m$ orientation choices gives the corresponding marked law. This is stochastic reversibility, without a claim about microscopic Hamiltonian dynamics. Empty starts and capture with freezing provide direction.

The inputs include compartments of four parts, two sockets per part, exclusion of parallel bonds, independent timers, capture hardware and a complete circuit requirement. With parallel bonds allowed, two disjoint double bonds can also occupy every socket. The four-cycle conclusion would fail. The process explains assembly given local valence and exclusion. It does not explain how those rules evolve.

## Exact calculation from empty

Up to relabelling the states are empty, one edge, adjacent pair, disjoint pair, triangle, four-part path and loop. Write their probabilities of completion at capture as $x,y,a,b,c,d,e$. The rows below give destination rates before capture.

| State | Binding | Release |
|---|---|---|
| $x$ | $24y$ | none |
| $y$ | $8a+4b$ | $rx$ |
| $a$ | $c+4d$ | $2ry$ |
| $b$ | $4d$ | $2ry$ |
| $c$ | none | $3ra$ |
| $d$ | $e$ | $2ra+rb$ |
| $e$ | none | $4rd$ |

For example, after an adjacent pair the two endpoints can close a triangle in one way or extend to the isolated part in four ways. With no release, the probability of this trap in unlimited time is $(8/12)(1/5)=2/15$. Earlier capture cannot improve completion in that case.

Conditioning on the next event gives $h(u_i-1_{i=e})=\sum_j q_{ij}(u_j-u_i)$. The solution is unique because a positive maximum of a difference of solutions would give positive left side and nonpositive right side. Negate the difference to exclude a negative minimum. The Lean certificate checks a rational vector in all seven equations at $r=1/1024$, including $x>0.99$. Python independently generates the table from all 441 labelled socket matchings and solves it exactly at each rate.

## From individual assemblies to a lineage

Use RayIntake with the RaySeam sign rule. The one-time starter needs three independently completed circuits. After a funded bid, draw six fresh independent assemblies, one per incoming ring. Freeze each at its own capture. A single incomplete circuit ends the attempt and the donor exits competition. If all six succeed, proceed with random rotor intake and the usual lever test. No retries or pooling of spare circuits are allowed. Assembly is independent of the bid, the mechanical state and future inputs. The actuator settings stay fixed after capture. The mechanical work budget pays for the same springs as before. Making, releasing, freezing and storing connectors have no additional price here.

For an ordinary plus parent, the RayIntake lower bounds are 0.39 for funding and 0.96 for lever acceptance with both incoming groups ordinary given functional connectors. At $r=1/1024$ the probability of three ordinary continuing groups exceeds $0.39(0.96)(0.99)^6>0.351$. By conditional thinning this dominates a zero-or-three branching process whose extinction map is $0.649+0.351t^3$. It preserves $[0,0.95]$, hence the probability of indefinite survival is at least **5%**. From a single subsidised random start including the three initial assemblies, the lower bound is $(1/27-1/1000)(0.99)^3(0.05)>0.0017$. This assumes fresh independent supplies, unlimited space and no age penalty while waiting. Minus extinction follows by the existing RayIntake weight bound with additional failed attempts.

For the other three rows $x<0.87$. Here an ordinary parent of either sign has bid probability at most 0.41 for sufficiently slow arrivals. Indeed with per-opportunity error at most 0.001 the plus probability is at most $1-(1-25/108-0.001)^2<0.41$. Give ordinary groups weight one and exceptional ones six. Each new group is exceptional with probability at most 0.001 before the lever test. The two together have expected weight at most 2.01 and rejection can only reduce this. An ordinary parent gives expected outgoing weight at most $0.41(0.87)^6(1+2.01)<0.9$. Even an exceptional parent always obtaining funding gives at most $(0.87)^6(6+2.01)<0.9(6)$. Therefore expected total weight decays geometrically and extinction is almost sure from finite populations. The six-circuit requirement is consequential. Stockpiling completed circuits would change the result.

## Reproduction

[Lean](RayClasp.lean) checks the rare-release rational certificate and five arithmetic steps. [Python](check_ray_clasp.py) enumerates labelled states, verifies equal transition counts within each class and solves the capture equations. The stochastic reduction, wiring correspondence and branching arguments are written proofs conditional on the preceding mechanical model.

~~~sh
python3 -B check_ray_clasp.py
file="$PWD/RayClasp.lean"
(cd ../../lean/mathlib && lake env lean -j1 -DwarningAsError=true "$file")
~~~
