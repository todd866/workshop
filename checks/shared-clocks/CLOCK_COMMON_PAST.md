# Does infinite opportunity give everyone the same clock?

[Lean](ClockCommonPast.lean) · [Window checks](clock_common_past.py) · Output · [Reversible origins](CLOCK_SEED.md) · [First ownership](CLOCK_ORIGIN.md) · [Merging clocks](CLOCK_MERGER.md) · [One-bit receivers](CLOCK_GATE_BANDS.md)

[Timelike readings](CLOCK_TIMELIKE.md) replace the sharp front by the tail of a massless field in a matter era. After one pulse passes, repeated quantum readings have a lower bound on the number of independent coupling directions.

[Active renewal](CLOCK_RENEWAL.md) replaces one-hop retention with a pair of reversible gates at each station in a matter era. It uses fresh pointers and growing amplification.

**Every bounded region can share infinitely many past signals and still be too large to remember even one together.** In this model the decisive comparison is between the distance a signal covers during the retention interval and the size of the region. Making the signals more frequent cannot overcome a geometric exclusion.

The model studies the supply of common inputs. A signal may carry a phase reference. Establishing a clock also requires a local response, a way to agree on elapsed change and a way to preserve or renew agreement. None follows from reception alone.

## 1. Which infinity?

[Clock Seed §6](CLOCK_SEED.md) allows dependent chances of establishment after a chosen reference configuration. With conditional probabilities hⱼ given no previous success, the probability of still waiting is the product of 1−hⱼ. A divergent sum of those probabilities suffices for eventual success. Infinitely many positive chances alone can leave a positive chance of permanent failure. A two-sided stationary history of successful events need not have a first one.

Here there is no imposed first transmission or first reset. We assume a spatially flat expanding de Sitter patch, comoving receivers, and independent Poisson events at constant intensity Γ > 0 per proper four-volume. Each event sends one spherical signal at light speed. Signals pass through each other, leave propagation unchanged and do not stop future emissions. This last choice differs from a domain that excludes competitors. A retained signal means the receiver can still use that particular arrival for T units of proper time. Keeping all arrivals for T may require arbitrarily many storage slots. A one-bit receiver answers a different question.

The patch is supplied, including three spatial dimensions, a time orientation, and an unbounded past along comoving worldlines. We make no claim of past geodesic completeness. A timeless substrate would still need a measure on possible alignments and a rule for their influence. For background see the [flat patch coordinates](https://arxiv.org/pdf/1101.5804#page=7) and [Garriga, Guth and Vilenkin, §II A](https://arxiv.org/pdf/hep-th/0612242#page=5) on related light-cone volumes in bubble nucleation. They consider hits within a region. We require a signal to reach every receiver and separately impose a common retention window. No priority claim is intended.

## 2. The most recent common source

Set c = 1. In conformal time η < 0 the scale factor is −1/(Hη), H > 0. Observe at −b with b > 0. A ball of comoving radius R has physical radius L = R/(Hb). Write r for conformal lookback to emission. The source intensity in the coordinates (r, position) is Γ/[H⁴(b+r)⁴]. Let κ = 4πΓ/(3H⁴).

An event centred at p has already reached every point of the ball precisely when

    ‖p‖ + R ≤ r.

The farthest point lies opposite p. Thus the common past is a single light cone with its apex shifted earlier by R, a statement that also holds for any spatially flat conformal scale factor with the relevant time interval available. A single event cannot cover an infinite spatial slice by this date.

The cumulative mean number of common sources with r between R and t is

    κ ∫[R,t] (r−R)³/(b+r)⁴ dr = κ h(log((b+t)/(b+R))),
    h(u) = ∫[0,u] (1−exp(−v))³ dv
         = u − 11/6 + 3 exp(−u) − 3 exp(−2u)/2 + exp(−3u)/3.

It diverges logarithmically as t grows. Disjoint lookback ranges give independent Poisson counts, so there are infinitely many shared sources almost surely. Intersecting the probability-one events for integer-radius balls about the origin gives the conclusion for every bounded region at this observation epoch. No first founder exists among these sources. There is a unique most recent one almost surely, since the intensity is diffuse and finite on bounded intervals.

Let τ be the cosmic proper-time lookback to that **emission**, measured along comoving clocks, rather than the time since a particular arrival. Its distribution is

    Hτ = log(1+HL) + U,            Pr(U > u) = exp(−κ h(u)),    u ≥ 0.

The entire distribution of the excess U is independent of size. Increasing L only adds the minimum travel delay. For survival probability q in (0,1),

    −log(q)/κ ≤ u_q ≤ −log(q)/κ + 11/6.

At κ = 0.1 the median excess is 8.76434 Hubble times. A region of radius 9/H adds log(10) Hubble times. These are example parameters.

The choice of time matters. The bounds u−11/6 ≤ h(u) ≤ u give finite mean proper age for every κ > 0. The mean conformal lookback r = (b+R) exp(U)−b is infinite for κ ≤ 1. For a > 0, the layer-cake identity reduces finiteness of E exp(aU) to integrability of exp(au) Pr(U>u). On each unit interval, bound the exponential and the decreasing survival function by their respective endpoint values. The resulting series converges exactly when a < κ, including divergence at equality. An infinite mean in one coordinate therefore cannot establish a breakdown of time.

## 3. Can all receivers still remember one arrival?

Use the same closing epoch and a retention time T > 0 for every receiver. The comoving light travel distance since opening is ℓ = b(exp(HT)−1). The ball's members are the comoving worldlines inside R at closing. Simultaneous retention requires the nearest and farthest arrivals both to fall inside the window.

* When r < ℓ, emission was inside the window. Eligible centres fill a ball of radius r−R for r ≥ R.
* When r > ℓ, the wave must have missed the entire ball at opening. Eligible centres lie between radii r−ℓ+R and r−R. This shell has positive volume only if ℓ > 2R. Boundaries have zero intensity.

Thus **if HT ≤ log(1+HL), the probability of a shared retained event is zero**. At equality the single central boundary case has zero measure. Above threshold define

    u = HT − log(1+HL),     d = HL exp(−HT),     z = 1−exp(−u),
    P(y) = y + y²/2 + y³/3,                    m = min(d,z).

The expected number of shared retained events and probability of at least one are

    M = κ [u−P(m)],                     p = 1−exp(−M).

To derive this, the young ball contributes κ h(u) = κ [u−P(z)]. In the old shell let v = log((b+r)/(b+ℓ)), and write f(w,v) = 1−(1−w) exp(−v). The outer radius divided by b+r is f(z,v). The inner ratio is f(d,v). Replacing d by m makes their difference vanish when the shell is empty. The old integral divided by κ is

    ∫[0,∞) [f(z,v)³−f(m,v)³] dv = P(z)−P(m).

Indeed the integral of f(w,v)³ to a finite cutoff t is t−P(f(w,t))+P(w). First subtract at the same cutoff, then take its limit. This avoids subtracting two infinite counts. At R = 0 the result reduces to M = κHT, the one-site arrival mean. The limit as T grows at fixed L is unbounded.

| Radius HL | Probability, HT = 3 and κ = 1 |
|---:|---:|
| 0 | 0.950213 |
| 1 | 0.895209 |
| 9 | 0.112151 |
| 18 | 0.00000223 |
| 20 | 0 |

## 4. A sharp difference between two kinds of spread

**Hold the physical size fixed.** At the close of each disjoint T-window take the comoving receivers then within physical radius L of the same central worldline. Membership can change. For a common event in a window the centre must also have received that signal in that window. One emission crosses the centre only once. The source sets for distinct windows are therefore disjoint, even though they extend to the infinite past. Poisson independence and the size formula give a probability exp(−nM) of no success in n windows. Whenever M > 0 there are almost surely infinitely many successes and also infinitely many empty windows. This holds after any chosen starting cut. An infinite past is unnecessary for the repetition argument once this stationary law of arrivals is supplied.

**Hold the receivers fixed.** Let their initial physical radius be L₀ > 0. At elapsed proper time s their physical radius is L₀ exp(Hs). A common retention window can close only while

    Hs < log((exp(HT)−1)/(HL₀)).

Call the right side divided by H the deadline D. If D ≤ 0, no future window works almost surely. If D > 0, the absence of any centre arrival from time −T through D rules out success for all future closing times at once. That event has probability exp(−κH(T+D)) > 0. Thus even unlimited future opportunity cannot guarantee shared retention. This is a bound on failure probability, not its exact value.

No calculation here makes a permanent common clock inevitable. Where the same population expands, a clock might instead persist by local renewal, phase relays, increasing retention or assembly of compatible conventions. Testing those options requires dynamics beyond the one-hop rule. [Clock Merger](CLOCK_MERGER.md) studies one renewal mechanism on a different geometry.

## Verification boundary

[Lean](ClockCommonPast.lean) proves the ball criterion in a real normed space, the intensity substitution, the cumulative integral and bounds, the quantile inequality and exponential series threshold, the limiting difference of shell integrals, the positive-mass and repeated-failure limits and the deadline algebra. The metric, Poisson law, geometrical counting and independence arguments, layer-cake interpretation and physical claims are analytical. [The checks](clock_common_past.py) evaluate 120 windows independently using the radial volumes, with rational integration on the old shell and quadrature on the young interval. This counts opportunities for alignment. It supplies no probability for actual universes.
