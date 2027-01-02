# Can four different rhythms pass on a relationship without copying their individual phases?

[Shared receiver](CLOCK_RAY_COINCIDE.md) · [Lean](RayQuartet.lean) · [Finite check](check_ray_quartet.py) · [Index](README.md)

A receiver in any initial configuration can acquire one collective phase from another quartet. A reversible transfer leaves the old distinction in a carrier. With five phase values, exactly five distinguishable carrier states suffice and are necessary under the constraints below. The receiver still has 125 possible configurations for each transmitted value.

## A relationship that survives drift

Use angles modulo a turn, or residues modulo $q\ge2$. Define

$$S(a)=a_1+a_2-a_3-a_4.$$

Increments with $x_1+x_2=x_3+x_4$ preserve $S$. For example, speeds $(1,4,2,3)$ in common units have this property although no two speeds coincide. The relation is invariant under a common phase shift too. This is neutral persistence. A perturbation changing $S$ persists as well, so there is no attraction back to the old value.

## Local transfer

Let $a$ be the sender, $b$ the receiver and $e$ the initial carrier phase. Each corresponding pair has matched drift during transfer. At each of four ports, add the sender phase and subtract the receiver phase from the carrier, reversing both signs at ports 3 and 4. Each addition is reversible. Equal increments within a pair cancel. Contacts can therefore occur at unrelated times and in any order, provided the pair difference is sampled together, the carrier holds its phase and every port is visited once before the write.

The carrier now holds $h=e+S(a)-S(b)$. Add $h$ to the first receiver phase, leaving the carrier intact. In a frame following free drift,

$$b'=(b_1+h,b_2,b_3,b_4),\qquad S(b')=S(a)+e.$$

Subtracting $h$ restores $b$ and reversing the port additions restores $e$. At $e=0$ the sender keeps its tag and the receiver acquires it. The write port can be chosen elsewhere with the corresponding sign. The wiring, completion condition and matched partners are supplied. A mismatch at each sample adds its signed phase error to the copy. The absence of a common sampling instant does not eliminate the need for causal order.

For a uniform independent receiver, its last three phases remain independent uniform values. Given the output tag, any three output phases uniquely determine the fourth, with coefficient $+1$ or $-1$. Thus every triple is uniform independently of the transmitted value. This statement concerns receiver phases alone. A comparison of the receiver before and after transfer has additional information.

## Where the displaced distinction goes

Fix the sender, the prepared carrier and the last three receiver phases. Varying the first phase gives $q$ inputs with a single required receiver output. Reversibility requires at least $q$ distinguishable residual states if the sender is unchanged. The displayed construction attains this bound. Even if all four receiver phases can change, fixing the tag leaves only $q^3$ receiver outputs for $q^4$ inputs, giving the same bound by counting. Repeating with fresh arbitrary receivers and retaining all copies requires at least $q^m$ residual states for $m$ receivers by the same argument.

A spent carrier cannot simply be treated as clean. For an independent uniform initial receiver, $h$ is uniform even conditional on the sender. Reusing it unchanged on a fresh receiver gives a uniform tag error. More generally a permutation of a fully uniform receiver and carrier, conditional on a fixed unchanged sender, leaves their joint distribution uniform. Exact copying from that ensemble requires another resource.

## A competitive advantage under a specified load

Route two equal-energy coherent paths through phase shifts $S(a)$ and $S(b')$ to a balanced combiner. Let $E$ be their total incident energy. The useful output receives $E|1+\exp(i e)|^2/4=E(1+\cos e)/2$ in radians. The complementary output carries the rest. This assumes a device that can implement the signed shifts.

For a uniform sender tag, an independent receiver and a receiver locked internally to one common phase each average $E/2$ at the useful port. The latter always has tag zero. If the relay costs an extra $c$ per transfer including carrier preparation, and $\rho$ is the mean cosine of its error, its mean net return beats both exactly when

$$E\rho>2c.$$

For a clean carrier with probability $p$ and otherwise independent uniform phase, $\rho=p$ by cancellation of the roots of unity. At $c=E/8$ the relay wins for $p>1/4$. The comparison assumes equal base costs and conversion of useful output to competitive return. A fixed zero sender tag removes the advantage over internal locking. Other receivers that reproduce the same tag can tie the relay. No conclusion follows that diversity itself is selected, that the channel assembles spontaneously or that the work cost equals a heat bound.

## Checks

~~~sh
python3 -B check_ray_quartet.py
file="$PWD/RayQuartet.lean"
(cd ../../lean/mathlib && lake env lean -j1 -DwarningAsError=true "$file")
~~~

Nine Lean lemmas cover drift, port algebra, writing and inversion, unique completion, the fixed-three storage bound, energy algebra and the scalar payoff comparison. The distribution, multiple-copy counting and physical interpretation are written arguments. Python checks 15,000 five-phase port schedules and 15,625 sender-tag, receiver and carrier combinations. It uses the sender tag reduction for the second enumeration. This copies one four-body observable. Copying the dynamics that maintain an attracting family remains open.
