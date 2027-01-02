# Can a receiver inherit a timing pattern through one reversible contact at a time?

[Encounter law](CLOCK_RAY_ENCOUNTER.md) · [Earlier contact model](CLOCK_RAY_IMPRINT.md) · [Lean](RayEchoes.lean) · [Numerical checks](check_ray_echoes.py) · [Index](README.md)

Give a receiver $d$ rotating planes and one scalar port. Let it exchange a single component of its motion with each passing signal. **There is a frequency grid on which every initial receiver state is replaced in exactly $2d$ contacts in the worst case.** After separation the receiver continues the donor's waveform and can drive a third site. Its previous state leaves in outgoing signals.

The same grid uniquely maximizes expected energy delivered to an outgoing load in a separate finite contest below. The contest derives a preference for spacing. It does not derive the contact hardware or the existence of a donor.

## A fixed local interaction

In real dimension $N=2d$, let $R$ rotate the planes by angles $\theta_j$ per encounter. In complex notation the unit port $u$ has each component $1/\sqrt d$, with real inner product. An incoming real amplitude $s$ swaps with the current port component of $x$:

$$b=\langle u,x\rangle,\qquad y=x+(s-b)u,\qquad (x,s)\longmapsto(Ry,b).$$

Undo the rotation and swap again to recover both inputs. The squared norm plus squared scalar amplitude is conserved. A source state $p$ emits $s=\langle u,p\rangle$ and advances to $Rp$. **Emission is a supplied powered operation.** The swap conserves energy including its incident packet. Keeping the source intact while supplying a packet requires a separate resource.

In the frame rotating with the source, successive swaps write projections of the initial $p$ along $v_k=R^{-k}u$. Each removes the squared projection of the current error along $v_k$. If the vectors form an orthonormal basis, later contacts leave earlier writes intact. Thus at separation $x_N=R^Np$ for every initial $x$. Subsequent free advances agree by event index. A second identical receiver can repeat the operation. No history buffer, frequency fitting or per-contact change of port is needed. Matched rotation laws and delivery in order are required.

## Which spectrum wins a load contest?

Compare devices with the same $N$, unit port, $N$ incoming packets and equal contact costs. First use incident zeros. Start the receiver with mean zero and covariance $I$. Score only the energy in the outgoing packets. In the rotating frame put $Q_k=I-v_kv_k^\top$ and $L=Q_{N-1}\cdots Q_0$. The expected score is

$$N-\|L\|_F^2.$$

Indeed the residual is $Lx$, so its expected squared norm is the sum of squared matrix entries. For independent centered packets of common variance $q$, independent of the initial state, the same computation gives

$$N-(1-q)\|L\|_F^2.$$

The full scattering matrix is orthogonal. Its receiver row block $[L\ B]$ satisfies $LL^\top+BB^\top=I$, giving residual energy $\|L\|_F^2+q(N-\|L\|_F^2)$. This comparison depends on a resource gradient. At $q=1$ all spectra tie. Above one the preference reverses. The centered independent ensemble is a separate selection environment from the structured donor.

For $q<1$ the ceiling requires $L=0$. Each projection lowers rank by at most one. Equality after $N$ contacts forces every step to lose one dimension, so the next port direction must lie in the surviving image. Inductively this image is the orthogonal complement of all previous directions. Hence the $N$ directions must be orthogonal. This also proves the lower bound of $N$ contacts for universal replacement by this rule.

In the equal-weight plane model with angles in $(0,\pi)$ the unique winning multiset is

$$\theta_j=\frac{(2j+1)\pi}{2d},\qquad 0\le j<d.$$

Indeed the lag-$k$ inner product is the mean of the $k$th powers of the $N$ complex numbers $e^{\pm i\theta_j}$. Orthogonality makes all power sums from 1 through $N-1$ zero. Newton's identities then kill the intermediate coefficients of their monic polynomial. Its constant is one by conjugate pairing and even degree. The polynomial is $X^N+1$. Conversely its roots give the required zero sums by a geometric series. A repeated-rate device has only two accessible real directions and for $N\ge4$ cannot attain the ceiling. The optimum assumes unrestricted angles and this fixed contact horizon. It selects no absolute frequency in seconds. A population would still need variation, differential persistence and inheritance of the device parameters to evolve this optimum.

## Applying the result to actual intervals in the encounter model

For odd $d\ge3$ one grid angle is $\pi/2$. Use the other $m=d-1$ angles for the hidden oscillators in RayEncounter. Transduce each signed interval $s_k=\sigma_k\tau_k$ into the incident amplitude in fixed units. This uses the role and duration. It does not require a preset value of the donor's local scale $T$. Set the source coordinates to

$$p_{\rm mid}=\sqrt d\,T(\sigma_0-i\sigma_1),\qquad
p_j=\sqrt d\,T\epsilon P_j/m\quad(j\ne{\rm mid}).$$

Then $\langle u,R^kp\rangle=s_k$ directly. After separation the receiver uses the sign and magnitude of its own port to choose role and duration, rotating once per local event. The duration stays between $T(1-\epsilon)$ and $T(1+\epsilon)$. This reconstructs the timing and roles, with no claim to recover the original rotor positions. All grid modes satisfy $R^N=-I$, so this exact family is periodic and has freely variable initial phases. Its orbit does not densely explore a high-dimensional torus.

On this grid, additive errors $e_k$ over one block leave squared state error exactly $\sum_k e_k^2$ by orthogonality. An error smaller than $T(1-\epsilon)$ in Euclidean block norm preserves all subsequent signs by Cauchy-Schwarz. A clean second block repairs the first. A corrupted block copied onward without correction can perpetuate the corruption.

## Away from the grid

For any matched distinct angles in $(0,\pi)$ the first $N$ directions span. A vector perpendicular to them would have its first $N$ real port outputs zero. Expand into $N$ distinct conjugate exponentials and apply RayEncounter.identify to see every coordinate vanishes. RayEchoes.progress then gives strict norm decrease for each nonzero error over one block. Compactness of the unit sphere gives a contraction factor below one for each fixed spectrum. Later blocks are orthogonal conjugates, with the same factor. Hence arbitrarily accurate transfer is possible before separation, and free matched rotation preserves the remaining error. There is no uniform speed near repeated angles. Opposite motions at identical rates are invisible forever.

## Scope and reproduction

Lean checks nine results about a unit port, its inverse and energy, error reduction, retained projections, full transfer given orthogonal separating directions and strict progress unless every direction already agrees. The spectrum classification, statistical contest, timing realization, compactness and noise bounds are written arguments. Python exercises 64 two-generation grid cases, single-packet perturbations, two off-grid rates of convergence and a repeated-rate obstruction. It uses floating point. This model assumes a direction of transmission, a source of packets, access to outgoing modes and a matched receiver. It establishes no historical origin of biological inheritance or physical time.

~~~sh
python3 -B check_ray_echoes.py
file="$PWD/RayEchoes.lean"
(cd ../../lean/mathlib && lake env lean -j1 -DwarningAsError=true "$file")
~~~
