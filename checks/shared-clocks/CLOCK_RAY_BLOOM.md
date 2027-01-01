# Can a shared shaft sustain private rhythms on steady power?

[Driven precursor](CLOCK_RAY_DRIVE.md) · [Lean](RayBloom.lean) · [Exact checks](clock_ray_bloom.py) · [Index](README.md)

In the preceding model each station received its own sinusoidal input. Here every incoming power supply is constant. A station whose local oscillation decays alone can sustain it indefinitely after joining its neighbours, without receiving any periodic instructions.

The same shaft that distributes power can time the readout. On a settled network with known, distinct phase advances per turn, **one complex sample per turn for $n$ turns distinguishes all $n$ private phases**. The phase advances can be incommensurate. Two stations with identical advances can hide which phase belongs to which station at exactly the same power. Energy selects a useful internal motion in this design but does not select a uniquely readable code.

| Five stations, five units of incident power | Mean net power |
|---|---:|
| Independent stations | 4.666667 |
| Common shaft with all private ports clamped | 4.998320 |
| Common shaft with private ports free | 4.999000 |

The last advantage over the clamped design is small. It comes from absorbing what the clamped shaft reflects. All designs use the same sources and fixed loads. A freely retuned load would change the contest.

## A reversible local law and a directed supply

At each site take an unwrapped shaft angle $\theta$, speed $v$, and two real two-component states $z_+,z_-$. Write $x=|z_+|^2$, $y=|z_-|^2$, and $J(a,b)=(-b,a)$. The stored energy is $(v^2+x+y)/2$, plus spring energies. An ideal nonlinear coupler presents speed $s=v+x-y$ to a supply line. Its equations are

$$\dot\theta=v,\quad \dot v=F+Q+T,\qquad
\dot z_\pm=\pm\alpha v J z_\pm \ \pm Fz_\pm+P_\pm.$$

Here $F$ is the supply effort, $Q$ the shaft load effort, $T$ the torque from ordinary positive springs between neighbours, and $P_\pm$ the internal load efforts. Each $\alpha$ is a fixed local ratio. The rotational term does zero work. The work of $F$ is exactly $Fs$, including its action on the private states. We posit this ideal port law. We have not built a mechanical realisation or established a Hamiltonian formulation.

For each line, incident and outgoing waves $A,B$ obey $A+B=w$ at its port speed $w$ and exert effort $g(A-B)$ with impedance $g$. Their power difference is that effort dotted with $w$. The supply sees $s$, the shaft load sees $v$ and the two internal loads see $z_\pm$. Only the shaft load has impedance other than one.

Reverse time by keeping positions, negating $v$ and exchanging $z_+,z_-$ with reflection $R(a,b)=(a,-b)$. Then $s$ reverses. Exchange incoming and outgoing waves with negation on scalar ports, and exchange the two internal ports while swapping their waves with reflection $R$. This is an involution. It keeps scalar efforts, exchanges internal efforts with $-R$, and reverses the equations since $RJ=-JR$. Retaining both internal directions matters to this argument.

Now prepare a constant incident supply $A=1$ at every site with no incoming load waves. Then

$$F=2-s,\quad Q=-gv,\quad P_\pm=-z_\pm,\qquad
\dot x=2(F-1)x,\quad\dot y=-2(F+1)y.$$

Useful power is $gv^2+x+y$. Adding its value, the reflected power $(s-1)^2$ and the rate of change of stored energy gives exactly one per site after summing and including the springs. This boundary preparation singles out a direction. The reversed solution needs the outgoing waves sent back in. Sustained power needs continuing fresh input. A finite observation can use long finite incident packets.

## Activation by joining

Take a connected group of $m$ stations with total shaft load $G=\sum_i g_i>0$. At $c$ sites the two private states are clamped at zero. At the others require $x_i(0)>0$, however small. The limiting rate $V$, private squared amplitude $X$ on each free site and total reflected power are

| Condition | $V$ | $X$ | Reflection |
|---|---|---|---|
| $G\le m$ | $2m/(G+m)$ | 0 | $m((m-G)/(m+G))^2$ |
| $G>m$ | $(m+c)/(G+c)$ | $1-V$ | $c((G-m)/(G+c))^2$ |

In both cases $y_i$ tends to zero. At an active site $F_i^*=1$. At a quiet or clamped site $F_i^*=2-V$. Summing the steady torque balance $\sum_i F_i^*=GV$ gives the table. The connected spring Laplacian supplies offsets balancing the remaining individual forces because they sum to zero. All shaft speeds approach $V$ and the relative angles settle.

For convergence subtract this rotating solution and take kinetic and spring energy of the errors. Add at each free site

$$\frac12\left[x-X-X\log(x/X)+y\right],$$

using $(x+y)/2$ when $X=0$. This quantity is nonnegative. Differentiating the full sum and cancelling spring terms gives, at each free site,

$$-g_i(v_i-V)^2-(F_i-F_i^*)^2-(1-F_i^*)x_i-(1+F_i^*)y_i.$$

At clamped sites keep just the first two terms. The derivative is nonpositive. Modulo a common angle the error sublevels are compact, with $x$ bounded away from zero wherever $X>0$. A limit orbit must keep this function constant. Hence $v_i=V$, $F_i=F_i^*$, $y_i=0$ and then $x_i=X$ at every free site. Only the balanced relative angles can maintain these speeds. This proves convergence without restricting the initial shaft phases or speeds.

At finite times $x_i(t)=x_i(0)\exp(2\int_0^t(F_i-1)\,ds)$. A declining seed can revive when its group changes. An exactly vanished seed cannot. A join after any finite wait differs from reinitialising at the exact limiting zero. No uniform recovery time for arbitrarily weak seeds is claimed. For example, if a site initially runs alone at $g=1/2$, its squared amplitude tends to zero. In a group with $G>m$ it approaches a positive value.

## Why neighbouring groups can get there

Use two fixed shaft loads, $1/2$ and $1+\varphi/2$, where $\varphi=(1+\sqrt5)/2$. Orient them in any order on a path. Allow all private ports to operate. For $a$ low sites and $b$ high sites define the excess

$$E=G-m=(\varphi b-a)/2.$$

The loss of a group with mean load $u$ is $m f(u)$, where $f(u)=((1-u)/(1+u))^2$ for $u<1$ and zero otherwise. A group above threshold absorbs all incident power. A group below it reflects some.

Choose total low and high counts $(p,q)$ starting at $(1,1)$ and iterating $(p,q)\mapsto(2p+q,p+q)$. These are consecutive Fibonacci counts $(3,2),(8,5),(21,13),\ldots$ after the first step. They preserve $p^2-pq-q^2=-1$. Thus $\delta=\varphi q-p=1/(p+(\varphi-1)q)>0$ and $q\delta<1$.

Every split leaves at least one group below threshold. Otherwise by irrationality every group would have positive excess. For any proper block we would have $0<\varphi b-a<\delta$. But

$$bp-aq=q(\varphi b-a)-b\delta$$

would be an integer strictly between $-1$ and $1$. Zero is impossible because $p,q$ are coprime and the block is nonempty and proper. This is a sufficient family. For example, two copies of $(1,1)$ can instead stay separate, both absorbing everything and saving one link.

### The local price

Let $n=p+q$. A link costs $\lambda$ per unit time. Permit a merger when its extra steady output pays the link cost with a positive surplus. Assume that the two groups can divide that surplus after preserving existing credits, keep accepted links and eventually take an available profitable step. An offset at contact can set zero initial spring strain. No phase or oscillator count enters the reward.

For $0<\lambda<1/(16n^3)$ every maximal sequence of such mergers connects the path. The ingredients are as follows.

* **Two groups below threshold with unequal mean loads.** On $(0,1]$ the tangent remainder of $f$ at $y$ is at least $(x-y)^2/4$. The gain for sizes $m,k$ and means $x,y$ is therefore at least $mk(x-y)^2/(4(m+k))$. Distinct high fractions differ by at least $1/(mk)$ and the two loads differ by more than one. This yields at least $1/n^3$.
* **One below and one above.** Any nonempty group has $|E|\ge1/(2m)$ since $|(\varphi b-a)(a+(\varphi-1)b)|=|b^2+ab-a^2|\ge1$ and the second factor is at most $m$. Let the deficit be $D$ on $m$ sites and the surplus $H$ on $k$. If $H\ge D$ the full loss recovered is at least $D^2/(4m)$. Otherwise the original loss is $D^2/[m(2-D/m)^2]$. After merging its numerator drops to $(D-H)^2$ and the denominator grows. The saving is at least $DH/(4m)$. Either way it is at least $1/(16n^3)$.
* **Existence of a next move.** Any disconnected partition contains a group below threshold and one above since total excess is positive. There is a neighbouring pair of opposite signs. Joining at strictly positive surplus reduces the group count. At most $n-1$ links are added.

Consequently even the best disconnected free design falls short after charges. Clamping cannot improve any component's output and strictly reduces it in the connected group. This compares limiting rates with unrestricted waiting, transferable returns and fixed loads. It does not derive an institution for sharing gains, a mechanism for testing mergers, or a growth rate under finite deadlines.

## Reading the private states on the common turns

Identify each pair of real coordinates with a complex amplitude. For a nonzero positive-branch state, $\dot{\arg z_i}=\alpha_i v_i$. Its phase minus $\alpha_i\theta_i$ is conserved modulo a turn. This is genuine retention of initial distinctions. Once the rates have settled, the phases advance in fixed ratios to one common angle. They need not have independent rates of change or any common period.

On an exact settled orbit, read at successive full turns of any one shaft. A fixed lossless mixer can take the normalised sum of the $n$ outgoing positive-branch signals as one of its outputs. Keep the other outputs in the energy accounting. Suppose propagation delays are matched or known and included in the initial phases. With $u_i=\exp(2\pi\mathrm i\alpha_i)$ the complex readings are

$$Y_k=\frac{1}{\sqrt n}\sum_i a_i u_i^k,\qquad 0\le k<n.$$

Each $a_i$ is the initial complex amplitude at the first reading. For known, distinct $u_i$ these samples determine them all. Subtracting $u_j$ times a sample from the following sample eliminates mode $j$ and leaves every other coefficient multiplied by a nonzero difference $u_i-u_j$. Induction proves uniqueness. No periodicity is used. If the $u_i$ are all $n$th roots of unity without repeats, the inverse is simply $a_j=\sum_k Y_k/u_j^k\,/\,\sqrt n$.

Two equal advances instead permit a swap of distinct equal-radius states without changing a single sample. Even setting every ratio to zero, leaving static internal coordinates, preserves the power calculation. Thus ongoing useful **private amplitude** is selected among the available clamps and couplings. Rotation, distinct gearing, the mixer and its use are supplied. Energy alone does not explain why this readout would evolve.

**A cost of scale.** On the connected free branch, $X=E/(n+E)$ with $E=\delta/2$. Since $n/2\le p+(\varphi-1)q\le n$, the excess lies between $1/(2n)$ and $1/n$. Each squared amplitude is of order $n^{-2}$ and their combined power $nX$ is of order $n^{-1}$. With the root-of-unity settings, orthogonality gives $\sum_k |Y_k|^2=nX$. The count of phases grows while the total signal in those samples shrinks. Noise, nearly coincident advances, transients and the cost of retaining precise samples all matter. This exact readout makes no fixed-precision guarantee.

## Checks and boundaries

The five-site comparison uses three low and two high sites and $\lambda=1/(32\cdot5^3)$. All links are charged in the two connected designs. The roster of loads, initial nonzero seeds, gearing and steady supply are inputs. No global pulse is imposed. The equations still use physical time.

Run [the exact checks](clock_ray_bloom.py) with Python 3.10 or newer here. Run [the Lean file](RayBloom.lean) from a Mathlib project using Lean 4.36.0.

```sh
python3 -B clock_ray_bloom.py
lake env lean -j1 -DwarningAsError=true /path/to/RayBloom.lean
```

* Python uses exact rational pairs in the quadratic field generated by $\varphi$. It checks 2,328 proper subcounts through population 89, and 5,271,716 paths with placements and link patterns for populations 2, 5 and 13. These reduce to 838 distinct neighbouring count comparisons. Only displayed decimal values use floating point.
* The 31 Lean statements check local reversal and energy algebra, derivative factors for storage, the equilibrium formulas, count and merger inequalities, and the discrete sample identities including uniqueness for arbitrary distinct advances. The continuous dynamics, convergence, global assembly argument, port realisation and connection to the sampler are written arguments. The numerical comparison uses the steady formulas. It is not a trajectory experiment.
