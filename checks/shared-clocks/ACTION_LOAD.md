# When does a phase signal earn its cost?

[Lean](ActionLoad.lean) · [Bounded phase access](ACTION_QUERY.md) · [Exchange criterion](ACTION_EXCHANGE.md)

In a two-member example, both contributions maximise group power after costs. Withholding one contribution nevertheless pays the individual more unless the group pools enough of the net proceeds. A local sum can match the collective performance. A fixed positive price also obstructs an unlimited hierarchy of tests.

## A source that rewards prediction

An early phase cue is equally likely to be $\theta=\pm\delta$ with $\delta>0$. A later voltage source has open-circuit voltage $2\sin(z\theta)$ and unit series resistance. Write $s=\sin(z\delta)>0$. A controller must commit a signed current $u$ before the source is available. In a unit time interval its terminal energy is $u(2s-u)$ on the positive trial and $u(-2s-u)$ on the negative one. Negative returns count against the controller. This ideal contract assumes perfect execution and charges $c>0$ per cue interaction. There is no reward for matching a frequency in the scoring rule. The source waveform and advance commitment are supplied.

With currents $a,b$ on the two trials and average gross energy $G$, completing the square gives

$$s^2-G=(s-(a-b)/2)^2+((a+b)/2)^2.$$

The [bounded input model](ACTION_QUERY.md) implies $(a-b)/2\le n\delta$ after $n$ calls. Reversible translations reach the optimum by spreading the desired positive current $\min(s,n\delta)$ evenly over calls. Zero calls can use zero current. Thus the best net energy is

$$V_n=s^2-\max(0,s-n\delta)^2-nc.$$

Let $p=\lceil s/\delta\rceil$ and $d=s-(p-1)\delta$. The last call adds $d^2$ gross. Every previous call adds at least that much. For $0<c<d^2$ exactly $p$ calls win against every other count. At equality the last call ties. If $(p-1)\delta<z\delta-(z\delta)^3/6$ and $z\le p$, the sine bounds also give $p=\lceil z\rceil$. This recovers the earlier query cost for a range of cue separations. The two-point prediction task alone does not establish correct response at other angles.

## Who pays?

Give each of $p>1$ members one potential contribution. Split gross proceeds equally and charge contributors individually. A lone member withholding its contribution receives $(s^2-d^2)/p$ if the others use the best remaining response. A contributor in a full group receives $s^2/p-c$. Therefore individual and group incentives conflict exactly for

$$d^2/p<c<d^2.$$

Now pool fraction $w$ of net returns equally within the group, leaving fraction $1-w$ on the individual accounts. A contributing member in a full group outperforms a lone defector in the otherwise identical reoptimised group exactly when

$$w>\frac{pc-d^2}{(p-1)c}.$$

This is a comparison of one deviation with coordinated adjustment by the remaining members. It does not establish an evolutionary trajectory, the origin of pooling or resistance to all coalitions.

For $z=2$, $\delta=\pi/12$, $c=1/25$, we get $s=1/2$ and $p=2$.

| Contributions | Best group net | Individual outcome without pooling |
|---|---:|---|
| 0 | 0 | 0 each |
| 1 | 0.153260 | 0.096630 withholding, 0.056630 contributing |
| 2 | 0.170000 | 0.085000 each |

The threshold is approximately 0.581512. Lean brackets it strictly between 0.58 and 0.59.

## Controls and limits

* With a free summing channel, $n$ local devices each setting $u_i=\theta\min(s,n\delta)/(n\delta)$ attain the identical current in parallel. This pays for all $n$ interactions. The result selects total sensitivity in this task. It cannot distinguish coherent quantum processing from classical local pooling.
* If the load can react directly, a unit resistor automatically draws the matching signed current and receives $s^2$ without advance measurements. The timing constraint is essential.
* Since gross energy is at most one, nonnegative return requires $n\le1/c$. For every positive integer cutoff $K$, Lean checks that equal rates and gap ratio $1+1/K$ pass every [bundle comparison](ACTION_EXCHANGE.md) with first count at most $K$. If each first-type site requires a separate paid call, the resource cap prevents that test family from forcing an exact common action. A fixed resource per assembly and a resource that grows with assembly size lead to different conclusions.

Lean checks the scalar identities, attainable controller, score bounds for smaller and larger counts, sensitivity link, incentive thresholds, two-site bracket, local sum, passive match and finite obstruction. The source, accounting rules and mapping from sites to calls are modelling assumptions. The price is a resource charge with no identification with a universal erasure cost.

From the Workshop root with Mathlib built

~~~sh
d=$(mktemp -d)
cp checks/shared-clocks/Action{Exchange,Bath,Query,Load}.lean "$d/"
cd lean/mathlib
lake env bash -ec 'export LEAN_PATH="$1:$LEAN_PATH"; cd "$1"; for f in ActionExchange ActionBath ActionQuery ActionLoad; do lean -j1 -DwarningAsError=true -o "$f.olean" "$f.lean"; done' _ "$d"
~~~
