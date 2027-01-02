# Can resonant relays reproduce a curved optical geometry?

[Lean](ActionRelay.lean) · [Reversible packet checks](check_action_relay.py) · [Stationary clock model](ACTION_RADAR.md)

The earlier clock example supplied two candidate metrics and computed their echo delays. Here we begin with pulse processing and recover a metric **compatible with the delays**. No coordinates enter the relay rule. The interaction rule, the rates and a reference update are supplied.

## What determines a link?

Take distinct positive integer charges and allow a bidirectional link only between $q$ and $2q$. This models a second-harmonic port. Factoring out powers of two sorts charges into chains with the same odd part. A missing intermediate charge breaks a chain. Lean checks adjacency on any consecutive ladder. The rule does not select the number two or fill absent modes.

A packet spends one local service interval $a>0$ at each endpoint on each passage. For rate $N_i$ relative to a central reference, define $Y_i=1/N_i$. Advancing by $a$ local cycles takes $aY_i$ reference cycles. Endpoint processing is sequential, with no other delays. Thus the one-way duration is

$$d_{ij}=a(Y_i+Y_j).$$

In integer steps take a reference period $T$ divisible by the charges and one turn per endpoint. The link takes $L=T/q_i+T/q_j$ steps one way. The packet position advances around $2L$ slots. At the far slot it adds the remote bit to its payload modulo two and leaves the remote bit unchanged. The first return is at $2L$, with the payload changed by that bit. At $4L$ the original state is restored. These are statements about a permutation and its unitary extension, not copying an unknown quantum state. The bit is a basis input. A superposed control can entangle with the payload.

## Where the geometry appears

Interpret half the round-trip duration as an optical interval and add these intervals along the chain. Let $X_{i+1}-X_i=d_{i,i+1}$. On successive doubled rates, $Y_{i+1}=Y_i/2$. It follows exactly that

$$Y_{i+1}-Y_i=-\frac{X_{i+1}-X_i}{3a}.$$

Conversely this slope together with the service law implies the doubling ratio. The entire chain lies on one affine function $Y(X)=Y_0-(X-X_0)/(3a)$. In the positive region the optical metric

$$ds^2=Y(X)^{-2}(-dt^2+dX^2)$$

has scalar curvature $\mathcal R=2(YY''-Y'^2)=-2/(9a^2)$. Lean constructs this interpolant and evaluates the scalar expression from [ActionRadar](ActionRadar.lean). This is a two-dimensional anti-de Sitter patch. Finite samples admit many other smooth interpolations. There is no derivation of Einstein dynamics, a holographic duality or a real light cone.

**Control.** With equal global service time, the optical spacing is constant, say $h$. For $N_0=1$ the same rate samples fit $Y=\exp(-X\log(2)/h)$, whose scalar curvature is zero. The difference comes from the service convention.

| Charges 2, 4, 8 and 64 reference steps | Local turns | Equal global waits |
|---|---:|---:|
| Echo from 4 to 2 and back | 96 | 64 |
| Echo from 4 to 8 and back | 48 | 64 |
| Ratio | 2 | 1 |

In central-clock cycles one step is $4/64$ and $a=1$. Echo times count unwrapped steps. The phase of a periodic clock alone does not count complete turns.

## A test that fails

Add a fourth-harmonic link between the outer sites. The direct route takes 40 steps one way. The ordered route takes 72. The skipped site's two processing intervals account for the entire difference. Lean proves that the three delays can no longer be distances on a line with the middle charge between the others. This does not rule out a different metric graph. It shows why interpreting all processing latency as physical distance requires an independent propagation model.

## A stationary history containing the relay

Take the previous conditional shell at phase zero and a packet with its control. Apply the diagonal shell update multiplying each amplitude by $\exp[-2\pi i(z_s+j)/T]$, together with the packet permutation. Write the combined unitary as $U$. Both factors return after $H=\operatorname{lcm}(T,4L)$ steps. The uniform history

$$H^{-1/2}\sum_{t=0}^{H-1}|t\rangle U^t|\psi_0\rangle$$

is invariant under a cyclic advance of the history register together with $U$, by reindexing. This adds an explicit finite history register. The packet schedule uses the same charge parameters as the clocks, but the two updates factorise. There is no microscopic trigger or feedback from the hidden clock coherences yet. Changing the initial remote bit compares two histories.

Lean checks the slot permutation, first return and payload, recurrence, both scalar evaluations and shortcut obstruction. The Python checks cover 66,048 permutation states, 73,728 history amplitude steps using exact modular exponents and chains through 19 sites. The history interpretation and optical metric identification are written arguments.

From the Workshop root with Mathlib built

~~~sh
python3 -B checks/shared-clocks/check_action_relay.py
d=$(mktemp -d)
cp checks/shared-clocks/Action{Exchange,Bath,Work,Lapse,Radar,Relay}.lean "$d/"
cd lean/mathlib
lake env bash -ec 'export LEAN_PATH="$1:$LEAN_PATH"; cd "$1"; for f in ActionExchange ActionBath ActionWork ActionLapse ActionRadar ActionRelay; do lean -j1 -DwarningAsError=true -o "$f.olean" "$f.lean"; done' _ "$d"
~~~
