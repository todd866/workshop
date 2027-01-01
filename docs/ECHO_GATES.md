# Can sharing a gate change which memory rule pays?

Two resources independently choose among k identical gates. If they choose the same gate they face the same opening event. Whether they can pass together decides which memory rule benefits, even at identical rates of individual passage.

## Passage versus opening

Begin after the resident write in the [relocation comparison](ECHO_RELOCATION.md). Route each resource uniformly once before the first ordinary gap. Gates open independently with probability u. Crossing flips that resource's position bit. A wide gate admits both arrivals. A narrow gate facing two arrivals admits one chosen fairly if open. Routes and openings are independent of the initial position. Score one uniformly selected decision from two exchanges, keeping the ordinary gap probability 13/32 and both readers fixed.

| Gate | What is matched | When selective reset beats copying |
|---|---|---|
| Wide | Opening and passage both 5/16 | 1 through 4 gates |
| Narrow | Opening 5/16 | 1 through 44 gates |
| Narrow | Passage 5/16 | Never |

The middle comparison changes how many resources move. Interpreting it as an advantage from joint passage would be a mistake.

With probability 1/k the resources choose the same gate. Otherwise openings are independent. Write p for individual passage probability and j for joint passage probability.

* Wide gates give p = u and j = p² + p(1−p)/k.
* Narrow gates give p = u(1−1/(2k)) and j = u²(1−1/k). Setting u = 2kp/(2k−1) restores the target passage rate and gives j = p²[1−1/(2k−1)²].

Thus shared access raises the joint probability above independence when both can pass and lowers it under exclusion at matched passage. The earlier two-exchange comparison gives all three cutoffs.

## Can the extra slot pay for itself?

At matched passage charge one unit per mistaken decision, c per installed slot and a per gate that opens, including unused openings. Costs are nonnegative and apply once per contest. A wide gate has two slots. Each reader pays the same cost for its memory. Assume either design can meet its opening probability with no other expense.

One wide gate with selective reset minimises error. It achieves j = p, the largest possible joint probability. Both readers improve as j increases. Any design with at least two slots pays at least 2c and expects at least p openings since a resource can pass only if a gate opens. The wide gate attains both bounds. The remaining competitor is a single narrow gate with the copier, which opens with probability 2p.

The wide design is strictly cheaper overall exactly when

    c < 255658419 / 4398046511104 + (5/16) a.

With free opening the extra slot earns just 0.00005813 error units per contest. A costly opening can make a larger difference because one opening can serve two arrivals. If opening cost scales with gate width the two designs instead pay equal expected opening costs under a linear per-slot tariff.

[Lean](../lean/mathlib/Unification/Signalling/EchoGates.lean) checks the cutoffs given the passage formulas, the collision identity and the scaled loss comparisons. The [exact checker](../checks/verify_echo_gates.py) compares 150 gate configurations against the exchange kernel. The prices are assumptions in decision units. Physical energy costs, gate formation and evolution of access remain open.

Run `python3 -B checks/verify_echo_gates.py` from the root and `lake build Unification.Signalling.EchoGates` in `lean/mathlib`.

The [voluntary upgrade game](ECHO_SPONSOR.md) asks who pays for the second slot.

**Thesis.** A shared route can give a receiver a reason to retain a particular memory rule before either party sends an intentional message. The same route can favour the opposite rule when access is exclusive.
