# How frontier physics fits in

Our picture is short. There is one thing: a high-dimensional, reversible whole. "High-dimensional" means that it has many ways to change. It does
not mean extra directions in space. When some of its modes hold what others read, there is a record. Records are three-dimensional and
have clocks. The whole is not in space and has no clock. Heat is what a record costs, and Einstein's equation says that none of that cost
is wasted. ([The premises](ONTOLOGY.md), and [the three-file proof](https://github.com/todd866/dimensional-unification).)

This page puts other people's work beside that. The third column is a **reading**: it says where a result would sit, not that the authors agree,
and not that it is evidence for us. Where something has been checked in Lean, the last column says what.

## Two results from December 2026

Both were made with OpenAI's GPT-Ada, and [OpenAI's post](https://openai.com/index/gpt-ada-physics/) describes them. They are preprints. Both have been
partly rebuilt in Lean here.

**A simpler model of an accelerating universe.** De Luca, Silverstein and Torroba, [*A Frontier de Sitter model in M theory*](https://arxiv.org/abs/2612.30255).

- *What it does.* M theory has eleven dimensions. The paper curls up seven of them, balances the energies stored in them, and finds a dip where
  the shape stays put with a little energy left over. That leftover energy makes the universe speed up.
- *How we read it.* The seven curled-up directions are ways for the whole to change, not small places. What the four-dimensional record sees is one
  number: the energy locked into how they are set.
- *What Lean says.* Given the paper's own error estimates, the dip exists and its energy is positive. In our terms, vacuum energy that is locked
  in this way fits in a whole exactly when it is not negative. ([#451](https://github.com/todd866/nine-fourths/pull/451))
- *Where we differ.* The paper starts with space and time and hides seven directions. We start with no space and no time. We do not predict the size
  of the acceleration: it is a free number for us.

**Particles on a grid, without the unwanted ones.** N. Craig,
[*Hamiltonian Formulation of Chiral Lattice Gauge Theories*](https://cdn.openai.com/pdf/e30847dd-30ae-4b10-94c2-d0797c97be47/hamiltonian-formulation-of-chiral-lattice-gauge-theories.pdf).

- *What it does.* The weak force treats left-handed and right-handed particles differently. Put such a theory on a grid and unwanted mirror
  particles appear. The paper pairs them up so that each costs too much energy to show itself, without breaking the symmetry of the force. Space
  is a grid and time runs smoothly, so it can follow events as they happen. OpenAI calls it a proof of principle.
- *How we read it.* The sites of the grid are ways to change, not places. The record sees only one hand because the pairing that holds the other
  back has never been registered. The `t` in the equations is a label, and not a clock.
- *What Lean says.* To read the pairing at any set of sites costs at least half the energy gap, which is more than the energy at which the mirrors
  are kept out. So nobody can look at the pairing for free. The paper's hardest step, that this works on a grid of any size, is not checked.
  ([#453](https://github.com/todd866/nine-fourths/pull/453))
- *Where we differ.* This is a theory of a force, and we do not have one yet.

## The main programmes

| Programme | Its idea | How we read it | Where we differ | In Lean |
|---|---|---|---|---|
| **Gravity as heat** (Jacobson) | Einstein's equation is the second law, applied to horizons | The closest to us. Our step from records to gravity is his argument | He takes entropy in proportion to area. We say what the entropy is of: records in the whole | the core theorem |
| **Decoherence and quantum Darwinism** (Zeh, Zurek) | The surroundings hold copies of what is seen, and interference goes | The same mechanism as our records | There are no "surroundings". The modes that hold and the modes that are read are parts of one thing | `record`, in the core |
| **Many worlds** (Everett), **Hilbert space only** (Carroll) | One quantum state is all there is | We agree that there is one state | They have to find the parts inside it. We start from parts: one mode for each prime | [§2.1](RIVALS.md) |
| **Time from relations** (Page and Wootters, Rovelli) | A system has time only relative to another part | We agree. There are as many clocks as there are things keeping count | For us a clock is a count of records, and records cost heat | the premises |
| **Bohm's implicate order** | The world we see unfolds from a hidden whole | Very close in spirit | His particle paths need one time for everything. We have no such time | [§2.3](RIVALS.md) |
| **Holography, and wormholes as entanglement** (Ryu and Takayanagi, Van Raamsdonk, Maldacena and Susskind) | Area measures entanglement, and space is held together by it | Space is what a cut through the whole looks like, so area should count what is held across the cut | It starts from a boundary that already has space and time. We do not | [§2.4](RIVALS.md) |
| **String and M theory** | Forces and gravity from strings and branes in ten or eleven dimensions | Its extra dimensions are more ways to change | It adds places. It also has all the forces, and we do not | [§2.9](RIVALS.md), #451 |
| **Loop quantum gravity** | Area comes in smallest pieces | Records can be counted, so pieces are natural | If area counted whole pieces exactly, nothing could ever cross a horizon. It can match them only nearly, and that is enough | [`WholeCells`](../lean/dimensional-unification/DimensionalUnification/Hangs/WholeCells.lean) |
| **Causal sets** (Sorkin) | Spacetime is a list of events and which came before which | The order of records is like that | The grain is in the record. The whole is not a list of events | [§2.5](RIVALS.md) |
| **Amplituhedron** | Particle scattering comes from a shape with no space or time in it | A clear sign that space and time are not where physics starts | It gives scattering, and has no records or heat | [§2.8](RIVALS.md) |
| **Constructor theory** (Deutsch, Marletto) | Physics is which changes are possible and which are not | "No record without heat" is a law of that kind | We say what the thing is that changes | [§2.6](RIVALS.md) |
| **Wolfram's hypergraphs, Tegmark's mathematical universe** | Physics is a computation, or is mathematics | For us, pure mathematics is how the reversible whole works | A computation runs step by step on a clock. The whole has no clock | [§2.7](RIVALS.md) |

The section numbers are in [RIVALS.md](RIVALS.md), which has the exact Lean statements and how far each falls short of the real theory. Several of
them are small models of the idea, and not the theory itself.

## What they have that we do not

- **The other forces.** The Standard Model, and string theory, have the strong, weak and electromagnetic forces. We have none of them.
- **The numbers.** We do not predict the strength of gravity, the masses of particles or the size of the acceleration.
- **A century of tests.** Where we agree with known physics, that physics is what was tested, not our account of it.

## What we have that they mostly do not

- **One account of a record**: what it is, what it costs, and why it looks three-dimensional while the thing that made it is not.
- **A reason why low-dimensional theories do not fit together.** Two records that see different modes cannot be turned into each other by any
  rule. They meet only in the whole (`never_translates`, `join_needs`).
- **A list of what is assumed**, short enough to argue with.
