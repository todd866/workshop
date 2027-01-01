# Can the unused output of a shared clock prepare its own memory?

[Lean proof](KitTape.lean) · [Exact replay](kit_tape.py) · [Selection experiment](KIT_GATE.md) · [Packet model](KIT_YIELD.md)

The earlier experiment gave each copying gate a clean bit. Here **every
newly admitted triangle can prepare all those bits and two registers for
the inherited rule**, starting with arbitrary contents in those cells.
The old contents end up in the phases of packets the work account did
not use. Every packet keeps its energy. Running the exchange backwards
recovers the old contents and phases.

There is a sharp trade between local timing information and communication.
The two links can process their own phases separately. In the worst case
they must exchange two bits each way in the specified swap model. Give
each link access to just one more local fact, whether its last difference
pulse was silent, and **one bit each way is necessary and sufficient**.
The fact stays intact. It is a local event record, with no external clock.

The source of order is the restriction on incoming phase histories.
Independent fresh packets with unrestricted phases would not provide the
same resource. The construction assumes a machine able to reversibly
rearrange discrete packet labels. Its existence in a fluid, a biological
system or a quantum field is open.

## What does the clearing device receive?

On each side link of the [triangle](KIT_GRAFT.md), the two complex inputs
use cubic roots of unity z and w. The sum port goes into the old work
account. Retain the successive difference packets (z−w)/2. A pulse is
zero for equal phases. The other six ordered pairs yield six distinct
amplitudes, all of squared magnitude 3/4. The exact check uses integer
coordinates in the basis 1 and exp(2πi/3).

The device leaves the zero locations and the first nonzero packet intact.
It operates on the ordered nonzero packets only. The first pair names
its two roots 0 and 1 and the remaining root 2. Express later pairs in
this local frame. With m nonzero packets the relative tape has
6^(m−1) states. Each link keeps its own frame. Reversing the relabelling
on output restores absolute orientations. The device has no access to
the absolute frame, word, angles at other sites, gaps, trial duration
or other records. The timing variant can additionally read the final
pulse's occupancy. The two sides have fixed local roles.

The incoming histories are restricted by the actual turn rules. The
outgoing packets may use the entire relative alphabet, including shapes
the source would never have generated as a trial. Requiring outputs to
remain in the input support would remove this way of clearing memory.
Each trial uses fresh packets. The processed outputs never drive another
trial. No auxiliary blank for storing a second copy of a waveform is
assumed. Access to the spent packets in their local order is assumed.

The replay retains all 27 choices of absolute starting phases for every
one of eight directions and 24 successful proposals after accounting
for the fourfold multiplicity of the replaced word. The resulting
5,184 histories give 68 ordered length pairs. The two sides can use
different numbers of pulses. Defining a last pulse uses the inherited
thirteenth joining event. It does not impose a shared period.

## What needs to be cleared?

Each new side has a dirty register with 25 possible values and a bank of
nine dirty binary cells. Each distributed protocol also gives each link
one or two separate reserve bits, matching the swap width. These start
in arbitrary states. The joint protocol needs no reserve. The quote and
payment rule are unchanged. For a side credited g quarter-units, at most

    k = floor(63 g / 307) = floor(63 g / 308)

paid gates can act. The equality is checked on every attainable account.
A bypass can fit one extra offer without using a gate bit. Charge for
failed offers as before. The upper bound k allows every paid offer to
consume a fresh zero even if its trial fails. Only the required prefix
of the bank must be cleared. The device allocates a prefix large enough
for every history it cannot distinguish. This can exceed k for the
particular trial. All bank cells beyond that allocation stay unchanged.

Once both registers are zero, add the winning parent's rule index modulo
25 into each while the winning contact is present. Subtraction reverses
the operation. One register per side suffices for the two-slot rule.
The first slot reads the register. The other reads that same register
unless the original independent 1% defect flag selects a fresh uniform
rule, fixed for that link. The two slots still compete on the original
terms. This realises their joint distribution with one inherited register
per side. It still assumes a readable winning contact, the two-slot
circuit and the random inputs.

The operation runs only after admission. It changes neither sign nor
cursor, and never draws from the sum port. Retain the old surcharge as a
device cost. With these assumptions the clearing stage composes with
[the selection result](KIT_GATE.md) without changing any offspring law.
It replaces the recurring supply of prepared rule registers and gate
bits after a funded seed. It does not initialise the original seed,
build the hardware, erase the entire ledger or explain why the source
provides these structured packets.

## How can a reversible device clear anything?

Fix the accessible length sector. Write S for the allowed relative
histories, T for all output tapes and d(s) for the number of settings
of the cells to clear on history s. Other cells must stay as they are.
There is a permutation doing the job exactly when

    sum over s in S of d(s) ≤ |T|.

For necessity take all unused cells initially zero. There are as many
distinct inputs as the sum on the left and every final memory is zero.
Only the output tape distinguishes them.

For sufficiency assign each history a block of d(s) tape ranks. Put
that history at offset zero in its block by a reversible renumbering.
Exchange the offset with the cells to be cleared, leaving the other
digits alone. Undo the renumbering. This is an involution even on
unreachable states. The code completes the partial renumbering by
closing disjoint paths. No lookup table of all possible output states
is needed. Lean proves the general capacity equivalence and checks
that the exchange is its own inverse. The replay implements the block
construction.

## How much information must travel between links?

First let each link use only its own nonzero length m and relative
shape. For each shape s take the greatest required k(s) among compatible
trials. The demand for a register of size D is D times the sum of
2^k(s). The worst independent link supports only **six** rule values,
well short of 25.

| Nonzero packets | Sum of 2^k(s) | Local action before exchange |
|---|---:|---|
| 4 | 32 | Leave two gate bits dirty |
| 5 | 64 | Leave two gate bits dirty |
| 6 | 288 | Clear the full request |
| 7 or more | varies | Also clear two reserve bits |

In every admitted trial, a side with four or five nonzero packets has
a partner with at least seven. The latter can always clear two additional
initially arbitrary bits. If a short side is present, swap its two
remaining dirty bits with these reserve bits. The only communication
of memory contents is this swap. The switch connecting the two sides
uses the short/long roles determined by the lengths. The reserve ends
up holding the displaced bits. The exchange is reversed before undoing
the local permutations.

**Why two?** Fix lengths (4,8). Two relative shapes occur on the first
link and both require four gate bits. It must distinguish

    2 × 25 × 16 = 800 inputs.

After clearing, its own relative tape has only 6³ = 216 states. With
the local route fixed, a reversible link can reconstruct its initial
state from its final state and what it sent. Reverse its last local
operation and restore the outgoing symbols at each exchange. This works
even if its partner initially knew which shape it had. Three possible
outgoing transcripts give at most 648 distinctions. Four are necessary.
This bound fixes the route, available side information and blank target,
with other local cells unchanged. It does not count information sent
through optional silence, routing or variable timing as free. In the
equal-width swap architecture the sharp worst case is two bits each
way. It is a lower bound on outgoing information from the short side,
not a general lower bound on traffic in the reverse direction.

**What changes with the last pulse?** At m = 4 the first nonzero pair
is (0,1) in its frame. The remaining three ordered pairs are either

    (1,2), (2,0), (0,1)     or     (2,0), (1,2), (0,1).

For a fixed side, the final pulse's occupancy distinguishes the two
shapes exactly. The association reverses on the other side. Conditioning
on that bit leaves 25 × 16 = 400 inputs. They still exceed 216, so zero
exchange fails. Leaving just one bit dirty requires 25 × 8 = 200 states
and now fits. At length five, leaving one bit dirty needs 25 × 64 / 2 =
800 states and 6⁴ = 1,296 are available. All longer links can already
meet the request or supply a reserve. The timing bit is read in place
and unchanged. Its physical acquisition cost is outside this comparison.

## What is the value of the correlation itself?

A second architecture can process the two tapes jointly. It sees the
pair of nonzero lengths and the two relative shapes, without the last
occupancy bit. Compare actual pairs with a control which recombines
all left and right histories independently within each length pair.
This preserves the possible histories of each side. It changes which
ones must be handled together. These are zero-error support bounds.

| Required bits per side | Actual pairs, maximum D | Recombined, maximum D |
|---|---:|---:|
| Fixed at each side's worst value within the length pair | 25 | 15 |
| Maximum for each side given the pair of observed shapes | 62 | 40 |

Here D is the number of values per rule register, identical on both
sides. For each pair of shapes use the separate maxima of k on the two
sides. The requested numbers of gate bits must be fixed by the permitted
information. A device that reads more of the history has a different
problem.

Lengths (6,6) uniquely limit all four cases. There are 6^10 = 60,466,176
relative output tapes, 23 admissible shape pairs and eight shapes on each
side. With fixed allocation the two demands are D² times 23 × 2^12 or
64 × 2^12. With adaptive allocation the corresponding factors are

    16 × 2^7 + 4 × 2^8 + 3 × 2^12 = 15,360
    (4 × 2^3 + 2 × 2^4 + 2 × 2^6)² = 36,864.

The fixed fit at 25 depends on the allocation convention. Adaptive
clearing can support all 25 rules even after recombination. The actual
pairs still allow an extra binary cell per side alongside the 25-way
register, since 25 × 2 fits below 62 and above 40. None of these counts
establishes an optimal number of rules for nature.

## Verification and limits

Run `python3 -B kit_tape.py` here with Python 3.10 or later. It uses
`kit_graft.py` and `kit_yield.py`. The replay checks all histories,
the original work balances, the two distributed protocols, all 25 rule
writes and the four joint capacity cases. It makes 31,104 distributed
and 72,012 joint round-trip checks. The samples of dirty memory and
out-of-support ranks supplement the general proof.

Use Lean 4.36.0 in mathlib fc4f59e577feb1a4956671bc04ac18aaaf8cd842
and run `lake env lean -DwarningAsError=true /path/to/KitTape.lean`.
The 17 theorems cover the general counting and permutation arguments,
the transcript bound and numerical inequalities. The enumeration of
histories, its physical interpretation and the composition with the
selection model are outside Lean.

Energy preservation means the listed packet energies are unchanged and
the digital memory levels are taken to be degenerate. The model has not
derived an energy-free physical implementation of the permutation, a
quantum operation on nonorthogonal states, or a mechanism for restoring
the spent phase histories for another cycle.
