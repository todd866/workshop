# Workshop

**This is where the work in progress lives.** It holds the machine-checked mathematics behind an attempt to unify physics, and whatever grows out
of it, before any of it is finished. Expect loose ends, more than one attempt at the same thing, and files that later disappear.

> "[T]he measurable world is full of three-dimensional records, but all of them are produced by higher dimensional systems, and so
> no physics unification can take place in low-dimensional space because the joins between things are high-dimensional. That's all
> the thesis is."
>
> Ian Todd, 22 December 2026

## If you want something finished

| Repository | Its job |
|---|---|
| [Dimensional Unification](https://github.com/todd866/dimensional-unification) | The smallest form of the thesis that a computer has checked: three short Lean files. **Start there.** |
| [Nine fourths](https://github.com/todd866/nine-fourths) | The proofs behind the *BioSystems* paper on pulses, intelligence and time |
| [Deep Thought](https://github.com/todd866/deep-thought) | How much of a mathematical world can change without any one observer seeing it |
| [42](https://github.com/todd866/42) | Ethics, law, politics and religion |

When something here is settled and one of those needs it, it moves there.

## What is on the bench

- **[Shared clocks](checks/shared-clocks/README.md)** asks how limited storage and competition can bring local counts into agreement. The guide compares overlapping mutations with finite populations in which one proposal resolves at a time.
- **[First returns and the matrix trace](docs/FIRST_RETURN_TRACE.md)** shows how a measured near return certifies exact averaging on a comparison cycle. Five symbols work in the example. Six fail even though all pairwise checks pass.
- **[Open-channel packing](docs/OPEN_CHANNEL_PACKING.md)** gives a uniform upper bound on distinct Fourier records for two crossing waves. The note includes the written proof, Lean checks of supporting steps and numerical controls.
- **[The full version of Dimensional Unification](lean/dimensional-unification)**: everything that hangs off the three short files. Each file in
  [`Hangs/`](lean/dimensional-unification/DimensionalUnification/Hangs) opens with what it shows and what it takes for granted.
- **[The main library](lean/mathlib)**: clocks, records, heat, gravity, turbulence, matrix multiplication and games. [LIBRARY.md](LIBRARY.md) is the
  guide, and [docs/CATALOGUE.md](docs/CATALOGUE.md) lists every module.
- **[The premises](docs/ONTOLOGY.md)**, in plain words. Read these before the physics.
- **[How frontier physics fits in](docs/FRONTIER.md)**: string theory, holography, many worlds and others, beside our picture.
- **[Guides](guides)** to single topics, and exact-arithmetic checks in [Rust](rust).

<!-- stats -->
1,998 Lean files, 47,726 theorems and lemmas, 959,128 lines across `lean/` (`lean/core`: 9 files / 433; `Whole/`: 28 files / 339; `Unification/`: 1,603 files / 41,066; `Speculative/`: 11 files / 195; `Vendor/`: 15 files / 498; `lean/pulse`: 98 files / 2,271; `lean/dimensional-unification`: 155 files / 2,140; bridges and helpers: 79 files / 784).
<!-- /stats -->

Lean checks that each proof follows from its statement. It cannot say whether the statement is the right physics. That is the open part, and it is
why the files list their assumptions.

The split from nine-fourths is recent, so some of the paper's own files are still in both places.

## Check it

```bash
(cd lean/dimensional-unification && ./verify.sh)           # the physics
(cd lean/mathlib && lake exe cache get && lake build)      # the main library
```

Both need [elan](https://github.com/leanprover/elan). The first run downloads a prebuilt Mathlib. The main library takes much longer than the physics.

## How this repository is kept

Work starts in a private copy. What reaches its main branch is checked for private details and then published here, one commit at a time. So
issues and suggestions are welcome, and a pull request will be carried across by hand rather than merged with the button.

Apache 2.0. See [LICENSE](LICENSE).
