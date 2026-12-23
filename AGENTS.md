# Working in the workshop

New Lean and work in progress go here, on any part of the programme. The finished repositories each have one job: `dimensional-unification` is the
three-file core, `nine-fourths` is the *BioSystems* paper, `deep-thought` and `42` are their own subjects. Do not add new work to those by default.

- **Two copies.** `workshop-private` is the working repository. `workshop` is public and is only ever written by `public-mirror`. Never push to it.
- **Branches are private. Main is what gets published.** Merge to main only what is ready for anyone to read. Notes that must never go out belong in
  `private/`, which the mirror always leaves out.
- **To publish**, run `public-mirror` on a clean checkout of main. It shows what would change and stops on anything private. Add `--push` to release.

The rest of this page came with the library from nine-fourths. Its links to issues and pull requests there are historical.

## The library

Check the [open work claims](https://github.com/todd866/nine-fourths/issues?q=is%3Aissue%20is%3Aopen%20%22%5Bwork%5D%22%20in%3Atitle) and [open pull requests](https://github.com/todd866/nine-fourths/pulls) before choosing a task. Run `python3 tools/workboard.py` to see unpushed work in this clone. Use a separate branch and worktree for your changes.

[CONTRIBUTING.md](CONTRIBUTING.md) describes how to claim a path, coordinate shared Lean imports and audits, verify a change, and leave a handoff.

Before physics work, read [docs/ONTOLOGY.md](docs/ONTOLOGY.md): the programme's standing premises in plain words. Reason from them; do not rediscover or re-explain them. If the author states a premise that is missing there, add it.

Before calling a mathematical result open, conjectural or proved, check [docs/EXTERNAL_RESULTS.md](docs/EXTERNAL_RESULTS.md), and add a row there when a new result appears.
