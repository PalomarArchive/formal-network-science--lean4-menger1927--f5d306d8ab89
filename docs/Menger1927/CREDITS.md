# Credits

How this formalization was made, from the run log and the session transcript.

## Who

- Author and maintainer: The-Anh Vu-Le, who asked for the formalization of the paper and decided:
  - to formalize all three parts of the paper and to prove every result that its proofs cite;
  - to put the general theory that Lean lacks in packages of its own, on Mathlib alone;
  - to state each claim that is false as printed in the closest correct form;
  - to put fidelity to the paper before anything else.

  The maintainer also supplied the volume of Menger's *Selecta Mathematica* with the paper of 1924 whose
  covering theorem the proof on types uses.
- Formalization: Claude Code 2.1.353 and 2.1.354, in the VS Code extension, in one
  session with a pause of a day and a half. The model of the main session and of the sub-agents was
  Claude Opus 5.5 (`claude-opus-5-5`) before the pause and Claude Opus 5.6 (`claude-opus-5-6`) after
  it. The packages [lean4-continuum-theory](https://github.com/vltanh/lean4-continuum-theory) and
  [lean4-dimension-theory](https://github.com/vltanh/lean4-dimension-theory) were written in the same
  session.
- Procedure: the [formalize-math-paper](https://github.com/vltanh/formalize-math-paper) skill,
  version 4.8.1.
- Review: no person has reviewed the proofs. Sub-agents other than the writers checked the statements of
  the three parts against the scan before the proofs (Claude Opus 5.5), and after them compared the
  proofs with the paper's arguments and with the cited sources, checked the findings of the report on
  the page images, and checked the report's account of the literature (Claude Opus 5.6).

## First formalization (2026-12-19 to 2026-12-21)

How it was made:

- The main session read the scan of the paper, which has no TeX source, wrote the inventory of its claims
  and of the results that it cites, and asked the maintainer for the scope and for the place of the
  general theory. A sub-agent collected the cited works from open archives.
- The statements were written by the main session (Part I) and by sub-agents (Parts II and III, the
  Challenge). Independent sub-agents compared them with the scan. They found the claims on the universal
  trees and the gaps in the construction of the trees, and their corrections were applied before the
  baseline.
- Part I was proved first, with the arcs, the finite graphs in a space, the arc theorem and the regular
  curves in the package ContinuumTheory.
- After the pause, sub-agents worked in parallel, each in worktrees of its own: genus, types and the
  examples of Part III; the sponge, the carpet and the tetrahedral curve; the geometry of the trees `B_n`
  and the embeddings of trees; the theorems of Hahn and Mazurkiewicz, Fréchet, Sierpiński and Moore; and,
  in the packages, Janiszewski's theorems, the characterization of the sphere, covering dimension, the
  dimension of `ℝⁿ` and Nöbeling's embedding theorem. The main session reviewed the changes of statements
  of each branch, merged it, and ran the build, the audit of the axioms and the route check.
- Independent sub-agents compared Part I, Part II, the trees and Part III with the paper, and the proofs
  of the cited results with their sources. Their work changed proofs and statements: Satz β by a nested
  sequence as in the paper, the characterization of the universal trees by density on every arc, the exact
  range in which the printed characterization holds, the remark of p. 115 under a weaker condition and its
  refutation for every `α > 1`.
- A sub-agent searched the literature, and another reworked every suspected error of the paper from the
  scan; it overturned some, and found others.
- The main session wrote the report and the README from these results, and a sub-agent checked them
  against the scan, the sources and the Lean code, twice. The main session ran Comparator, with NanoDa,
  con-ron and Lean's kernel.
- Two sub-agents documented the packages, checked their attributions and wrote their Palomar entries, and
  another reviewed both packages.

Figures, from the start (2026-12-19 19:27 PST) to the commit that completes [`REPORT.md`](REPORT.md) (2026-12-21
14:57 PST):

- Elapsed time: 43.5 h, of which 1.9 h before the pause and 1.9 h after it.
- Sub-agents: 55, at most 17 at once, with 19.6 h of work in all.

| | Tool calls | Output tokens | Input tokens | Cache reads |
| --- | --- | --- | --- | --- |
| Main session, before the pause | 267 | 0.51 M | 0.84 M | 131 M |
| Sub-agents, before the pause | 1,554 | 2.79 M | 6.21 M | 216 M |
| Main session, after the pause | 383 | 0.35 M | 2.62 M | 73 M |
| Sub-agents, after the pause | 2,399 | 3.20 M | 12.81 M | 247 M |

- Model calls: Claude Opus 5.5, 244 by the main session and 1,402 by sub-agents; Claude Opus 5.6, 268 by
  the main session and 1,323 by sub-agents.

The figures come from the transcript of the session (`session_stats.py` of the skill). They include the
work on the two packages, and leave out what came after that commit: these credits, the metadata of the
submission and the last checks.
