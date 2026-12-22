# Menger 1927, in Lean

[![Lean Action CI](https://github.com/formal-network-science/lean4-menger1927/actions/workflows/lean_action_ci.yml/badge.svg)](https://github.com/formal-network-science/lean4-menger1927/actions/workflows/lean_action_ci.yml)

A Lean 4 formalization of Karl Menger (1927), "Zur allgemeinen Kurventheorie", Fundamenta
Mathematicae 10, 96–115, <https://doi.org/10.4064/fm-10-1-96-115>. It belongs to the hub
[lean4-netsci-graph-theory](https://github.com/formal-network-science/lean4-netsci-graph-theory)
(Graph theory), in the collection rooted at
[lean4-netsci](https://github.com/formal-network-science/lean4-netsci).

A curve, for Menger, is a compact connected space whose points have arbitrarily small neighbourhoods
with totally disconnected boundaries, and the order of a point is the number of boundary points that
small neighbourhoods need. The paper proves that at a point of order `n` of a regular curve, one whose
points have arbitrarily small neighbourhoods with finite boundaries, `n` arcs end that are otherwise
disjoint; the step for finite graphs is the theorem known today as Menger's theorem. It then studies
curves that contain all others of their kind, the sponge and Sierpiński's carpet, constructs universal
trees, and classifies the points of infinite order.

Every mathematical claim of the paper is formalized and proved, and so is every result that its
proofs cite, among them Moore's theorem on decompositions of the plane, Hurewicz's Fundamentalsatz and
the embedding of the compact one-dimensional spaces into the sponge. The claims that are false as
printed are proved in the closest correct form, with a theorem that refutes the printed one.

## Status

| Part of the paper | Formalization |
| --- | --- |
| Introduction, pp. 96–97: curves and dimension | proved |
| Part I, pp. 97–105: the theorem on `n` arcs, Sätze α to ε, the examples and remarks | proved; gaps and one false step in the proofs of Sätze β and δ repaired (E1 to E7) |
| Part II, pp. 105–107: universal sets, the sponge, the carpet, the curves of order two | proved |
| Part II, pp. 107–108: the tetrahedral curve | proved |
| Part II, pp. 108–111: universal trees, semicontinua | proved; the two characterizations of the universal trees in corrected form (E8, E11) |
| Part III, pp. 111–115: genus and type | proved; the characterization of the curves of a genus and the closing remark in corrected form (E13, E16) |

The open questions of pp. 105 and 107–108 and one announcement (p. 106, footnote 1) are not claims of the
paper ([`REPORT.md`](docs/Menger1927/REPORT.md), Sections 9 and 11).

## Main results

The theorems marked ★ are in the Challenge,
[`palomar/Menger1927/Challenge.lean`](palomar/Menger1927/Challenge.lean), where
[`theorem_II_trees_iff_arcs`](Menger1927/PartII/Trees.lean#L417) is [`Menger1927Challenge.theorem_II_trees_iff`](palomar/Menger1927/Challenge.lean#L466); the library's own
[`theorem_II_trees_iff`](Menger1927/PartII/Trees.lean#L346) is the equivalent form with the branch points.

| Paper | Lean | Statement |
| --- | --- | --- |
| p. 97 | [`intro_one_dim`](Menger1927/Introduction.lean#L47) ★ | the one-dimensional continua are the curves |
| Theorem, p. 98 | [`theorem_I_leg`](Menger1927/PartI/Theorem.lean#L331) ★, [`theorem_I_omega`](Menger1927/PartI/Theorem.lean#L355) ★, [`theorem_I_order`](Menger1927/PartI/Theorem.lean#L442) ★ | a regular curve has `n` arcs ending at each point of order `n`, otherwise disjoint; infinitely many, with diameters tending to `0`, at a point of order `ω`; and the order is the largest such `n` |
| Satz α, p. 99 | [`satz_alpha`](Menger1927/PartI/SatzAlpha.lean#L304) | `n` disjoint arcs between the boundaries of two successive neighbourhoods of the point |
| Satz β, p. 100 | [`satz_beta`](Menger1927/PartI/SatzBeta.lean#L262) ★ | a compact space of regular points that no `n - 1` points separate between finite sets `P` and `Q` contains `n` disjoint arcs from `P` to `Q` |
| Satz γ, p. 100 | [`satz_gamma`](Menger1927/PartI/SatzGamma.lean#L27) | nested closed sets that separate `A` and `B` in a locally connected compact space have an intersection that separates them |
| Satz δ, p. 101 | [`satz_delta`](Menger1927/PartI/SatzDelta.lean#L139) ★ | Satz β for finite unions of arcs: Menger's theorem for finite graphs |
| p. 106 | [`mengerSponge_universal`](Menger1927/PartII/Sponge.lean#L164) ★, [`ncard_spongeCubes`](Menger1927/PartII/Sponge.lean#L141) ★ | the sponge is a curve, a continuous image of `[0, 1]`, and contains every compact one-dimensional space |
| pp. 106–107 | [`theorem_II_carpet`](Menger1927/PartII/Carpet.lean#L444) ★ | the carpet contains every plane set without interior points |
| p. 107 | [`order2_finitely_many_types`](Menger1927/PartII/OrderTwo.lean#L36), [`circle_universal_order2`](Menger1927/PartII/OrderTwo.lean#L55) | a curve of order at most `2` is a point, an arc or a circle, and embeds in the circle |
| pp. 107–108 | [`tetrahedralCurve_order_six`](Menger1927/PartII/Tetrahedron.lean#L120) | the tetrahedral curve is a curve of order `6` |
| Theorem, p. 108 | [`theorem_II_trees_universal`](Menger1927/PartII/Trees.lean#L293) ★, [`theorem_II_trees_segments`](Menger1927/PartII/Trees.lean#L223) | for every `n ≤ ω`, a plane tree curve of order `n` contains all the others; for `n ≥ 2` it can be a union of countably many segments and a zero-dimensional set of end points |
| Theorem, p. 108 | [`theorem_II_trees_iff_arcs`](Menger1927/PartII/Trees.lean#L417) ★, [`theorem_II_trees_iff`](Menger1927/PartII/Trees.lean#L346), [`treesIffLiteral_iff`](Menger1927/PartII/Trees.lean#L499) | for `n ≥ 2`, the universal trees of order `n` are those with a subtree of more than one point in which the points of order `n` are dense on every arc; or, equivalently, one whose branch points are all of order `n` and dense. The printed condition, that the points of order `n` are dense in the subtree, suffices for `n = 2` and `n = 3` only |
| p. 111 | [`nonempty_homeomorph_of_dense_branchPoints`](Menger1927/PartII/Trees.lean#L252) | the trees whose branch points are all of order `n` and dense are homeomorphic |
| p. 111 | [`theorem_II_semicontinuum`](Menger1927/PartII/Semicontinuum.lean#L93) | a locally connected curve whose points have arbitrarily small neighbourhoods with countable boundaries is a union of countably many arcs, connected together, and a zero-dimensional set |
| p. 112 | [`theorem_III_genus_one`](Menger1927/PartIII/Genus.lean#L80) ★, [`theorem_III_type_exists`](Menger1927/PartIII/Examples.lean#L123), [`theorem_III_type_exists_omega`](Menger1927/PartIII/Examples.lean#L178) | the regular points are those of genus `1`; for every isolated `α < ω₁`, points of every type `(α, n)`, `n ≥ 1`, and `(α, ω)` exist |
| Theorem, p. 113 | [`theorem_III_genus`](Menger1927/PartIII/Genus.lean#L217) ★ | the points of genus greater than `α` form the empty set or an `F_σ` that contains a continuum through each of its points |
| Theorem, p. 114 | [`theorem_III_type`](Menger1927/PartIII/Type.lean#L204) ★ | at a point of type `(α, n)`, small neighbourhoods have at least `n` points of genus at least `α` on their boundaries |
| p. 115 | [`theorem_III_remark_type2`](Menger1927/PartIII/Type.lean#L290), [`remarkType2Literal_iff`](Menger1927/PartIII/Type.lean#L374) | the sharpening of that theorem to the points of type at least `(α, 2)`, for the neighbourhoods with countably many boundary points of genus at least `α`; the printed form, for all neighbourhoods, holds for `α = 1` only |

Every claim of the paper with its Lean name and its dependencies is in
[`REPORT.md`](docs/Menger1927/REPORT.md), Section 8.

Satz δ is the origin of Menger's theorem in graph theory. Its formulation here is the paper's, for
unions of finitely many arcs in a metric space. The graph form is [`menger_graph`](Menger1927/PartI/Delta/Graph.lean#L784): in a finite simple
graph in which no `n - 1` vertices separate two disjoint sets `P` and `Q` of vertices, `n` vertex-disjoint
paths join `P` and `Q`.

## What the audit found

| | Finding |
| --- | --- |
| E8, E11 | The characterization of the universal trees of order `n` by dense points of order `n` (p. 108) is false as printed for every `n ≥ 4`, `ω` included, and so is that of the universal trees without points of order `ω` (p. 111); the points must be dense on every arc of the subtree |
| E16 | The remark that ends the paper, on the points of type at least `(α, 2)`, is false for every `α > 1` |
| E13 | The characterization of the curves of a genus (p. 114) needs "`≦ α`" for "`< α`" and closed neighbourhoods for open ones |
| E7 | In the proof of Satz β, the separating sets of successive approximations are not nested as claimed; another choice of the sets repairs the proof |
| E5 | In the proof of Satz δ, the existence of a branch point outside `P ∪ Q` is Kőnig's theorem on bipartite graphs, a gap that Kőnig pointed out in 1933 |
| E6 | In the same proof, the arcs on the two sides of a separating set are disjoint only when the pieces at its points in `P` and `Q` are left out |
| E9, E10 | The construction of the universal trees and the embedding into them need conditions on the choices that the paper leaves out |
| E12 | The first empty derived set of a countable closed set has an isolated order for compact sets, not for all closed sets |
| E14, E15 | In the proof of the theorem on types, derived sets of order `α` stand for those of order `α - 1`, and the covering theorem needs small neighbourhoods |

The full list is in [`REPORT.md`](docs/Menger1927/REPORT.md), Sections 3 to 5. The formal proofs follow
the paper's, except at the steps listed with their reasons in its Section 7, most of them the gaps above;
some of the cited results are proved by other arguments than their sources' (Section 2).

## Trust

- `lake build` succeeds. The only `sorry`s are the Challenge's, by design, and there is no `axiom`.
- [`scripts/Audit.lean`](scripts/Audit.lean) checks that every declaration of the library, and of the
  libraries it requires, depends only on [`propext`](https://leanprover-community.github.io/mathlib4_docs/Init/Core.html#propext), [`Classical.choice`](https://leanprover-community.github.io/mathlib4_docs/Init/Prelude.html#Classical.choice) and [`Quot.sound`](https://leanprover-community.github.io/mathlib4_docs/Init/Prelude.html#Quot.sound).
- [`scripts/route_check.py`](scripts/route_check.py) checks that each proof uses the results that the
  paper's proof cites; the differences, with their reasons, are in
  [`route_differences.tsv`](docs/Menger1927/route_differences.tsv).
- Comparator accepts the Solution against the Challenge, with Lean's kernel and with NanoDa.
- The statements, the proofs, the findings and the account of the literature were checked against the
  scan of the paper and against the sources by AI reviewers other than their writers. No person has
  reviewed the proofs.

## Dependencies

| Library | Provides |
| --- | --- |
| Mathlib | topology, the small inductive dimension, ordinals and derived sets, Hall's theorem |
| [lean4-continuum-theory](https://github.com/vltanh/lean4-continuum-theory) (`ContinuumTheory`) | arcs, continua, regular curves and the order of points, dendrites, genus, Peano continua, the plane and the characterization of the sphere |
| [lean4-dimension-theory](https://github.com/vltanh/lean4-dimension-theory) (`DimensionTheory`) | covering dimension, the dimension of `ℝⁿ`, Nöbeling's embedding theorem |
| [lean4-netsci](https://github.com/formal-network-science/lean4-netsci) (`NetworkScience`), [lean4-netsci-graph-theory](https://github.com/formal-network-science/lean4-netsci-graph-theory) (`NetSciGraphTheory`) | the libraries of the collection and of the hub, which every paper of the hub requires |

## Palomar

The submission is in [`palomar/Menger1927/`](palomar/Menger1927):
[`Challenge.lean`](palomar/Menger1927/Challenge.lean) states the theorems of record in Mathlib's
vocabulary, [`Solution.lean`](palomar/Menger1927/Solution.lean) proves them from the library, and
[`comparator.json`](palomar/Menger1927/comparator.json) configures Comparator. To run it:

```sh
lake env lake comparator --config=palomar/Menger1927/comparator.json
```

## Building

```sh
lake exe cache get
lake build
```

Lean and Mathlib `v4.37.0-rc1` ([`lean-toolchain`](lean-toolchain),
[`lake-manifest.json`](lake-manifest.json)).

## Layout

| Path | Contents |
| --- | --- |
| [`Menger1927/`](Menger1927) | the paper's library: `Defs` (the definitions of the Challenge), `Introduction`, `PartI`, `PartII`, `PartIII` |
| [`Menger1927/Basic/`](Menger1927/Basic) | general mathematics, in Mathlib's namespaces |
| [`Menger1927/External/`](Menger1927/External) | the cited results, one directory for each source |
| [`palomar/Menger1927/`](palomar/Menger1927) | the Palomar submission |
| [`docs/Menger1927/`](docs/Menger1927) | the report, the credits, the routes |
| [`scripts/`](scripts) | the audit, the route check and the checks of the documentation |

## Related work and credits

- The paper in the literature, and other formalizations of its results, among them the theorem for finite
  graphs and a universal dendrite: [`REPORT.md`](docs/Menger1927/REPORT.md), Section 10; what could come
  next: Section 11.
- Written by Claude Code (Claude Opus 5.5 and Claude Opus 5.6) with the
  [formalize-math-paper](https://github.com/vltanh/formalize-math-paper) skill, at the request of
  The-Anh Vu-Le, who maintains it. Details in [`CREDITS.md`](docs/Menger1927/CREDITS.md).
- License: Apache-2.0 ([`LICENSE`](LICENSE)).
