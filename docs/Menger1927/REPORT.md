# Audit of the paper and the formalization

Paper: Karl Menger, *Zur allgemeinen Kurventheorie*, Fundamenta Mathematicae 10 (1927), 96–115,
<https://doi.org/10.4064/fm-10-1-96-115>, dated Amsterdam, 10 July 1926. The audit was made against
the scan of the journal: the paper has no TeX source. Page numbers are the journal's. The Sätze α
to ε have the paper's names; every other claim has a label of this formalization, such as
`I:Rk-conn`, which begins the docstring of its Lean statement and its row in
[`paper_routes.tsv`](paper_routes.tsv).

Status of the formalization:

- Every mathematical claim of the introduction and of Parts I, II and III is stated and proved. The
  claims that are false as printed are proved in the closest correct form, and the printed form is
  refuted in Lean (Section 3).
- Every result that the paper's proofs cite is proved, in Mathlib, in the packages
  [ContinuumTheory](https://github.com/vltanh/lean4-continuum-theory) and
  [DimensionTheory](https://github.com/vltanh/lean4-dimension-theory), or in
  [`Menger1927/External/`](../../Menger1927/External) (Section 2).
- There is no `sorry` outside the Challenge and no `axiom`. [`scripts/Audit.lean`](../../scripts/Audit.lean) checks that every
  declaration of the library and of the libraries it requires depends only on [`propext`](https://leanprover-community.github.io/mathlib4_docs/Init/Core.html#propext),
  [`Classical.choice`](https://leanprover-community.github.io/mathlib4_docs/Init/Prelude.html#Classical.choice) and [`Quot.sound`](https://leanprover-community.github.io/mathlib4_docs/Init/Prelude.html#Quot.sound).
- Comparator accepts the Solution against the Challenge, with Lean's kernel and with NanoDa.
- The proofs follow the paper's, except at the steps of Section 7.

## 1. Summary

| Kind | Findings |
| --- | --- |
| False as printed | the characterization of the universal trees of order `n ≥ 4` (E8) and of the universal trees without points of order `ω` (E11); the characterization of the curves of a genus (E13); the remark on the points of type `≧ (α, 2)`, for `α > 1` (E16); the isolated rank of every countable closed set (E12), true for the compact sets to which the paper applies it |
| False step, the result stands | the nesting of the separating sets in the proof of Satz β (E7); derivatives of order `α` for `α - 1` in the proof on types (E14) |
| Gap in a proof, the result stands | the point `s` in the proof of Satz δ, which is Kőnig's theorem (E5), the two sides of the separation there (E6) and the irreducible part (E4); the components of `R_k` (E1, E2) and of the space of Satz β (E3); the choices that make the trees `B_n` (E9), the arcs in the embedding of a tree (E10) and the neighbourhoods in the proof on types (E15) |
| Missing hypotheses | Section 4 |
| Redundant hypotheses | Section 5 |
| Misprints and slips | E17 |
| Use of cited results | one theorem cited in a form that is false, Cantor's (E12); the others correct, some cited loosely (Section 2) |

The main results stand: the theorem on the `n` arcs at a point of order `n` with the Sätze α to ε,
the universality of the sponge, of the carpet and of the trees `B_n`, and the theorems on genus and
type.

## 2. Results from prior work and how the paper uses them

### Proved in `External/`

| Result | Where the paper uses it | Source | Theorem in `External/` | Argument |
| --- | --- | --- | --- | --- |
| The components of an open set of a locally connected space are open | p. 100 | H. Hahn, Fund. Math. 2 (1921); C. Kuratowski, Fund. Math. 1 (1920), p. 43 | [`External.Hahn1921.isOpen_connectedComponentIn`](../../Menger1927/External/Hahn1921/ComponentsOpen.lean#L18) | Mathlib |
| A regular curve is a finite union of small continua with finite pairwise intersections | pp. 102, 108, 111 | Menger, *Kurven*, Math. Ann. 95 (1925), Satz XX, p. 300 | [`External.Menger1925.exists_finite_decomposition`](../../Menger1927/External/Menger1925/Decomposition.lean#L39) | the source's |
| A regular curve is locally connected | pp. 100, 105 | *Kurven*, Satz XXI, p. 300 | [`External.Menger1925.locallyConnectedSpace_of_isRegularCurve`](../../Menger1927/External/Menger1925/Decomposition.lean#L137) | the source's |
| A curve of order at most `2` is a point, an arc or a circle | p. 107 | P. Urysohn, C. R. 175 (1922), Théorème I, p. 482; in part *Kurven*, Satz XXIV, p. 303 | [`External.Menger1925.subsingleton_or_arc_or_circle_of_orderLE_two`](../../Menger1927/External/Menger1925/OrderTwo.lean#L42) | from the characterization of the arc: a point where a third arc leaves an arc or a circle has order at least `3` |
| The irrationals of `[0, 1]` contain every separable zero-dimensional space | p. 105 | W. Sierpiński, Fund. Math. 2 (1921) | [`External.SierpinskiIrrationals.irrationalsUnitInterval_universal`](../../Menger1927/External/SierpinskiIrrationals/Embedding.lean#L41) | through the Cantor space |
| The Hilbert space contains every separable metric space | p. 105 | P. Urysohn, Math. Ann. 92 (1924) | [`External.Urysohn.hilbertSpace_universal`](../../Menger1927/External/Urysohn/HilbertSpace.lean#L28) | through the Hilbert cube, by the distances to a dense sequence |
| The universal curve of `ℝ³` contains every compact one-dimensional space | p. 106 | Menger, Proc. Akad. Amsterdam 29 (1926) | [`External.Menger1926.exists_isEmbedding_universalCurve`](../../Menger1927/External/Menger1926/UniversalCurve.lean#L154) | Nöbeling's embedding in `ℝ³` (1931), by Hurewicz's category argument, followed by increasing functions of the coordinates; Menger compares homologous systems of neighbourhoods |
| The carpet contains every plane curve | p. 106 | W. Sierpiński, C. R. 162 (1916) | [`External.Sierpinski1916.carpet_universal`](../../Menger1927/External/Sierpinski1916/Carpet.lean#L398) | the source's |
| The complements of the countable dense subsets of the plane are homeomorphic | p. 107 | M. Fréchet, Math. Ann. 68 (1910), p. 158 | [`External.Frechet.nonempty_homeomorph_compl_of_countable_dense`](../../Menger1927/External/Frechet/PlaneSets.lean#L40) | the source's, after a linear change of coordinates that it needs (below) |
| The decomposition space of an upper semicontinuous decomposition of the plane into bounded continua that do not separate it is a plane | p. 107 | R. L. Moore, Trans. Amer. Math. Soc. 27 (1925), Theorem 22, p. 425 | [`External.Moore1925.nonempty_decompositionSpace_homeomorph_plane`](../../Menger1927/External/Moore1925/Decomposition.lean#L155) | Janiszewski's theorems pass to the decomposition space, which is then a sphere by Kuratowski's characterization; Moore verifies his axioms for the plane |
| The locally connected continua are the continuous images of `[0, 1]` | pp. 106, 111 | H. Hahn (1914); S. Mazurkiewicz, Fund. Math. 1 (1920) | [`External.HahnMazurkiewicz.locallyConnectedSpace_iff_isIntervalImage`](../../Menger1927/External/HahnMazurkiewicz/IntervalImage.lean#L29) | a textbook proof through the Cantor set (Willard, *General Topology*, 31.5) |
| A countable closed set has an empty derived set of some order below `ω₁` | p. 111 | G. Cantor, Math. Ann. 23 (1884), Theorem C′, p. 471, and pp. 468–469; stated in Math. Ann. 21 (1883), pp. 551–552 | [`External.Cantor1883.exists_isLeast_iteratedDerivedSet_eq_empty`](../../Menger1927/External/Cantor1883/Rank.lean#L57), [`External.Cantor1883.exists_isLeast_iteratedDerivedSet_eq_empty_of_isCompact`](../../Menger1927/External/Cantor1883/Rank.lean#L65) | the source's count, in which each point disappears at one order; that a nonempty perfect set is uncountable is Baire's theorem, where Cantor has a theorem of his own. For the isolated order, a decreasing sequence of nonempty compact sets has a common point, where Cantor subdivides a bounded region |
| The Fundamentalsatz on systems of neighbourhoods | p. 113 | W. Hurewicz, Math. Ann. 96 (1926); *Kurven*, p. 287 | [`External.Hurewicz1926.fundamentalsatz`](../../Menger1927/External/Hurewicz1926/Fundamentalsatz.lean#L87) | the source's (Satz XVI to XX, pp. 751–752, and Theorem III, p. 759, with footnote 25) |
| The covering theorem | p. 114 | Menger, Wiener Ber. 133 (1924), Satz I a, p. 423 | [`External.Menger1924.exists_countable_cover`](../../Menger1927/External/Menger1924/Covering.lean#L64) | the source's, applied to the parts of the set between two distances from `A` |

The page of each source, `Menger1927/External/<source>/README.md`, gives the statement, how the paper
uses it and the argument. Hahn 1914 and 1921, Kuratowski 1920, Mazurkiewicz 1920 and Sierpiński 1921 could
not be read: their statements are those that the paper cites or that later sources give. The theory that
these proofs need is in the packages: arcs, Peano continua, regular curves, dendrites, plane topology and
the characterization of the sphere in ContinuumTheory; covering dimension, the dimension of `ℝⁿ` and
Nöbeling's theorem in DimensionTheory.

### Standard facts used without citation

| Fact | Where | In the formalization |
| --- | --- | --- |
| Two points of a connected open subset of a locally connected continuum are joined by an arc in it | p. 101 ("folglich auch ein Teilbogen"), p. 103 | ContinuumTheory, [`ContinuumTheory.PeanoContinuum.ArcConnected`](https://github.com/vltanh/lean4-continuum-theory/blob/a26c5b270e9056024bcc7347b0cf1199f499ad74/ContinuumTheory/PeanoContinuum/ArcConnected.lean) |
| A closed set with finite frontier in a continuum has finitely many components | p. 99 | ContinuumTheory, [`ContinuumTheory.Curve.Regular`](https://github.com/vltanh/lean4-continuum-theory/blob/a26c5b270e9056024bcc7347b0cf1199f499ad74/ContinuumTheory/Curve/Regular.lean) (Hilfssatz B of *Kurven*, p. 300) |
| A bipartite graph in which no `n - 1` vertices meet all edges has `n` disjoint edges | p. 102, hidden in "offenbar" (E5) | [`SimpleGraph.exists_disjoint_edges_of_forall_card_lt`](../../Menger1927/Basic/Combinatorics/SimpleGraph/Konig.lean#L31), from Hall's theorem in Mathlib |
| The dimension of `ℝⁿ` is `n` | p. 105 ("Ebensowenig gibt es einen endlichdimensionalen Raum …") | DimensionTheory, [`DimensionTheory.Euclidean.Dimension`](https://github.com/vltanh/lean4-dimension-theory/blob/2be87ab87f27fbc5a54bfe0fa419f0c2a7640cf8/DimensionTheory/Euclidean/Dimension.lean) |
| A plane curve has no interior points | p. 106 | [`interior_eq_empty_of_isCurve`](../../Menger1927/PartII/EmptyInterior.lean#L23) |
| A continuum is an arc from `a` to `b` when it falls apart without any one of its other points | p. 100 | [`isArc_iff_not_isPreconnected_sdiff`](../../Menger1927/PartI/Remarks.lean#L43) |
| A locally connected continuum that contains no circle is a regular curve | p. 109, for `B_n` | ContinuumTheory, [`ContinuumTheory.Dendrite.LimitTreeCurve`](https://github.com/vltanh/lean4-continuum-theory/blob/a26c5b270e9056024bcc7347b0cf1199f499ad74/ContinuumTheory/Dendrite/LimitTreeCurve.lean) |
| Two countable dense subsets of an interval are order isomorphic | p. 110 | ContinuumTheory, [`ContinuumTheory.Arc.Matching`](https://github.com/vltanh/lean4-continuum-theory/blob/a26c5b270e9056024bcc7347b0cf1199f499ad74/ContinuumTheory/Arc/Matching.lean) |

### Does the paper use each cited result correctly?

| Cited result | Where | Verdict |
| --- | --- | --- |
| Hahn 1921, Kuratowski 1920: components of open sets | p. 100 | correct theorem, used for a set to which the reasons given do not apply it (E2) |
| *Kurven*, Satz XX | p. 102 | about one continuum; to be applied to each component |
| *Kurven*, p. 303, and Urysohn 1922 | p. 107 | the statement is Urysohn's Théorème I; Satz XXIV of *Kurven* covers only the curves with two end points or none |
| Menger 1926 | p. 106 | correct |
| Sierpiński 1916 | p. 106 | correct |
| Fréchet 1910 | p. 107 | correct; the source's own proof has a gap: it matches the two countable sets so that the differences of both coordinates keep their signs, which is impossible when two points of only one of the sets share an abscissa. A linear change of coordinates removes the obstacle |
| Moore 1925 | p. 107 | correct; the theorem is about the plane, to which the open square of the paper is homeomorphic |
| Cantor | p. 111 | "und zwar eine isolierte Zahl" is false for unbounded sets (E12) |
| *Kurven*, p. 287, and Hurewicz 1926 | p. 113 | the statement is Hurewicz's; Satz VII of *Kurven* is weaker, as the paper's footnote says. The system must not be empty (Section 4) |
| Menger 1924 | p. 114 | Satz I a does not contain property 2) (E15) |

The citations of pp. 96–98 on the notions of curve and dimension and on earlier cases of the theorem on
the arcs, the remark of p. 107 on Vietoris and the references to further reading (pp. 100, 102, 105, 108)
give context or credit and are used in no proof.

## 3. Errors and gaps in the paper

### E1. The components of `R_k` (p. 99)

"Sie ist in `R` abgeschlossen, also, in sich betrachtet, ein regulär-eindimensionaler (d. h. nur
reguläre Punkte enthaltender) kompakter Raum und besitzt nur endlich viele Komponenten." A compact set
of regular points can have infinitely many components: a convergent sequence with its limit. `R_k` has
finitely many because its frontier lies in the finite set `B_k ∪ B_{k+1}`, and in a continuum every
component of a closed set other than the whole space meets the frontier of the set. This is Hilfssatz B
of *Kurven* (p. 300), which the paper does not name.
Gap, supplied in [`finite_connectedComponents_annulus`](../../Menger1927/PartI/SatzAlpha.lean#L59).

### E2. The components of `R_k - E` are open (p. 100)

The paper derives this "wegen des Zusammenhanges im kleinen von `R` und der endlichen
Komponentenzahl von `R_k` nach einem bekannten Satz". The known theorem, Hahn's, is about the open
subsets of a locally connected space, and a closed subset of such a space need not be locally connected,
even when it is connected: the closure of the graph of `sin(1/x)` in a square is not. `R_k` is
locally connected because its points are regular, so that its components are regular curves or points,
by Satz XXI of *Kurven*. The claim holds ([`isOpen_connectedComponentIn_annulus`](../../Menger1927/PartI/SatzAlpha.lean#L148)).

### E3. Satz β starts from finitely many components (pp. 100 and 102)

The statement of Satz β allows any compact space of regular points; the proof begins with "Es sei
`K` eine regulär-eindimensionale Menge mit endlich vielen Komponenten", the case that Satz α needs. The
general case follows: only finitely many components meet the finite set `P ∪ Q`, and a finite set that
separates `P` and `Q` in their union separates them in `K`. The last step needs an argument, because
other components of `K` can accumulate on that union; it uses that the separating points are regular
([`SeparatesIn.univ_of_unionComponents`](https://github.com/vltanh/lean4-continuum-theory/blob/a26c5b270e9056024bcc7347b0cf1199f499ad74/ContinuumTheory/Separation/Components.lean#L163)). [`satz_beta`](../../Menger1927/PartI/SatzBeta.lean#L270) is proved as stated.

### E4. The irreducible part of an ordinary space (p. 101)

The induction of Satz δ replaces `K` by a part `K'` that is irreducibly `n`-point connected between `P`
and `Q`, and treats it as a space of the same kind, a sum of finitely many arcs. `K'` contains `P` and
`Q` by definition, so it can have isolated points: when `K` consists of two arcs from the two points of
`P` to the one point of `Q` and `n = 1`, every irreducible part is one arc and an isolated point. The
induction has to run over finite unions of arcs together with finitely many isolated points, and it does
so without change ([`exists_irreducible_part`](../../Menger1927/PartI/SatzDelta.lean#L309), [`satz_delta_arcGraph`](../../Menger1927/PartI/SatzDelta.lean#L143)). *Kurventheorie* (1932), p. 223,
defines irreducibility so that the part need not contain all of `P` and `Q`.

### E5. The piece `s` outside `P + Q` (p. 102)

"Offenbar enthält dann `K'` ein punktförmiges Stück `s`, welches in der Menge `P + Q` nicht enthalten
ist." D. Kőnig pointed out in print in 1933 that this step is a gap (Acta Sci. Math. Szeged 6, p. 173,
footnote 20: "Der Beweis von Menger enthält eine Lücke"). When every point-like piece lies in
`P ∪ Q`, the irreducible space is a bipartite graph between `P` and `Q`, and that it cannot have a degree
greater than `n` is the theorem on bipartite graphs that Kőnig had proved in 1931. According to a
note that he added in proof, Menger knew of the gap. The proof in Menger's book *Kurventheorie* (1932),
pp. 222–228, in Nöbeling's elaboration, is the same induction without this step: it splits the graph at a
separating set of `n` elements that contains neither all of `P` nor all of `Q`, and that may lie in
`P ∪ Q`. The choice of this set is on p. 225, which was not legible in the copy read; Kőnig's note calls the
proof complete, on Menger's word. Satz δ holds. The formal proof uses Kőnig's theorem, derived from Hall's
theorem, in this case ([`exists_vertex_not_mem`](../../Menger1927/PartI/Delta/Graph.lean#L440)).

### E6. The two sides of the separating set (p. 102)

The induction hypothesis is applied to `K₁`, the part of `K' - S` on the side of `P`, "zwischen
`P - S.P` und `S - S.P`". `K₁` contains no point of `S`. If its closure is meant, the arcs may run
through points of `S.P`, and then those of the two sides together need not be disjoint. The right set is
`K₁` together with the points of `S` outside `P`: the pieces that end in points of `S.P` are left out,
and the connectivity that the paper states still holds. The contradiction there must come from a set of
fewer than `n` points that separates `P` and `Q`; the paper says "`P - P.S` und `Q - S.Q`". That `K₁` has
a degree smaller than `g` needs an argument too: if the other side had no connected piece, `S` without
`s` would separate `P` and `Q`. The formal proof does this on the graph of the space ([`sideGraph`](../../Menger1927/PartI/Delta/Graph.lean#L529),
[`sideGraph_isNConnectedBetween`](../../Menger1927/PartI/Delta/Graph.lean#L608), [`sideGraph_lt`](../../Menger1927/PartI/Delta/Graph.lean#L667), [`hasDisjointPaths_of_sides`](../../Menger1927/PartI/Delta/Graph.lean#L730)). Kőnig's proof of 1933
(pp. 175–176) and the proof in *Kurventheorie* (pp. 226–228) have the same corrections, without a comment on
the paper's text.

### E7. The nested separating sets (p. 105)

"Jede dieser Mengen `C(S_i^k)` ist ferner offenbar in irgend einer der Mengen `C(S_j^{k-1})` enthalten." The
`S_i^k` are the sets of point-like pieces of `G_k`, with at most `n - 1` points, that separate `P` and `Q`
in `G_k`. The curves `G_k` and `G_{k-1}` are chosen independently, and a set that separates `P` and `Q` in
`G_k` need not do so in `G_{k-1}`. The step is false. In an example with `n = 2`, `K` is a circle through
two points `p` and `q`, with two arcs that lead from `p` to the two points of `P`, two arcs that lead from
`q` to the two points of `Q`, and a point `s` joined by four arcs to two points `a`, `a'` of one half of the
circle and to two points `b`, `b'` of the other. If `G_k` leaves out the segments `a a'` and `b b'` of the
circle, which lie with `s` in one continuum of step `k` that is far from `p` and `q`, then `{s}` separates
`P` and `Q` in `G_k`. If `G_{k-1}` contains the circle, only `{p}` and `{q}` do so there, and `C_k(s)` is in
neither of the sets `C_{k-1}(p)` and `C_{k-1}(q)`.

Satz β holds, and the rest of the argument works when the sets `S` range over those for which `C_k(S)`
separates `P` and `Q` in `K` instead of those that separate them in `G_k`
([`exists_separating_of_finite_connectedComponents`](../../Menger1927/PartI/SatzBeta.lean#L169)). Then `C_{k+1}(S) ⊆ C_k(S)`, there are finitely many
sets `C_k(S)` at each step, and the nested sequence, the intersection of at most `n - 1` points and the
use of Satz γ are the paper's. In 1981 Menger described the choice of the decreasing sequence with the
words "Observing for m = 1, 2, ... proper precautions" (J. Graph Theory 5, p. 348).

### E8. The characterization of the universal trees (pp. 108 and 111)

The theorem says that a tree curve `B` contains all tree curves of order `n` if and only if it has a
subtree `B'` "in dem die Punkte `n`-ter bzw. `ω`-ter Ordnung von `B'` dicht liegen". The condition is
necessary. It is sufficient for `n = 2` and `n = 3`, and for no `n ≥ 4`, `ω` included
([`treesIffLiteral_iff`](../../Menger1927/PartII/Trees.lean#L500)). `B_ω` has a subtree in which the points of order `n` are dense, while every arc
of it contains an arc whose points all have order at most `3`. Since the points of order `n` are dense on
every arc of `B_n`, this subtree does not contain `B_n`.

The theorem holds, for `n ≥ 2`, when `B'` has more than one point and the points of order `n` of `B'` are
dense on every arc of `B'` ([`theorem_II_trees_iff_arcs`](../../Menger1927/PartII/Trees.lean#L418), the form of the Challenge). It holds as well when
the branch points of `B'` are all of order `n` and dense in `B'` ([`theorem_II_trees_iff`](../../Menger1927/PartII/Trees.lean#L346)), which is what
the derivation on p. 111 gives: a universal tree contains a copy of `B_n`, and `B_n` has this property. In
*Kurventheorie* (1932), p. 322, Menger states the criterion with points that are dense "auf jedem Teilbogen",
without a comment on the change. Later definitions of the universal dendrites also ask for density on every
arc (Section 10).

### E9. The choices that make the trees `B_n` (pp. 108–109)

The conditions on `T` and on the triangles leave out three things that the argument uses.

- The triangles `D_{i₁}, D_{i₁ i₂}, …` of a branch must shrink to a point. Condition 1) bounds the
  diameter of the `k`-th triangle attached to one segment, so it bounds `D_1, D_{11}, D_{111}, …` only by
  `1`. If they do not shrink, `B_n` need not be locally connected, while the proof that it contains no
  circle ("Dann kann aber der Durchmesser von `K` nicht `> 0` sein") and the embedding of p. 110 use that
  they do.
- `D_k` must meet the segment to which it is attached only in its vertex. Otherwise one of its sides can lie
  along that segment, and segments of later steps, with a limit point of them, can close a circle with it.
- The set `T` must not contain the end points of `S`. Otherwise `B_n`, for finite `n`, can have
  branch points of an order other than `n`, against the paper's statement on p. 109.

The construction in *Kurventheorie*, pp. 318–319, has the first and the third of these conditions: the
diameters of the triangles of the `m`-th step tend to `0` with `m`, and `T` does not contain the end points
of `S`. The second is not among its conditions; the proof uses it as a fact (pp. 319 and 320).

The choices can be made with these conditions ([`exists_isTreeSystem`](../../Menger1927/PartII/Trees.lean#L85)), and then `B_n` has the
properties that the paper states.

### E10. The arcs in the embedding of a tree (pp. 109–110)

The embedding of a tree `b` into `B_ω` takes in each tree `b_{i₁ … i_k}` "einen Bogen" from the point of
attachment to an end point, any one, and maps each point outside all arcs to the intersection of the
corresponding triangles. For some choices the map is not injective. Let `b` be the segment `[0, 1]` with
hairs, of lengths that tend to `0`, at points `x_1 < x_2 < …` that converge to `1/2`, and let each arc run
along the segment to the next hair and out to its end. Then the points of `[1/2, 1]` lie on no arc and in
the same trees, and all have the same image. The trees `b_{i₁}, b_{i₁ i₂}, …` of a branch must have only
one common point. This can be reached by leading each arc through the first point, in a fixed sequence
with points on every arc of `b`, that its tree contains apart from the point of attachment
([`exists_isArcSystem`](../../Menger1927/PartII/Trees/UniversalSystem.lean#L85)). *Kurventheorie*, pp. 321–322, leaves the same
choice open. The embedding exists as stated ([`treeB_universal`](../../Menger1927/PartII/Trees.lean#L198)).

### E11. The trees without points of order `ω` (p. 111)

The trees without points of order `ω` that contain all such trees are said to be characterized by a
subtree "in dem für jedes `n` die Verzweigungspunkte von einer Ordnung `> n` dicht liegen". The
condition is not sufficient, for the reason of E8 ([`not_universalNoOmegaIffLiteral`](../../Menger1927/PartII/Trees.lean#L648)). It is
when the subtree has more than one point and these branch points are dense on every arc of it
([`universal_noOmega_iff`](../../Menger1927/PartII/Trees.lean#L600)), as in *Kurventheorie*, p. 322. The
existence of such trees holds as stated ([`exists_universal_noOmega`](../../Menger1927/PartII/Trees.lean#L567)).

### E12. The order of the first empty derived set (p. 111)

For a closed countable set `A` of a separable complete space, the least `α` with empty `α`-th derived
set is said to be an isolated number. For unbounded sets it can be a limit number: if `Cₙ` is a
countable compact set whose `n`-th derived set is one point, placed in the `n`-th of a sequence of
disjoint intervals of the line that tends to infinity, the least `α` for `⋃ Cₙ` is `ω`
([`External.Cantor1883.exists_isLeast_eq_omega0`](../../Menger1927/External/Cantor1883/Rank.lean#L75)). It is an isolated number for nonempty compact sets, and
the paper uses it only for boundaries in a compact curve. Menger's *Bericht* (p. 129), which the paper
cites on p. 112, has the word "kompakt". Cantor's own proof is about bounded sets (Math. Ann. 23 (1884),
pp. 468–469). *Kurventheorie*, pp. 293–294, states it again for the closed countable sets of a Euclidean
space.

### E13. The curves of a genus (p. 114)

"Die Kurven von einem Geschlecht `< α` sind dadurch charakterisiert, dass sie für jedes `ε > 0` Summe
von endlich vielen Umgebungen `< ε` sind, die zu je zweien Durchschnitte haben, deren `α`-te
Ableitungen leer sind." Two corrections are needed.

- The sentence follows the definition of the curves of genus `≦ α`, and `≦` is meant. With `<` the claim
  fails for `α = 1` and the unit interval ([`not_genusCurvesLiteral`](../../Menger1927/PartIII/Genus.lean#L285)).
- Umgebungen are open sets elsewhere in the paper (on p. 99, `Ū_k - U_{k+1}` is called closed), and with
  open sets no curve of more than one point has the property ([`not_genusCurves_open`](../../Menger1927/PartIII/Genus.lean#L295)): a connected space
  that is the union of finitely many smaller open sets has two of them with a nonempty open intersection,
  and all derived sets of this intersection contain it. The closures of the sets are meant. *Kurven*, p.
  300, has "abgeschlossenen Umgebungen" in the corresponding sentence on the regular curves.

With both corrections the claim holds ([`theorem_III_genus_curves`](../../Menger1927/PartIII/Genus.lean#L267)).

### E14. The derivatives in the proof on types (pp. 114–115)

The proof chooses neighbourhoods `U(q)` "so dass die `α`-te Ableitung der Begrenzung von `U(q)` leer
ist" and concludes `B^α(V) ⊆ A`. The type `(α, n)` is defined by the `(α - 1)`-th derived sets, and
an `α`-th derived set of fewer than `n` points contradicts nothing. Read with `α - 1` throughout, which
is possible because the points `q` have a genus less than the isolated number `α`, the argument gives the
contradiction. *Kurventheorie*, p. 302, states a more general form of the theorem and refers for its proof to
the method of the theorem on the genus (pp. 301–302), where the derived sets have the right order for isolated
`α`. The theorem holds as stated ([`theorem_III_type`](../../Menger1927/PartIII/Type.lean#L206)).

### E15. The choice of the neighbourhoods `U(q)` (p. 114)

The proof assigns to each point `q` of `B(U) - A` one neighbourhood `U(q)` and selects countably many of
them by a covering theorem, "so dass … 2) in jeder Umgebung `U(A)` fast alle `U_n` liegen". Property
2) can fail for every selection: for the segment `[0, 1]` in the place of `B(U)`, `A = {0}` and
`U(q) = (q/2, 2q) ∪ (9/10, 1]`, infinitely many `U(q)` are needed, and each contains the point `1`. The
cited theorem (Wiener Ber. 133, p. 423, Satz I a) assumes a system with arbitrarily small neighbourhoods
of each point, and property 2) is not part of it. The proof is free to choose the `U(q)` small. When `U(q)`
lies in the ball about `q` whose radius is the distance of `q` from `A`, and in `Z(p)`, the covering of the
parts of `B(U)` between two distances from `A` gives 1) and 2)
([`External.Menger1924.exists_countable_cover`](../../Menger1927/External/Menger1924/Covering.lean#L64)). *Kurventheorie* has a
covering theorem with property 2) (p. 298), for systems with arbitrarily small neighbourhoods of each point, and
applies it to such a system (p. 302).

### E16. The points of type `≧ (α, 2)` (p. 115)

"Es sei noch erwähnt, dass man mit Hilfe derselben Methode zeigen kann", that at a point of type
`(α, n)` not only the set of the points of genus `≧ α` but "sogar die Menge aller Punkte von einem
Typus `≧ (α, 2)`" is of type `≧ (1, n)`. As printed this holds for `α = 1` only
([`remarkType2Literal_iff`](../../Menger1927/PartIII/Type.lean#L379)): for every isolated `α` with `1 < α < ω₁` and every `n ≥ 1` there is a curve
with a point of type `(α, n)` that has arbitrarily small neighbourhoods whose boundaries contain no point
of a type `≧ (α, 2)` ([`TypeExample.exists_curve`](../../Menger1927/PartIII/TypeExample/Space.lean#L896), [`not_remarkType2Literal`](../../Menger1927/PartIII/Type.lean#L357)). The boundaries of these
neighbourhoods contain uncountably many points of type `(α, 1)`.

The remark holds, for every isolated `α`, for the neighbourhoods whose boundaries contain only countably
many points of genus `≧ α` ([`theorem_III_remark_type2`](../../Menger1927/PartIII/Type.lean#L294)). The method of the theorem, adding the `U(q)` to
`U`, does not give this. A point `q` of type `(α, 1)` has neighbourhoods whose boundaries have one point
in their `(α - 1)`-th derived sets, and infinitely many of these can remain on the new boundary. The formal
proof adds some of the `U(q)` and removes others, one after the other. Chapter IX of
*Kurventheorie*, on the rational curves, does not have the remark.

### E17. Misprints and slips

| Page | Printed | Read |
| --- | --- | --- |
| 101 | "Wir wollen also annehmen, Satz `γ` sei bewiesen" | Satz `δ` |
| 103, 105 | "einen Durchmesser `< 2 d_k`" | `≦ 2 d_k`; the paper uses only that `d_k` tends to `0` |
| 104 | "also existieren nach Satz `δ` `n - 1` Punkte, welche `P` und `Q` in `G_k` trennen", and the "`(n-1)`-Tupel" of them | at most `n - 1`, as on p. 105 |
| 107, footnote 3 | "C. R., 160, 1916" | 1915 |
| 108 | "in dem zu `T` gehörigen Punkt von `g_n` endet" | `g_k` |
| 110 | "Dreiecke des `n`-ten Schrittes", "eine Strecke des `n`-ten Schrittes" | of the `k`-th step |
| 110 | "dem Baum `b_{i₁i₁...i_k}`" | `b_{i₁i₂...i_k}` |
| 110 | "auf einen Teil von `G_n`" | `G_ω` |
| 112 | "die Ordnung der ersten nicht-leeren Ableitung" | the first empty one, as in the *Bericht*, p. 129 |
| 112 | "sind die halbregulären Punkte vom Typus `(2, 2)`", of the curve `y = sin(1/x)` | the points that are not regular; every regular point is semiregular too (p. 111) |
| 112 | "wenn entweder `a > β`" | `α > β` |
| 114 | "Die Kurven von einem Geschlecht `< α`" | `≦ α` (E13) |

Misspelled words that change nothing are on pp. 96 ("selebig"), 97 ("Ungebungen"), 98, 102, 103, 106, 107,
108 ("mulldimensionalen"), 110 ("Verzweigunspunkte"), 113 and 115 ("vorhergenden").

## 4. Missing hypotheses

| Where | Missing hypothesis | Without it | In the formalization |
| --- | --- | --- | --- |
| p. 103, the ordinary curve `G` in a regular curve | `G` contains the finite set `E`, also when `E` is one point | the paper asks only for arcs between the points of `E`, so that `G` can miss a single boundary point; the sets `K'` and `K''` in the proof of Satz ε can then meet | conclusion of [`exists_ordinaryCurve_joining`](../../Menger1927/PartI/SatzEpsilon.lean#L335) |
| p. 103, the same | the curve has more than one point | a point contains no arc | `Nontrivial` |
| p. 108, the trees of order `n` | `n ≥ 2` for the last two parts of the theorem | the trees of order `≤ 1` are points | hypothesis of [`theorem_II_trees_segments`](../../Menger1927/PartII/Trees.lean#L223), [`theorem_II_trees_iff`](../../Menger1927/PartII/Trees.lean#L346) and [`theorem_II_trees_iff_arcs`](../../Menger1927/PartII/Trees.lean#L418) |
| p. 111, Cantor's theorem | the set is compact, for the isolated order | E12 | [`External.Cantor1883.exists_isLeast_iteratedDerivedSet_eq_empty_of_isCompact`](../../Menger1927/External/Cantor1883/Rank.lean#L65) |
| p. 112, the segments from `q` to a linear set `A` | `A` is closed and bounded | for `A = {1, 1/2, 1/3, …}` the union of the segments is not closed | hypothesis of [`cone_hasType`](../../Menger1927/PartIII/Examples.lean#L87) |
| p. 112, the curve `y = sin(1/x)` | `x` is bounded, for example `0 < x ≦ 1` | the set is not compact, so it is not a curve; types are local, so what is said of them holds | Section 6 |
| p. 113, the Fundamentalsatz | the system of neighbourhoods is not empty | the empty system in a one-point space | hypothesis of [`External.Hurewicz1926.fundamentalsatz`](../../Menger1927/External/Hurewicz1926/Fundamentalsatz.lean#L87) |
| p. 115, the remark | a condition on the boundaries | E16 | [`theorem_III_remark_type2`](../../Menger1927/PartIII/Type.lean#L294) |

## 5. Redundant hypotheses

| Result | Hypothesis that is not needed | Lean |
| --- | --- | --- |
| Satz γ | finitely many components of `R`; `A` and `B` closed | kept, as in the paper; the docstring of [`satz_gamma`](../../Menger1927/PartI/SatzGamma.lean#L27) says so |
| Satz ε | the standing assumptions on `K` (compact, regular points, finitely many components) | dropped: [`satz_epsilon`](../../Menger1927/PartI/SatzEpsilon.lean#L465) needs only the system of continua and the curves |
| The characterizations of the universal trees | that the ambient space is a tree curve (pp. 108, 111), and that it has no point of order `ω` (p. 111) | kept, as in the paper: [`theorem_II_trees_iff`](../../Menger1927/PartII/Trees.lean#L346), [`universal_noOmega_iff`](../../Menger1927/PartII/Trees.lean#L600) |

## 6. How the formalization reads the paper

- *Spaces.* Spaces are metric spaces. A neighbourhood of a point is an open set that contains it, its
  boundary is the topological frontier, and "arbitrarily small neighbourhoods with a property" means
  that every neighbourhood contains one with the property.
- *Curves.* A curve is a compact connected space whose points have arbitrarily small neighbourhoods with
  totally disconnected boundaries ([`IsCurve`](https://github.com/vltanh/lean4-continuum-theory/blob/a26c5b270e9056024bcc7347b0cf1199f499ad74/ContinuumTheory/Curve/Defs.lean#L30)). The definition admits the one-point space, as the wording of
  p. 96 does; by *Kurven*, p. 278, a continuum has more than one point. Statements that need more than one
  point say so, and a continuum contained in a set, in the theorems of Part III, has more than one point.
- *Orders.* `OrderLE x n` says that `x` has arbitrarily small neighbourhoods with at most `n` boundary
  points. The order `ω` (von wachsender Ordnung) is [`HasOrderOmega`](https://github.com/vltanh/lean4-continuum-theory/blob/a26c5b270e9056024bcc7347b0cf1199f499ad74/ContinuumTheory/Order/Defs.lean#L44). In Part II orders range over
  `ℕ ∪ {ω}`, with `ω` as the top of `ℕ∞`, so that the tree curves of order `ω` are all the tree curves.
  "Kurve `n`-ter Ordnung" means that all points have order at most `n`. For the tetrahedral curve, that the
  order six is attained (p. 108) is stated as well.
- *Separation.* `n`-point connected is defined as on p. 100, for disjoint sets `A` and `B` closed in `M`.
- *Satz δ.* The induction on the degree runs on the finite graph of the space, whose edges subdivide the
  connected pieces; the paper's claims on the spaces (`delta:base-ge`, `delta:base-eq`,
  `delta:irreducible`, `delta:s`, `delta:S`) are also stated and proved for spaces. After Satz δ
  is proved, the two on the pieces `s` and `S` speak of a case that cannot occur, as they do in an
  induction by contradiction.
- *The sponge, the carpet, the tetrahedral curve.* They are the intersections of the unions of the
  cubes, squares or tetrahedra of each step. The constructions as described, removing the inner parts
  and adding boundaries back, are defined too and give the same sets ([`spongeStepPaper_eq`](../../Menger1927/PartII/Sponge.lean#L102),
  [`carpetStepPaper_eq`](../../Menger1927/PartII/Carpet.lean#L145), [`tetraStepPaper_eq`](../../Menger1927/PartII/Tetrahedron.lean#L89)). For the tetrahedral curve "das Innere" of the octahedron
  is taken relative to the tetrahedron: with the interior in `ℝ³`, faces of dimension two would remain.
- *Finite-dimensional spaces.* "Ebensowenig gibt es einen endlichdimensionalen Raum …" (p. 105) is
  stated with a compact finite-dimensional space without image in the given one. For arbitrary metric
  spaces the claim would follow from cardinality alone.
- *Derived sets and genus.* The derived sets start at `M^0 = M`; Menger's start at the first (p. 111),
  though his type `(1, n)` (p. 112) uses the set itself as the one of order `0`. The sets derived in the
  paper are closed, and for them the two conventions agree. Semiregular points have a
  genus below `ω₁`; the genus of the other points is `⊤`, so that "genus `> α`" includes them, as the
  system of p. 113 requires.
- *Type `≧ (1, n)` for a set.* This is read as the paper spells out its negation on p. 114: there are no
  arbitrarily small neighbourhoods whose boundaries contain fewer than `n` points of the set.
- *The curves of a genus* (p. 114). The "Umgebungen `< ε`" of the decomposition are closures of open sets
  (E13).
- *The sine curve* (p. 112) is `y = sin(1/x)` for `x > 0` as printed, with the segment; it is not bounded,
  and types are local. Its "halbreguläre Punkte" are those that are not regular.
- *Embeddings.* A homeomorphic part (homöomorphe Teilmenge, topologisches Bild) is the range of a
  topological embedding.

Statements that are corrected: E8, E11, E12, E13 and E16.

## 7. Departures from the paper's proofs

| Result | The paper's argument | The formalization's | Why it is necessary | Item |
| --- | --- | --- | --- | --- |
| Satz β ([`satz_beta`](../../Menger1927/PartI/SatzBeta.lean#L270)) | the sets `C(S)` for the separating sets `S` of `G_k` are nested from step to step | the sets `C_k(S)` that separate `P` and `Q` in `K`; the nested sequence by Kőnig's lemma, then Satz γ as in the paper | the step is false | E7 |
| Satz β, reduction | begins with finitely many components | the union of the components that meet `P ∪ Q` | the case is missing | E3 |
| `R_k - E` has open components ([`isOpen_connectedComponentIn_annulus`](../../Menger1927/PartI/SatzAlpha.lean#L148)) | from the local connectedness of `R` and the finitely many components of `R_k` | from Satz XXI of *Kurven* for the components of `R_k` | the reasons given do not suffice | E2 |
| Satz δ, the piece `s` ([`exists_vertex_not_mem`](../../Menger1927/PartI/Delta/Graph.lean#L440)) | "offenbar" | Kőnig's theorem in the bipartite case | the step is unproved | E5 |
| Satz δ, the two sides ([`sideGraph`](../../Menger1927/PartI/Delta/Graph.lean#L529), [`hasDisjointPaths_of_sides`](../../Menger1927/PartI/Delta/Graph.lean#L730)) | the parts `K_1` and `K_2` of `K' - S` | the same without the pieces that end in `S.P`, respectively `S.Q` | the arcs of the two sides need not be disjoint otherwise | E6 |
| Satz δ, the claims on spaces ([`n_le_degree`](../../Menger1927/PartI/SatzDelta.lean#L255), [`eq_iUnion_arcs_of_degree_eq`](../../Menger1927/PartI/SatzDelta.lean#L269), [`exists_irreducible_part`](../../Menger1927/PartI/SatzDelta.lean#L309)) | used in the induction | the induction uses their forms for graphs; for spaces they are derived from Satz δ | the induction has no meaning on the spaces themselves in the representation by graphs, which also covers the isolated points | E4 |
| The trees `B_n` ([`IsTreeSystem`](../../Menger1927/PartII/Defs.lean#L308)) | conditions 1) to 3) | with the conditions that the triangles of a branch shrink, that a triangle meets its segment only in its vertex, and that `T` avoids the end points | without them the properties claimed for `B_n` fail | E9 |
| The embedding in `B_ω` ([`exists_isArcSystem`](../../Menger1927/PartII/Trees/UniversalSystem.lean#L85)) | arbitrary arcs `s_{i₁ … i_k}` | arcs that exhaust the tree | the map is not injective for some choices | E10 |
| The theorem on types ([`theorem_III_type`](../../Menger1927/PartIII/Type.lean#L206)) | derived sets of order `α` | of order `α - 1` | the argument gives no contradiction as printed | E14 |
| The same | one neighbourhood `U(q)` for each `q`, of any size | the `U(q)` lie in balls that do not reach `A` | the selection with property 2) need not exist otherwise | E15 |
| The remark on types ([`theorem_III_remark_type2`](../../Menger1927/PartIII/Type.lean#L294)) | "mit Hilfe derselben Methode", which adds all `U(q)` | some of the `U(q)` are added and others removed, one after the other | the method gives sets whose derived boundary can be infinite, and the printed statement is false | E16 |

Where the paper gives no argument ("offenbar", "man sieht leicht", or a claim alone), the formal
proof supplies one, and the docstring says which. The cited results are proved by the arguments of
Section 2.

## 8. What each result depends on

The results from prior work that the formal proof of each claim uses, directly or through other claims, from
the dependencies that [`scripts/Audit.lean`](../../scripts/Audit.lean) writes. Claims without an entry in the last column use only
Mathlib, the packages and the library.

| Claim | Page | Lean | Results from prior work used |
| --- | --- | --- | --- |
| `intro:zero-dim` | 97 | [`intro_zero_dim`](../../Menger1927/Introduction.lean#L30) |  |
| `intro:one-dim` | 97 | [`intro_one_dim`](../../Menger1927/Introduction.lean#L47) |  |
| `intro:curve-subspace` | 96 | [`intro_curve_subspace`](../../Menger1927/Introduction.lean#L86) |  |
| `I:at-most-n` | 97–98 | [`not_exists_leg_succ_of_hasOrder`](../../Menger1927/PartI/Setup.lean#L31) |  |
| `thm:I` | 98 | [`theorem_I_leg`](../../Menger1927/PartI/Theorem.lean#L334) | [`External.Hahn1921.isOpen_connectedComponentIn`](../../Menger1927/External/Hahn1921/ComponentsOpen.lean#L18), [`External.Menger1925.exists_finite_decomposition`](../../Menger1927/External/Menger1925/Decomposition.lean#L39), [`External.Menger1925.locallyConnectedSpace_of_isRegularCurve`](../../Menger1927/External/Menger1925/Decomposition.lean#L137) |
| `thm:I-omega` | 98 | [`theorem_I_omega`](../../Menger1927/PartI/Theorem.lean#L358) | [`External.Hahn1921.isOpen_connectedComponentIn`](../../Menger1927/External/Hahn1921/ComponentsOpen.lean#L18), [`External.Menger1925.exists_finite_decomposition`](../../Menger1927/External/Menger1925/Decomposition.lean#L39), [`External.Menger1925.locallyConnectedSpace_of_isRegularCurve`](../../Menger1927/External/Menger1925/Decomposition.lean#L137) |
| `thm:I-order` | 98 | [`theorem_I_order`](../../Menger1927/PartI/Theorem.lean#L449) | [`External.Hahn1921.isOpen_connectedComponentIn`](../../Menger1927/External/Hahn1921/ComponentsOpen.lean#L18), [`External.Menger1925.exists_finite_decomposition`](../../Menger1927/External/Menger1925/Decomposition.lean#L39), [`External.Menger1925.locallyConnectedSpace_of_isRegularCurve`](../../Menger1927/External/Menger1925/Decomposition.lean#L137) |
| `I:spiral` | 99 | [`spiral_example`](../../Menger1927/PartI/Examples.lean#L39) |  |
| `I:brouwer` | 99 | [`brouwer_example`](../../Menger1927/PartI/Examples.lean#L57) |  |
| `I:setup` | 99 | [`exists_isMengerSequence`](../../Menger1927/PartI/Setup.lean#L178) |  |
| `I:setup-order` | 99 | [`IsMengerSequence.eventually_eq_of_hasOrder`](../../Menger1927/PartI/Setup.lean#L134) |  |
| `I:setup-omega` | 99 | [`IsMengerSequence.monotone_and_tendsto`](../../Menger1927/PartI/Setup.lean#L156) |  |
| `I:arc-at-p` | 98–99 | [`exists_isArc_end`](../../Menger1927/PartI/Theorem.lean#L477) |  |
| `satz:alpha` | 99 | [`satz_alpha`](../../Menger1927/PartI/SatzAlpha.lean#L319) | [`External.Hahn1921.isOpen_connectedComponentIn`](../../Menger1927/External/Hahn1921/ComponentsOpen.lean#L18), [`External.Menger1925.exists_finite_decomposition`](../../Menger1927/External/Menger1925/Decomposition.lean#L39), [`External.Menger1925.locallyConnectedSpace_of_isRegularCurve`](../../Menger1927/External/Menger1925/Decomposition.lean#L137) |
| `I:Rk-closed` | 99 | [`isClosed_annulus`](../../Menger1927/PartI/SatzAlpha.lean#L37) |  |
| `I:Rk-compact` | 99 | [`isCompact_annulus`](../../Menger1927/PartI/SatzAlpha.lean#L43) |  |
| `I:Rk-regular` | 99 | [`annulus_isRegularPoint`](../../Menger1927/PartI/SatzAlpha.lean#L51) |  |
| `I:Rk-components` | 99 | [`finite_connectedComponents_annulus`](../../Menger1927/PartI/SatzAlpha.lean#L59) |  |
| `I:Rk-open-comp` | 100 | [`isOpen_connectedComponentIn_annulus`](../../Menger1927/PartI/SatzAlpha.lean#L148) | [`External.Hahn1921.isOpen_connectedComponentIn`](../../Menger1927/External/Hahn1921/ComponentsOpen.lean#L18), [`External.Menger1925.locallyConnectedSpace_of_isRegularCurve`](../../Menger1927/External/Menger1925/Decomposition.lean#L137) |
| `I:Rk-nbhd` | 100 | [`nbhd_of_separating`](../../Menger1927/PartI/SatzAlpha.lean#L172) | [`External.Hahn1921.isOpen_connectedComponentIn`](../../Menger1927/External/Hahn1921/ComponentsOpen.lean#L18), [`External.Menger1925.locallyConnectedSpace_of_isRegularCurve`](../../Menger1927/External/Menger1925/Decomposition.lean#L137) |
| `I:Rk-conn` | 100 | [`annulus_nPointConnected`](../../Menger1927/PartI/SatzAlpha.lean#L285) | [`External.Hahn1921.isOpen_connectedComponentIn`](../../Menger1927/External/Hahn1921/ComponentsOpen.lean#L18), [`External.Menger1925.locallyConnectedSpace_of_isRegularCurve`](../../Menger1927/External/Menger1925/Decomposition.lean#L137) |
| `satz:beta` | 100 | [`satz_beta`](../../Menger1927/PartI/SatzBeta.lean#L270) | [`External.Hahn1921.isOpen_connectedComponentIn`](../../Menger1927/External/Hahn1921/ComponentsOpen.lean#L18), [`External.Menger1925.exists_finite_decomposition`](../../Menger1927/External/Menger1925/Decomposition.lean#L39) |
| `I:arc-characterization` | 100 | [`isArc_iff_not_isPreconnected_sdiff`](../../Menger1927/PartI/Remarks.lean#L43) |  |
| `I:arcs-irreducible` | 100 | [`isIrreduciblyNPointConnected_iUnion_arcs`](../../Menger1927/PartI/SatzBeta.lean#L370) |  |
| `I:arcs-reducible` | 100 | [`exists_ssubset_nPointConnected`](../../Menger1927/PartI/SatzBeta.lean#L452) | [`External.Hahn1921.isOpen_connectedComponentIn`](../../Menger1927/External/Hahn1921/ComponentsOpen.lean#L18), [`External.Menger1925.exists_finite_decomposition`](../../Menger1927/External/Menger1925/Decomposition.lean#L39) |
| `satz:gamma` | 100 | [`satz_gamma`](../../Menger1927/PartI/SatzGamma.lean#L27) | [`External.Hahn1921.isOpen_connectedComponentIn`](../../Menger1927/External/Hahn1921/ComponentsOpen.lean#L18) |
| `satz:delta` | 101 | [`satz_delta_arcGraph`](../../Menger1927/PartI/SatzDelta.lean#L143), [`satz_delta`](../../Menger1927/PartI/SatzDelta.lean#L153) |  |
| `delta:base-ge` | 101 | [`n_le_degree`](../../Menger1927/PartI/SatzDelta.lean#L255), [`card_edgeFinset_ge`](../../Menger1927/PartI/Delta/Graph.lean#L288) |  |
| `delta:base-eq` | 101 | [`eq_iUnion_arcs_of_degree_eq`](../../Menger1927/PartI/SatzDelta.lean#L269), [`exists_paths_of_card_edgeFinset_eq`](../../Menger1927/PartI/Delta/Graph.lean#L304) |  |
| `delta:irreducible` | 101 | [`exists_irreducible_part`](../../Menger1927/PartI/SatzDelta.lean#L309), [`exists_irreducible`](../../Menger1927/PartI/Delta/Graph.lean#L387) |  |
| `delta:s` | 102 | [`exists_pointPiece_not_mem`](../../Menger1927/PartI/SatzDelta.lean#L431), [`exists_vertex_not_mem`](../../Menger1927/PartI/Delta/Graph.lean#L440) |  |
| `delta:S` | 102 | [`exists_separating_pointPieces`](../../Menger1927/PartI/SatzDelta.lean#L448), [`exists_separating`](../../Menger1927/PartI/Delta/Graph.lean#L482) |  |
| `delta:K1-conn` | 102 | [`sideGraph_isNConnectedBetween`](../../Menger1927/PartI/Delta/Graph.lean#L608) |  |
| `delta:K1-deg` | 102 | [`sideGraph_lt`](../../Menger1927/PartI/Delta/Graph.lean#L667) |  |
| `delta:combine` | 102 | [`hasDisjointPaths_of_sides`](../../Menger1927/PartI/Delta/Graph.lean#L730) |  |
| `beta:system` | 102–103 | [`exists_mengerSystem`](../../Menger1927/PartI/SatzEpsilon.lean#L164) | [`External.Menger1925.exists_finite_decomposition`](../../Menger1927/External/Menger1925/Decomposition.lean#L39) |
| `beta:closure-open` | 103 | [`MengerSystem.closure_open`](../../Menger1927/PartI/SatzEpsilon.lean#L253) |  |
| `beta:Ck` | 103 | [`MengerSystem.star_mem_nhds_and_diam_le`](../../Menger1927/PartI/SatzEpsilon.lean#L295) |  |
| `beta:Ck-continuum` | 103 | [`MengerSystem.isCompact_star`](../../Menger1927/PartI/SatzEpsilon.lean#L437) |  |
| `beta:ordinary-sub` | 103 | [`exists_ordinaryCurve_joining`](../../Menger1927/PartI/SatzEpsilon.lean#L335) |  |
| `satz:epsilon` | 103 | [`satz_epsilon`](../../Menger1927/PartI/SatzEpsilon.lean#L465) |  |
| `II:finite` | 105 | [`finite_not_universal`](../../Menger1927/PartII/Universal.lean#L33) |  |
| `II:finite-dim` | 105 | [`finiteDimensional_not_universal`](../../Menger1927/PartII/Universal.lean#L50) |  |
| `thm:II-sponge` | 106 | [`theorem_II_sponge`](../../Menger1927/PartII/Sponge.lean#L184) | [`External.HahnMazurkiewicz.locallyConnectedSpace_iff_isIntervalImage`](../../Menger1927/External/HahnMazurkiewicz/IntervalImage.lean#L29), [`External.Menger1926.exists_isEmbedding_universalCurve`](../../Menger1927/External/Menger1926/UniversalCurve.lean#L154) |
| `II:sponge-universal` | 106 | [`mengerSponge_universal`](../../Menger1927/PartII/Sponge.lean#L167) | [`External.HahnMazurkiewicz.locallyConnectedSpace_iff_isIntervalImage`](../../Menger1927/External/HahnMazurkiewicz/IntervalImage.lean#L29), [`External.Menger1926.exists_isEmbedding_universalCurve`](../../Menger1927/External/Menger1926/UniversalCurve.lean#L154) |
| `II:sponge-inner` | 106 | [`spongeDigits_iff`](../../Menger1927/PartII/Sponge.lean#L63) |  |
| `II:sponge-inner-count` | 106 | [`card_compl_spongeDigits`](../../Menger1927/PartII/Sponge.lean#L71) |  |
| `II:sponge-count` | 106 | [`ncard_spongeCubes`](../../Menger1927/PartII/Sponge.lean#L141) |  |
| `II:sponge-construction` | 106 | [`spongeStepPaper_eq`](../../Menger1927/PartII/Sponge.lean#L102) |  |
| `II:sponge-bridge` | 106 | [`mengerSponge_eq_universalCurve`](../../Menger1927/PartII/Sponge.lean#L159) |  |
| `II:carpet-curves` | 106 | [`carpet_contains_plane_curves`](../../Menger1927/PartII/Carpet.lean#L199) | [`External.HahnMazurkiewicz.locallyConnectedSpace_iff_isIntervalImage`](../../Menger1927/External/HahnMazurkiewicz/IntervalImage.lean#L29), [`External.Sierpinski1916.carpet_universal`](../../Menger1927/External/Sierpinski1916/Carpet.lean#L398) |
| `II:carpet` | 106–107 | [`theorem_II_carpet`](../../Menger1927/PartII/Carpet.lean#L463) | [`External.Frechet.nonempty_homeomorph_compl_of_countable_dense`](../../Menger1927/External/Frechet/PlaneSets.lean#L40), [`External.Moore1925.nonempty_decompositionSpace_homeomorph_plane`](../../Menger1927/External/Moore1925/Decomposition.lean#L155) |
| `II:carpet-squares` | 106–107 | [`carpet_contains_of_no_square`](../../Menger1927/PartII/Carpet.lean#L475) | [`External.Frechet.nonempty_homeomorph_compl_of_countable_dense`](../../Menger1927/External/Frechet/PlaneSets.lean#L40), [`External.Moore1925.nonempty_decompositionSpace_homeomorph_plane`](../../Menger1927/External/Moore1925/Decomposition.lean#L155) |
| `II:carpet-reduction` | 107 | [`carpet_reduction`](../../Menger1927/PartII/Carpet.lean#L216) |  |
| `II:carpet-M` | 107 | [`carpetM_isGδ`](../../Menger1927/PartII/Carpet.lean#L227) |  |
| `II:carpet-M-homeo` | 107 | [`carpetM_homeomorph`](../../Menger1927/PartII/Carpet.lean#L453) | [`External.Moore1925.nonempty_decompositionSpace_homeomorph_plane`](../../Menger1927/External/Moore1925/Decomposition.lean#L155) |
| `II:carpet-moore` | 107 | [`carpetDecomposition_homeomorph_plane`](../../Menger1927/PartII/Carpet.lean#L348) | [`External.Moore1925.nonempty_decompositionSpace_homeomorph_plane`](../../Menger1927/External/Moore1925/Decomposition.lean#L155) |
| `II:carpet-usc` | 107 | [`carpetDecomposition_isUpperSemicontinuous`](../../Menger1927/PartII/Carpet.lean#L324) |  |
| `II:carpet-dense` | 107 | [`carpetSquareClasses_countable_dense`](../../Menger1927/PartII/Carpet.lean#L386) |  |
| `II:carpet-M-image` | 107 | [`carpetM_embedding`](../../Menger1927/PartII/Carpet.lean#L414) |  |
| `II:carpet-inner` | 106 | [`carpetDigits_iff`](../../Menger1927/PartII/Carpet.lean#L78) |  |
| `II:carpet-bridge` | 106 | [`sierpinskiCarpet_eq_carpet`](../../Menger1927/PartII/Carpet.lean#L190) |  |
| `II:carpet-construction` | 106 | [`carpetStepPaper_eq`](../../Menger1927/PartII/Carpet.lean#L145) |  |
| `II:order2` | 107 | [`order2_finitely_many_types`](../../Menger1927/PartII/OrderTwo.lean#L36) | [`External.Menger1925.subsingleton_or_arc_or_circle_of_orderLE_two`](../../Menger1927/External/Menger1925/OrderTwo.lean#L42) |
| `II:order2-circle` | 107 | [`circle_universal_order2`](../../Menger1927/PartII/OrderTwo.lean#L55) | [`External.Menger1925.subsingleton_or_arc_or_circle_of_orderLE_two`](../../Menger1927/External/Menger1925/OrderTwo.lean#L42) |
| `II:tetrahedron` | 108 | [`tetrahedralCurve_order_six`](../../Menger1927/PartII/Tetrahedron.lean#L131) |  |
| `II:tetra-split` | 107 | [`tetrahedron_eq_union`](../../Menger1927/PartII/Tetrahedron.lean#L46) |  |
| `II:tetra-construction` | 107–108 | [`tetraStepPaper_eq`](../../Menger1927/PartII/Tetrahedron.lean#L89) |  |
| `II:tetra-decomp` | 108 | [`tetrahedralCurve_decomposition`](../../Menger1927/PartII/Tetrahedron.lean#L160) |  |
| `thm:II-trees` | 108 | [`theorem_II_trees_universal`](../../Menger1927/PartII/Trees.lean#L293) | [`External.Menger1925.subsingleton_or_arc_or_circle_of_orderLE_two`](../../Menger1927/External/Menger1925/OrderTwo.lean#L42) |
| `thm:II-trees-segments` | 108 | [`theorem_II_trees_segments`](../../Menger1927/PartII/Trees.lean#L223) | [`External.Menger1925.subsingleton_or_arc_or_circle_of_orderLE_two`](../../Menger1927/External/Menger1925/OrderTwo.lean#L42) |
| `thm:II-trees-iff` | 108 | [`theorem_II_trees_iff`](../../Menger1927/PartII/Trees.lean#L346), [`theorem_II_trees_iff_arcs`](../../Menger1927/PartII/Trees.lean#L418) | [`External.Menger1925.subsingleton_or_arc_or_circle_of_orderLE_two`](../../Menger1927/External/Menger1925/OrderTwo.lean#L42) |
| `II:trees-choices` | 108–109 | [`exists_isTreeSystem`](../../Menger1927/PartII/Trees.lean#L85) |  |
| `II:trees-B-tree` | 109 | [`treeB_isTreeCurve`](../../Menger1927/PartII/Trees.lean#L141) |  |
| `II:trees-B-lc` | 109 | [`treeB_locallyConnected`](../../Menger1927/PartII/Trees.lean#L99) |  |
| `II:trees-B-circle` | 109 | [`treeB_not_containsCircle`](../../Menger1927/PartII/Trees.lean#L120) |  |
| `II:trees-B-dense` | 109–111 | [`treeB_branchPoints_dense`](../../Menger1927/PartII/Trees.lean#L156) |  |
| `II:trees-embed` | 109–110 | [`treeB_universal`](../../Menger1927/PartII/Trees.lean#L198), [`IsTarget.exists_isEmbedding`](../../Menger1927/PartII/Trees/UniversalEmbedding.lean#L57) |  |
| `II:trees-embed-arc` | 109 | [`exists_isArc_isEndPoint`](../../Menger1927/PartII/Trees/UniversalComponents.lean#L30) |  |
| `II:trees-components` | 110 | [`isTreeCurve_closure_components`](../../Menger1927/PartII/Trees/UniversalComponents.lean#L50) |  |
| `II:trees-unique` | 110–111 | [`nonempty_homeomorph_of_dense_branchPoints`](../../Menger1927/PartII/Trees.lean#L252), [`IsTreeSystem.nonempty_homeomorph`](../../Menger1927/PartII/Trees/UniversalTreeB.lean#L190) |  |
| `II:trees-universal-B` | 111 | [`treeB_embedding_of_universal`](../../Menger1927/PartII/Trees.lean#L273) |  |
| `II:trees-literal` | 108 | [`TreesIffLiteral`](../../Menger1927/PartII/Trees.lean#L443), [`not_treesIffLiteral`](../../Menger1927/PartII/Trees.lean#L467), [`treesIffLiteral_iff`](../../Menger1927/PartII/Trees.lean#L500), [`not_treesIffLiteral_one`](../../Menger1927/PartII/Trees.lean#L522) | [`External.Menger1925.subsingleton_or_arc_or_circle_of_orderLE_two`](../../Menger1927/External/Menger1925/OrderTwo.lean#L42) |
| `II:trees-no-omega` | 111 | [`exists_universal_noOmega`](../../Menger1927/PartII/Trees.lean#L567) |  |
| `II:trees-no-omega-iff` | 111 | [`universal_noOmega_iff`](../../Menger1927/PartII/Trees.lean#L600) |  |
| `II:trees-no-omega-literal` | 111 | [`UniversalNoOmegaIffLiteral`](../../Menger1927/PartII/Trees.lean#L636), [`not_universalNoOmegaIffLiteral`](../../Menger1927/PartII/Trees.lean#L648) |  |
| `II:trees-sum` | 111 | [`isTreeCurve_eq_semicontinuum_union`](../../Menger1927/PartII/Trees/ArcSum.lean#L39) |  |
| `II:semicontinuum` | 111 | [`theorem_II_semicontinuum`](../../Menger1927/PartII/Semicontinuum.lean#L94) |  |
| `II:semicontinuum-regular` | 111 | [`semicontinuum_of_isRegularCurve`](../../Menger1927/PartII/Semicontinuum.lean#L368) | [`External.Menger1925.exists_finite_decomposition`](../../Menger1927/External/Menger1925/Decomposition.lean#L39) |
| `III:genus1` | 112 | [`theorem_III_genus_one`](../../Menger1927/PartIII/Genus.lean#L80) |  |
| `III:isolated-genus` | 112 | [`theorem_III_isolated_genus`](../../Menger1927/PartIII/Genus.lean#L93) |  |
| `III:genus-countable` | 112 | [`theorem_III_genus_countable`](../../Menger1927/PartIII/Genus.lean#L63) | [`External.Cantor1883.exists_isLeast_iteratedDerivedSet_eq_empty`](../../Menger1927/External/Cantor1883/Rank.lean#L57) |
| `III:boundary-rank` | 112 | [`theorem_III_boundary_rank`](../../Menger1927/PartIII/Genus.lean#L110) | [`External.Cantor1883.exists_isLeast_iteratedDerivedSet_eq_empty_of_isCompact`](../../Menger1927/External/Cantor1883/Rank.lean#L65) |
| `III:type-exists` | 112 | [`theorem_III_type_exists`](../../Menger1927/PartIII/Examples.lean#L124) |  |
| `III:type-exists-cone` | 112 | [`cone_hasType`](../../Menger1927/PartIII/Examples.lean#L87) |  |
| `III:type-exists-omega` | 112 | [`theorem_III_type_exists_omega`](../../Menger1927/PartIII/Examples.lean#L183) |  |
| `III:sine` | 112 | [`theorem_III_sine`](../../Menger1927/PartIII/Examples.lean#L411) |  |
| `III:sine-graph` | 112 | [`sineCurve_graph`](../../Menger1927/PartIII/Examples.lean#L549) |  |
| `III:limit-genus` | 112 | [`theorem_III_limit_genus`](../../Menger1927/PartIII/Examples.lean#L623) |  |
| `III:limit-isolated` | 114 | [`theorem_III_limit_isolated`](../../Menger1927/PartIII/Examples.lean#L649) |  |
| `III:types` | 112 | [`theorem_III_types`](../../Menger1927/PartIII/Genus.lean#L130) |  |
| `III:type-order` | 112 | [`theorem_III_type_order`](../../Menger1927/PartIII/Genus.lean#L157) |  |
| `III:type-unique` | 112 | [`theorem_III_type_unique`](../../Menger1927/PartIII/Genus.lean#L164) | [`External.Cantor1883.exists_isLeast_iteratedDerivedSet_eq_empty`](../../Menger1927/External/Cantor1883/Rank.lean#L57) |
| `III:system` | 113 | [`theorem_III_system`](../../Menger1927/PartIII/Genus.lean#L189) |  |
| `thm:III-genus` | 113 | [`theorem_III_genus`](../../Menger1927/PartIII/Genus.lean#L217) | [`External.Hurewicz1926.fundamentalsatz`](../../Menger1927/External/Hurewicz1926/Fundamentalsatz.lean#L87) |
| `III:condensed` | 113–114 | [`theorem_III_condensed`](../../Menger1927/PartIII/Genus.lean#L235) | [`External.Hurewicz1926.fundamentalsatz`](../../Menger1927/External/Hurewicz1926/Fundamentalsatz.lean#L87) |
| `III:genus-continuum` | 114 | [`theorem_III_genus_continuum`](../../Menger1927/PartIII/Genus.lean#L247) | [`External.Hurewicz1926.fundamentalsatz`](../../Menger1927/External/Hurewicz1926/Fundamentalsatz.lean#L87) |
| `III:genus-curves` | 114 | [`theorem_III_genus_curves`](../../Menger1927/PartIII/Genus.lean#L267), [`hasGenusDecomposition_of_forall_genusLE`](../../Menger1927/PartIII/GenusCurves.lean#L47), [`genusLE_of_hasGenusDecomposition`](../../Menger1927/PartIII/GenusCurves.lean#L120) |  |
| `III:genus-curves-literal` | 114 | [`GenusCurvesLiteral`](../../Menger1927/PartIII/Genus.lean#L277), [`not_genusCurvesLiteral`](../../Menger1927/PartIII/Genus.lean#L285), [`not_genusCurves_open`](../../Menger1927/PartIII/Genus.lean#L295), [`unitInterval_genusCurvesLiteral_counterexample`](../../Menger1927/PartIII/GenusCurves.lean#L190) |  |
| `thm:III-type` | 114 | [`theorem_III_type`](../../Menger1927/PartIII/Type.lean#L206), [`theorem_III_type_omega`](../../Menger1927/PartIII/Type.lean#L233) | [`External.Menger1924.exists_countable_cover`](../../Menger1927/External/Menger1924/Covering.lean#L64) |
| `III:remark-type2` | 115 | [`theorem_III_remark_type2`](../../Menger1927/PartIII/Type.lean#L294) |  |
| `III:remark-type2-literal` | 115 | [`RemarkType2Literal`](../../Menger1927/PartIII/Type.lean#L347), [`not_remarkType2Literal`](../../Menger1927/PartIII/Type.lean#L357), [`remarkType2Literal_iff`](../../Menger1927/PartIII/Type.lean#L379), [`TypeExample.exists_curve`](../../Menger1927/PartIII/TypeExample/Space.lean#L896) |  |

[`scripts/route_check.py`](../../scripts/route_check.py) compares these dependencies with the results that the paper's proofs cite
([`paper_routes.tsv`](paper_routes.tsv)). The differences, each with its reason, are in
[`route_differences.tsv`](route_differences.tsv).

## 9. Not formalized

- The announcement of p. 106, footnote 1: Menger hopes to show that every separable one-dimensional
  space, compact or not, is homeomorphic to a part of the sponge ("hoffe ich … nachweisen zu
  können"). It is true: every separable metric space is a part of a compact one of the same dimension
  (W. Hurewicz, [Proc. Akad. Amsterdam 30 (1927), 425–430](https://dwc.knaw.nl/DL/publications/PU00015464.pdf)).
- The open questions of p. 105 on the branching order (Verzweigungsordnung), and those of
  pp. 107–108 on universal curves (Section 11).
- The remarks on earlier work and on the scope of the theory on pp. 96–98, and the credits of the
  footnotes.

## 10. The paper in the literature

Searched on 21 December 2026: Crossref for the bibliographic records, GDZ, Numdam, EuDML, arXiv and the open
archives of the journals for the texts, GitHub and the library sources for formalizations. zbMATH
was used for single records only, and MathSciNet was not available. The works marked † were not read: what is said of them comes from their
titles, abstracts and reviews or from later works that cite them. Menger's book *Kurventheorie* (Leipzig
1932), edited with Nöbeling, treats the paper's subject again. It was read in the second edition (Bronx, N.Y.,
Chelsea, 1967), a reprint with "a number of minor revisions" by the author that it does not list, and in the
parts that Section 3 and this section cite.

### Before the paper

- The general notions of curve and of order of a point are due independently to Menger (*Grundzüge einer
  Theorie der Kurven*, [Math. Ann. 95 (1925), 277–306](https://doi.org/10.1007/BF01206612)) and to
  P. Urysohn (C. R. Acad. Sci. Paris 175 (1922), 481–483).
- The question of the theorem on the `n` arcs is in *Kurven*, p. 302. By p. 98 of the paper it had been
  answered for the trees by Menger (*Über reguläre Baumkurven*, [Math. Ann. 96 (1927),
  572–582](https://doi.org/10.1007/BF01209188)), for the curves that are locally trees also by
  P. Alexandroff ([Math. Ann. 96 (1927), 512–554](https://doi.org/10.1007/BF01209185)), and for the points
  of order `2` by Kuratowski.
- T. Ważewski's [thesis](https://www.numdam.org/item/THESE_1923__37__1_0/) (1923), *Sur les courbes de
  Jordan ne renfermant aucune courbe simple fermée de Jordan*, constructs a universal dendrite, with
  infinite order at every branch point, proves that it contains every dendrite, and that any two such
  dendrites are homeomorphic. This is the case `n = ω` of the theorem on trees; the paper does not
  cite it, and *Kurventheorie* does (p. 322).
- W. Sierpiński proved in 1916 that the carpet contains every plane curve. According to R. Engelking
  (*Dimension Theory*, 1978, p. 129), he observed in 1922
  ([Fund. Math. 3, 7–13](https://doi.org/10.4064/fm-3-1-7-13)†) that compactness is not needed,
  which would be the theorem of pp. 106–107 for sets without interior points.
- W. Hurewicz's paper in Math. Ann. 96, which Menger cites with the year 1926, has the Fundamentalsatz of
  p. 113 in the form that Menger uses.
- The other results that the proofs use are in Section 2.

### Concurrent work

- P. Urysohn, *Mémoire sur les multiplicités cantoriennes, II: Les lignes cantoriennes*, Verh. Akad.
  Amsterdam, Eerste Sectie, 13, no. 4 (1927)†, studies an equivalent notion of curve independently
  (p. 96, footnote 1). It appeared after his death.

### Since the paper

The theorem on the `n` arcs:

- D. Kőnig's theorem on bipartite graphs (Mat. Fiz. Lapok 38 (1931), 116–119) is the case missing in the
  proof of Satz δ. Kőnig's article cites Menger's theorem as related and does not mention the gap.
- D. Kőnig, *Über trennende Knotenpunkte in Graphen*, Acta Sci. Math. Szeged 6 (1933), 155–179, points out
  the gap in the proof of Satz δ and gives a complete proof; by his note added in proof, Menger's book of 1932
  has another (E5). R. Aharoni and E. Berger, [Invent. Math. 176 (2009),
  1–62](https://doi.org/10.1007/s00222-008-0157-3), also report the gap and that Kőnig filled it, and prove
  the form for infinite graphs that Erdős conjectured.
- K. Menger, *On the origin of the n-arc theorem*, [J. Graph Theory 5 (1981),
  341–350](https://doi.org/10.1002/jgt.3190050402), tells the history.
- G. Nöbeling, [Fund. Math. 18 (1932), 23–38](https://doi.org/10.4064/fm-18-1-23-38)†, extends the theorem
  from regular curves to all locally connected continua. Later proofs and extensions: G. T. Whyburn, [Trans.
  Amer. Math. Soc. 63 (1948), 452–456](https://doi.org/10.1090/S0002-9947-1948-0026327-7)†; J. H. V. Hunt,
  [Pacific J. Math. 36 (1971), 351–356](https://msp.org/pjm/1971/36-2/pjm-v36-n2-p09-p.pdf), with arcs that
  start in prescribed closed sets; E. D. Tymchatyn, [Pacific J. Math. 66 (1976),
  291–294](https://msp.org/pjm/1976/66-1/pjm-v66-n1-p31-p.pdf), for regular `T₁` locally connected spaces,
  with disjoint connected open sets in the place of the arcs; C. Thomassen and A. Vella, [Combinatorica 28
  (2008), 595–623](https://doi.org/10.1007/s00493-008-2342-9)†, for graph-like continua.
- Short proofs of the theorem for finite graphs: F. Göring, [Discrete Math. 219 (2000),
  295–296](<https://doi.org/10.1016/S0012-365X(00)00088-1>)†.
- T. Nguyen, A. Scott and P. Seymour, [arXiv:2508.14332](https://arxiv.org/abs/2508.14332) (preprint),
  claim that the coarse form of the theorem fails for paths at distance at least `3`, and state the case of
  distance `2` as open.

Universal curves:

- G. Nöbeling, *Über regulär-eindimensionale Räume*, [Math. Ann. 104 (1931),
  81–91](https://doi.org/10.1007/BF01457922), answers the question of p. 107 whether there is a universal
  regular curve: there is none (Satz 2 and footnote 7). The same holds for the rational curves (footnote 7,
  after H. Reschovsky†).
- G. Nöbeling, *Über Universalkurven endlicher Ordnung*, Anzeiger Akad. Wiss. Wien, math.-naturw. Kl. 67
  (1930), 162–163, sketches a proof that for every `n` there is a regular curve that contains a topological
  image of every regular curve of order at most `n`. He says nothing of the order of this curve, except that
  the circle is one for `n = 2`, so the note does not settle the question of p. 107 on curves of order `n`. His note
  *Eine reguläre Kurve, die jede Kurve beschränkter Ordnung topologisch enthält*, Ergebnisse eines math.
  Kolloquiums 2 (1931), 20 (read in the [reprint of 1998](https://doi.org/10.1007/978-3-7091-6470-9), p. 138),
  sketches a proof of the same, and gives one regular curve that contains the curves of order at most `n` for all
  `n` together. It states no order for these curves either.
- K. Menger, *Kurventheorie* (1932), p. 369, lists as unsolved whether there are universal curves of order `n`,
  for every `n` or for certain `n`. The page states that there is a function `f` such that for every `n` a curve
  of order `f(n)` contains all curves of order at most `n`, and refers for it to Nöbeling's note of 1931, which
  does not say this. The least such function was not known, and Menger sees "eine gewisse Wahrscheinlichkeit"
  for `f(n) = 2n - 2`.
- F. Sieczka, *Sur la courbe de M. Sierpiński*, [Ann. Soc. Polon. Math. 9 (1931),
  50–59](https://archive.org/details/jbc.bj.uj.edu.pl.NDIGCZAS094234_1930_001), answers the
  question of p. 107 on the Sierpiński triangle in the negative: it does not contain all plane curves of order at
  most `3`. The example (Théorème 7) is a chain of more than four disjoint circles in which three disjoint arcs
  join each two consecutive circles, with ends that alternate on the intermediate circles. *Kurventheorie*, p. 369,
  cites the result, which was presented in Warsaw in 1929 ([zbMATH 2564353](https://zbmath.org/2564353)).
- J. H. Roberts, [Fund. Math. 14 (1929), 327–333](https://doi.org/10.4064/fm-14-1-327-333)†, answers the
  question of p. 108 on decompositions in the negative.
- The sponge and the carpet have topological characterizations: R. D. Anderson, [Ann. of Math. 67
  (1958), 313 ff.](https://doi.org/10.2307/1970007)†, and G. T. Whyburn, [Fund. Math. 45 (1958),
  320–324](https://doi.org/10.4064/fm-45-1-320-324)†. Anderson also proves that the sponge is
  homogeneous.
- The universal dendrites are defined today by branch points of one order that are dense on every arc
  ([J. J. Charatonik, P. Krupski and P. Pyrih, *Examples in continuum
  theory*](https://karlin.mff.cuni.cz/~pyrih/e/e2001v2/c/ect/node13.html), who cite *Kurventheorie*, p. 322,
  for the universality). The printed criterion of p. 108 is not among these conditions (E8).

Genus and type:

- H. Reschovsky, [Fund. Math. 15 (1930), 18–37](https://doi.org/10.4064/fm-15-1-18-37)†, studies the genus of
  rational curves.
- The notion "genus at most `α` at every point" is studied as *rim-type* by S. D. Iliadis, for example
  [Tsukuba J. Math. 16 (1992), 123–159](https://doi.org/10.21099/tkbjm/1496161835): there is no universal
  compactum of rim-type at most `α`, and there is a universal space when compactness is not asked.
- The type `(α, n)` is used in Chapter IX of *Kurventheorie*, for the sum of two curves (p. 300) and in the
  general form of the theorem of p. 114 (p. 302). No other later use was found.

### Formalizations

No formalization was found, in any system, of the theorem on the `n` arcs that end at a point of a regular
curve, of the universality of the sponge, of the carpet or of the trees of finite order, of Moore's
theorem, of the characterization of the sphere by its separation properties, or of Part III. The search was
made on GitHub, by keywords, and in the library sources; absence from it is not a proof of absence. None of
the following was built or used here.

- The theorem on `n` disjoint arcs between two disjoint closed sets, for the continuous images of an
  interval in the plane, that is, for the locally connected continua of the plane: Lean 4,
  `peano_menger_closed` in
  [goldbach-verified-lean4-proofs](https://github.com/makai891124-prog/goldbach-verified-lean4-proofs/blob/main/lean/Conjectures/BrownianBuriedPoints/FrozenTargets/PeanoMenger.lean)
  (December 2026).
- The universal dendrite of infinite order, with a proof that it contains every dendrite: Lean 4,
  [topology-by-example](https://github.com/DRMacIver/topology-by-example/blob/main/lean/TopologyByExample/Spaces/UniversalDendrite.lean),
  D. R. MacIver (December 2026). The same library has the Menger curve, with a proof that its covering
  dimension is at most one, the embedding theorem of Menger and Nöbeling, and the theorem of Hahn and
  Mazurkiewicz.
- Regular curves and their local connectedness, the order of the points of a dendrite, the arcs in locally
  connected continua, the theorem of Hahn and Mazurkiewicz, the embedding theorem, the dimension of `ℝⁿ`,
  and Hurewicz's compactification theorem (Section 9): Lean 4, `PaperLib/Topology` in
  [formal-papers](https://github.com/google-deepmind/formal-papers/tree/main/PaperLib/Topology)
  (December 2026).
- The theorem for finite graphs: Isabelle/HOL ([C. Dittmann, AFP,
  2017](https://www.isa-afp.org/entries/Menger.html)); Rocq ([C. Doczkal and
  D. Pous](https://github.com/rocq-community/graph-theory)); Lean 3
  ([V. Beffara](https://github.com/vbeffara/lean/tree/main/src/graph_theory)); Lean 4
  ([menger-hamiltonian](https://github.com/jtraverso/menger-hamiltonian) and
  [TauCeti](https://github.com/TauCetiProject/TauCeti/pull/22086)), also in formal-papers. It is not in
  Mathlib.
- The theorem of Hahn and Mazurkiewicz, also in HOL Light:
  [`Multivariate/metric.ml`](https://github.com/jrh13/hol-light/blob/master/Multivariate/metric.ml),
  since February 2026.
- The dimension of `ℝⁿ`, also in HOL Light, in the same library.
- The Jordan curve theorem, which the packages prove on the way to the characterization of the sphere:
  HOL Light, Isabelle/HOL, Mizar, and several projects in Lean 4, some of them with the Schoenflies
  theorem, for example [schoenflies-lean](https://github.com/alonamaloh/schoenflies-lean).

## 11. What's next

### Open directions

- *The branching order* (p. 105). A point has branching order at most `n` when it has arbitrarily small
  neighbourhoods whose boundaries have at most `n` components. Menger finds it plausible that at a point of
  branching order `n` of a set with finite branching orders `n` arcs meet, and asks whether even `n` sets
  meet there that are simply branched at the point. No later work on it was found. A first case is that of
  the curves, where the order of Part I gives the arcs and the two orders can be compared.
- *Universal curves of order `n`* (p. 107). The circle is one for `n = 2`. Menger lists the question as
  unsolved in 1932, together with that of the least order of a curve that contains all curves of order at most
  `n`, for which he suspects `2n - 2` (Section 10). No later work on either was found.
- *The tetrahedral curve* (p. 108). Menger proposes to examine which curves it contains. No publication on it
  was found. For the triangle and the plane curves of order `3`, Sieczka's paper has the answer (Section 10).
- *The remark of p. 115 for plane curves.* The curves of E16 are built as abstract spaces. Whether
  the remark holds for the curves of the plane was not examined.

### Simpler proofs

- *Satz δ.* The theorem for finite graphs has short proofs by induction, such as Göring's (2000)†.
- *The sponge* (Menger 1926). The embedding used here is shorter than Menger's: a general position
  argument puts a compact one-dimensional space in `ℝ³` with at most one rational coordinate at each point,
  and an increasing function of one variable, applied to the coordinates, carries it into the sponge.
  It is formalized ([`External.Menger1926.exists_isEmbedding_universalCurve`](../../Menger1927/External/Menger1926/UniversalCurve.lean#L154)).
- *The curves of order at most two* need only the characterization of the arc, instead of the theory of
  ordinary points of *Kurven*. It is formalized
  ([`External.Menger1925.subsingleton_or_arc_or_circle_of_orderLE_two`](../../Menger1927/External/Menger1925/OrderTwo.lean#L42)).
- *The embedding of a tree* (pp. 109–110). Leading each arc through a point of its tree that is farthest from
  the point of attachment also makes the trees of every branch shrink to a point (E10), and is
  shorter to state than the rule used here. Each arc then has at least half the diameter of its tree, and
  only finitely many of the arcs of a branch can have a diameter `≧ ε`, because the points of a tree are
  regular.

### The formalization

- `Basic/` holds Kőnig's theorem on bipartite graphs, for `Mathlib.Combinatorics.SimpleGraph`, next to
  Hall's theorem, and a lemma on cardinalities of sets.
- ContinuumTheory has material for Mathlib: the arc theorem for locally connected continua, the
  characterization of the arc and the circle, boundary bumping, the theorem of Hahn and Mazurkiewicz,
  Janiszewski's theorems, the Jordan curve theorem and the characterization of the sphere. DimensionTheory has
  the covering dimension, the dimension of `ℝⁿ` and Nöbeling's theorem.
- The theorem on `n` arcs in all locally connected continua (Nöbeling 1932†) would continue Part I. Satz γ is
  proved without the regularity of the points; the finite boundaries in the proof of Satz β need a
  replacement.
- Nöbeling's theorem of 1931 that there is no universal regular curve, and the topological
  characterizations of the sponge and the carpet, would continue Part II.
