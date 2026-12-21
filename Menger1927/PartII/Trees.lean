module

public import Menger1927.PartII.Defs
public import Menger1927.PartII.Trees.ArcSum
public import Menger1927.PartII.Trees.Segments
public import Menger1927.PartII.Trees.UniversalCharacterization
public import Menger1927.PartII.Trees.UniversalComponents
public import Menger1927.PartII.Trees.UniversalLiteral
public import Menger1927.PartII.Trees.UniversalNoOmega
public import Mathlib.Topology.InductiveDimension.Functions

/-! # Part II (pp. 108-111): universal tree curves

A tree curve (*Baumkurve*) is a regular curve containing no topological circle (`IsTreeCurve`), and
a tree curve of order `n` one all of whose points are of order at most `n`. The orders run over
`n ∈ ℕ ∪ {ω}`, with `ω` as `⊤ : ℕ∞`; since every point of a tree curve is regular, the tree curves
of order `ω` are all the tree curves (`OrderLEENat`). The paper's trees `B_n`, `n = 3, 4, …, ω`, are
built from segments and triangles in the plane (`IsTreeSystem`, `treeB`).

The theorem of p. 108 (`thm:II-trees`), in its parts:

* `theorem_II_trees_universal`: for every `n`, there are tree curves of order `n` in the plane that
  contain a topological image of every tree curve of order `n` (for `n = ω`, of every tree curve);
* `theorem_II_trees_segments`: some of them are the union of countably many segments and of a
  zero-dimensional set of end points;
* `theorem_II_trees_iff`: a tree curve contains a topological image of every tree curve of order `n`
  exactly when it has a subtree whose branch points are all of order `n` and dense in it (for
  `n = 2`, an arc). The condition as printed, a subtree in which the points of order `n` are dense,
  is not sufficient for `n ≥ 4`, and is for `n = 2` and `n = 3` (`TreesIffLiteral`,
  `treesIffLiteral_iff`, `II:trees-literal`);
* `theorem_II_trees_iff_arcs`: the same with a subtree in which the points of order `n` are dense on
  every arc.

The construction and the sketch (pp. 108-111):

* `exists_isTreeSystem` (`II:trees-choices`): the choices that make `B_n` exist;
* `treeB_locallyConnected` (`II:trees-B-lc`), `treeB_not_containsCircle` (`II:trees-B-circle`),
  `treeB_isTreeCurve` (`II:trees-B-tree`): `B_n` is a tree curve whose branch points are of order
  `n`; `treeB_branchPoints_dense` (`II:trees-B-dense`): they are dense in `B_n`;
* `exists_isArc_isEndPoint` (`II:trees-embed-arc`) and `isTreeCurve_closure_components`
  (`II:trees-components`): the arc `s` and the trees `b_i` of the embedding;
* `treeB_universal` (`II:trees-embed`): every tree curve of order `n` embeds in `B_n`;
* `nonempty_homeomorph_of_dense_branchPoints` (`II:trees-unique`): the tree curves whose branch
  points are all of order `n` and dense are homeomorphic to one another;
* `treeB_embedding_of_universal` (`II:trees-universal-B`): every universal tree curve of order `n`
  contains a copy of `B_n`;
* `exists_universal_noOmega` and `universal_noOmega_iff` (`II:trees-no-omega`): the tree curves
  without points of order `ω` have universal members, characterized by a subtree in which, for
  every `m`, the branch points of order greater than `m` are dense on every arc. The condition as
  printed, their density in the subtree, is not sufficient (`UniversalNoOmegaIffLiteral`,
  `not_universalNoOmegaIffLiteral`, `II:trees-no-omega-literal`);
* `isTreeCurve_eq_semicontinuum_union` (`II:trees-sum`, in `Trees/ArcSum.lean`): every tree curve
  with more than one point is the union of a semicontinuum made of countably many arcs and of a
  zero-dimensional set of end points.

The plane is `EuclideanSpace ℝ (Fin 2)`, a topological image is the image of a topological
embedding, a subtree of `Y` is a subset of `Y` that is a tree curve, and the order of a point of a
subtree is its order in the subtree. A branch point is a point of order at least `3`
(`IsBranchPoint`), an end point a point of order `1` (`IsEndPoint`).
-/

@[expose] public section

open Set Topology

local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)

namespace Menger1927

/-! ## The trees `B_n` (pp. 108-109) -/

/-- (`II:trees-choices`, pp. 108-109) The choices that make `B_n` can be made: for every
`n = 3, 4, …, ω` and every nondegenerate segment `[a, b]` of the plane there are segments,
triangles and sets `T`, `T'` that satisfy the conditions of pp. 108-109, starting from `[a, b]`
("Wir bestimmen sodann sukzessive …"), with the restrictions that `IsMSet` and `IsTreeSystem` add
to them: the end points of each segment are not in its set `T`, each triangle meets the segment it
is attached to only in its vertex, and the triangles of the `k`-th step shrink as `k` grows.

The paper does not say why the choices are possible. For any sets `T`, without the end points of
`S`, and `T'` as it asks for, the segments `S_k` and the triangles `D_k` of one set `m_n(S, D)`
are determined successively, as on pp. 108-109 (`exists_isMSet`): since `T'` contains none of its
accumulation points, `D_k` can be taken in a sector around the line `g_k` that meets the sectors
of the other lines through the same point `t_k` of `T` only in `t_k`; and since the triangles
`D_m`, `m < k`, at other points of `T` do not contain `t_k`, a small enough `D_k` avoids them. -/
theorem exists_isTreeSystem {n : ℕ∞} (hn : 3 ≤ n) {a b : ℝ²} (hab : a ≠ b) :
    ∃ (x y : List ℕ → ℝ²) (Δ : List ℕ → Set ℝ²) (T T' : List ℕ → Set ℝ²) (t' : List ℕ → ℝ²),
      IsTreeSystem n x y Δ T T' t' ∧ x [] = a ∧ y [] = b :=
  exists_isTreeSystem_of_ne hn hab

/-- (`II:trees-B-lc`, p. 109) "`B_n` ist sicher zusammenhängend im kleinen": for every choice of
the construction, `B_n` is a continuum (compact and connected, as a tree curve is) and locally
connected.

The paper gives no argument. For every `ε > 0`, only finitely many triangles have a diameter of at
least `ε`; the segments of these triangles and the first segment are cut in finitely many pieces
shorter than `ε`, and each piece is taken with the parts of `B_n` in the smaller triangles attached
to it. So `B_n` is the union of finitely many continua of arbitrarily small diameter, and hence
locally connected (`IsArcTree.exists_finite_cover`). -/
theorem treeB_locallyConnected {n : ℕ∞} (hn : 3 ≤ n) {x y : List ℕ → ℝ²}
    {Δ : List ℕ → Set ℝ²} {T T' : List ℕ → Set ℝ²} {t' : List ℕ → ℝ²}
    (h : IsTreeSystem n x y Δ T T' t') :
    IsCompact (treeB x y) ∧ IsConnected (treeB x y) ∧ LocallyConnectedSpace (treeB x y) := by
  have : CompactSpace (treeB x y) := isCompact_iff_compactSpace.mp h.isCompact_treeB
  obtain ⟨γ, τ, D, hA, -⟩ := h.exists_isArcTree hn
  exact ⟨h.isCompact_treeB, isConnected_iff_connectedSpace.mpr hA.connectedSpace,
    hA.locallyConnectedSpace⟩

/-- (`II:trees-B-circle`, p. 109) "`B_n` kann keinen topologischen Kreis als Teil enthalten": for
every choice of the construction, `B_n` contains no topological circle.

The argument is the paper's (`IsArcTree.exists_range_subset_cell_cons`,
`IsArcTree.not_containsCircle`). A circle `K` in `B_n` with a point in the triangle `D_{i₁}`, other
than its vertex, lies in `D_{i₁}`, because `K` without the vertex is connected and the part of `B_n`
in `D_{i₁}` without the vertex is open and closed in `B_n` without the vertex; so it is disjoint
from the other triangles of the first step but for their vertices. In the same way it lies in one
triangle `D_{i₁ i₂}` of the second step, and in one of every step, so that its diameter is not
positive. The paper leaves out that `K` has points in some triangle of each step: otherwise it would
lie on one segment, which contains no circle. The argument uses the conditions
`IsMSet.inter_segment` and `IsTreeSystem.diam_lt_of_length`. -/
theorem treeB_not_containsCircle {n : ℕ∞} (hn : 3 ≤ n) {x y : List ℕ → ℝ²}
    {Δ : List ℕ → Set ℝ²} {T T' : List ℕ → Set ℝ²} {t' : List ℕ → ℝ²}
    (h : IsTreeSystem n x y Δ T T' t') :
    ¬ ContainsCircle (treeB x y) := by
  have : CompactSpace (treeB x y) := isCompact_iff_compactSpace.mp h.isCompact_treeB
  obtain ⟨γ, τ, D, hA, -⟩ := h.exists_isArcTree hn
  exact hA.not_containsCircle

/-- (`II:trees-B-tree`, p. 109) "Die Menge `B_n` ist ein Baum. … Man sieht ferner, dass der Baum
`B_n` nur Verzweigungspunkte von `n`-ter Ordnung enthält (`n = 3, 4, … ω`)": for every choice of
the construction, `B_n` is a tree curve, and each of its branch points is of order `n`.

As in the paper, `B_n` is a tree curve because it is a locally connected continuum
(`treeB_locallyConnected`) that contains no topological circle (`treeB_not_containsCircle`); that
such a continuum is a regular curve, which the paper uses without saying so, is
`isTreeCurve_of_not_containsCircle`. For the order of the branch points the paper gives no argument:
a point of `B_n` on none of the segments, and an end point of a segment that is not on the previous
one, have small neighbourhoods with one frontier point; an inner point of a segment at which `m`
triangles are attached has small neighbourhoods with `m + 2` frontier points, and is the vertex of a
leg of `m + 2` arcs; and `m` is `n - 2`, the number of points of `T'`, or `0`
(`IsArcTree.hasOrderENat_apply`). -/
theorem treeB_isTreeCurve {n : ℕ∞} (hn : 3 ≤ n) {x y : List ℕ → ℝ²}
    {Δ : List ℕ → Set ℝ²} {T T' : List ℕ → Set ℝ²} {t' : List ℕ → ℝ²}
    (h : IsTreeSystem n x y Δ T T' t') :
    IsTreeCurve (treeB x y) ∧ ∀ z : treeB x y, IsBranchPoint z → HasOrderENat z n := by
  obtain ⟨hc, hconn, hlc⟩ := treeB_locallyConnected hn h
  have : CompactSpace (treeB x y) := isCompact_iff_compactSpace.mp hc
  have : ConnectedSpace (treeB x y) := isConnected_iff_connectedSpace.mp hconn
  exact ⟨isTreeCurve_of_not_containsCircle (treeB_not_containsCircle hn h),
    fun z hz => h.hasOrderENat_of_isBranchPoint hn hz⟩

/-- (`II:trees-B-dense`, pp. 109-111) The branch points of `B_n` are dense in `B_n`. The paper
does not state it, but uses it: `B_n` is one of the trees "welche nur Verzweigungspunkte `n`-ter
Ordnung enthalten und in welchen diese Verzweigungspunkte dicht liegen" of pp. 110-111, and it is
the subtree `B'` of the necessity in `theorem_II_trees_iff`. The sets `T` are dense in the
segments, and their points are branch points. -/
theorem treeB_branchPoints_dense {n : ℕ∞} (hn : 3 ≤ n) {x y : List ℕ → ℝ²}
    {Δ : List ℕ → Set ℝ²} {T T' : List ℕ → Set ℝ²} {t' : List ℕ → ℝ²}
    (h : IsTreeSystem n x y Δ T T' t') :
    Dense {z : treeB x y | IsBranchPoint z} := by
  rw [Subtype.dense_iff]
  refine closure_minimal (fun z hz => ?_) isClosed_closure
  obtain ⟨k, hz⟩ := mem_iUnion.mp hz
  obtain ⟨w, -, hz⟩ := mem_iUnion₂.mp hz
  refine closure_mono (fun u hu => ?_) ((h.isMSet w).segment_subset_closure hz)
  obtain ⟨m, rfl⟩ := h.exists_eq_x hn hu
  have hm : x (m :: w) ∈ treeB x y := h.segment_subset_treeB hn (m :: w) (left_mem_segment ℝ _ _)
  exact ⟨⟨_, hm⟩, HasOrderENat.isBranchPoint hn (h.hasOrderENat hn m w hm), rfl⟩

/-! ## The embedding into `B_n` (pp. 109-110) -/

/-- (`II:trees-embed`, pp. 109-110) "Wir zeigen weiter, dass `B_ω` ein umfassendster Baum ist. …
Ist `b` ein Baum `n`-ter Ordnung, so kann diese Abbildung offenbar auf einen Teil von `B_n`
hergestellt werden": for every choice of the construction, every tree curve of order `n` (for
`n = ω`, every tree curve) has a topological embedding into `B_n`.

The scan prints "Dreiecke des `n`-ten Schrittes" and "eine Strecke des `n`-ten Schrittes" (p. 110)
for the `k`-th step. It prints "dem Baum `b_{i₁ i₁ … i_k}`" (p. 110) for `b_{i₁ i₂ … i_k}`. It
prints "auf einen Teil von `G_n`" (p. 110) for `G_ω`.

The proof is the paper's (`IsTarget.exists_isEmbedding`): an arc `s` of `b` joining two end points
(`II:trees-embed-arc`) is mapped onto the segment `S` so that its branch points go into the set
`T`, by Cantor's back and forth argument, which the paper leaves to the reader; to the closures of
the components of `b - s` (`II:trees-components`) triangles of the next step are assigned, and so
on; a point of `b` on none of the arcs is sent to the intersection of the triangles that correspond
to the trees that contain it. For a tree of order `n` the triangles of `B_n` suffice, because at a
point of an arc at most `n - 2` trees are attached, and `n - 2` triangles at each point of `T`.

The paper leaves to the reader that the map is topological ("man überzeugt sich leicht davon"). It
is one-to-one, because the trees of a branch have at most one common point, and so have the
triangles. It is continuous, because its values lie in a compact set and its graph is closed: the
products of a tree and its triangle meet the graph of the map of the arc, and are small but for
finitely many at each step (`IsArcSystem.exists_isEmbedding`).

Departure from the paper: the arcs `s_{i₁ … i_k}` are chosen with one condition more. For arbitrary
arcs to end points, the trees `b_{i₁}, b_{i₁ i₂}, …` of a branch can have a common arc, and the map
is then not injective. So each arc is led through the first point, in a fixed sequence with points
on every arc of `b`, that its tree contains (`exists_isArcSystem`). -/
theorem treeB_universal {n : ℕ∞} (hn : 3 ≤ n) {x y : List ℕ → ℝ²}
    {Δ : List ℕ → Set ℝ²} {T T' : List ℕ → Set ℝ²} {t' : List ℕ → ℝ²}
    (h : IsTreeSystem n x y Δ T T' t') (Y : Type) [MetricSpace Y] (hY : IsTreeCurve Y)
    (hYn : ∀ z : Y, OrderLEENat z n) :
    ∃ f : Y → treeB x y, IsEmbedding f := by
  have := hY.isDendrite
  rcases subsingleton_or_nontrivial Y with hs | hs
  · exact ⟨fun _ => ⟨x [], h.segment_subset_treeB hn [] (left_mem_segment ℝ _ _)⟩,
      .of_subsingleton _⟩
  · obtain ⟨f, hf, hsub, -⟩ := h.exists_isEmbedding hn hY
      (fun z => orderLEENat_iff_cutNumber_le.1 (hYn z)) (full := False) False.elim
    exact ⟨codRestrict f _ fun z => hsub (mem_range_self z), hf.codRestrict _ _⟩

/-- **Theorem** (`thm:II-trees-segments`, p. 108), second part. "Unter diesen umfassendsten
Baumkurven gibt es solche, welche Summe von abzählbar vielen Strecken und einer nulldimensionalen
Menge von Endpunkten sind": for every `n ∈ ℕ ∪ {ω}` with `n ≥ 2`, some of the universal tree curves
of order `n` in the plane are the union of countably many (nondegenerate) segments and of a set `E`
of dimension `0` all of whose points are end points of the tree curve.

The statement asks `n ≥ 2`: a tree curve of order at most `1` is a point, whose order is `0`, so
that it is not an end point and the claim fails for `n ≤ 1`. For `n = 3, 4, …, ω` the paper's
trees `B_n` are such trees: `E` is the set of the points of `B_n` on none of the segments `S_w`,
each of which is the intersection of nested triangles `D_{i₁}, D_{i₁ i₂}, …`
(`IsTreeSystem.exists_segments`; the paper gives no argument). For `n = 2`, a segment is one, with
its two end points as `E`. -/
theorem theorem_II_trees_segments (n : ℕ∞) (hn : 2 ≤ n) :
    ∃ B : Set ℝ², (IsTreeCurve B ∧ (∀ z : B, OrderLEENat z n) ∧
      ∀ (Y : Type) [MetricSpace Y], IsTreeCurve Y → (∀ y : Y, OrderLEENat y n) →
        ∃ f : Y → B, IsEmbedding f) ∧
      ∃ (𝒮 : Set (Set ℝ²)) (E : Set ℝ²), 𝒮.Countable ∧
        (∀ S ∈ 𝒮, ∃ a b : ℝ², a ≠ b ∧ S = segment ℝ a b) ∧ B = ⋃₀ 𝒮 ∪ E ∧
        smallInductiveDimension E = 0 ∧ ∀ z : B, (z : ℝ²) ∈ E → IsEndPoint z := by
  rcases hn.eq_or_lt with rfl | hn
  · obtain ⟨a, b, hab⟩ := exists_pair_ne ℝ²
    exact ⟨segment ℝ a b, ⟨(segment_isTreeCurve hab).1, (segment_isTreeCurve hab).2,
      exists_isEmbedding_segment hab⟩, segment_exists_segments hab⟩
  · have hn3 : 3 ≤ n := by
      rw [← two_add_one_eq_three]
      exact Order.add_one_le_of_lt hn
    obtain ⟨a, b, hab⟩ := exists_pair_ne ℝ²
    obtain ⟨x, y, Δ, T, T', t', h, -, -⟩ := exists_isTreeSystem hn3 hab
    have hB := (treeB_isTreeCurve hn3 h).1
    exact ⟨treeB x y, ⟨hB, h.orderLEENat hn3 hB, treeB_universal hn3 h⟩, h.exists_segments hn3⟩

/-- (`II:trees-unique`, pp. 110-111) "Zugleich ergibt die Konstruktion, dass alle Bäume, welche nur
Verzweigungspunkte `n`-ter Ordnung enthalten und in welchen diese Verzweigungspunkte dicht liegen,
untereinander homöomorph sind": two tree curves whose branch points are all of order `n` and dense
are homeomorphic. Such trees exist for `n = 3, 4, …, ω` only, a branch point being of order at
least `3`.

The construction is that of `treeB_universal`: for such a tree, the branch points on each arc `s`
can be mapped onto the set `T` of the segment, and the trees attached at a point correspond to all
the triangles attached at its image, so that the image is all of `B_n`
(`IsTreeSystem.nonempty_homeomorph`). Both trees are homeomorphic to `B_n`. -/
theorem nonempty_homeomorph_of_dense_branchPoints {n : ℕ∞} {Y Z : Type*}
    [MetricSpace Y] [MetricSpace Z] (hY : IsTreeCurve Y)
    (hYn : ∀ y : Y, IsBranchPoint y → HasOrderENat y n) (hYd : Dense {y : Y | IsBranchPoint y})
    (hZ : IsTreeCurve Z) (hZn : ∀ z : Z, IsBranchPoint z → HasOrderENat z n)
    (hZd : Dense {z : Z | IsBranchPoint z}) :
    Nonempty (Y ≃ₜ Z) := by
  have := hY.isDendrite
  have := hZ.isDendrite
  simp only [isBranchPoint_iff_three_le_cutNumber, hasOrderENat_iff_cutNumber_eq] at hYn hYd hZn hZd
  obtain ⟨u, hu⟩ := hYd.nonempty
  have hn : 3 ≤ n := hYn u hu ▸ hu
  obtain ⟨a, b, hab⟩ := exists_pair_ne ℝ²
  obtain ⟨x, y, Δ, T, T', t', h, -, -⟩ := exists_isTreeSystem hn hab
  obtain ⟨e⟩ := h.nonempty_homeomorph hn hY hYn hYd
  obtain ⟨e'⟩ := h.nonempty_homeomorph hn hZ hZn hZd
  exact ⟨e.trans e'.symm⟩

/-- (`II:trees-universal-B`, p. 111) "Jeder umfassendste Baum `n`-ter Ordnung muss offenbar auch
einen mit `B_n` homöomorphen Teil enthalten": a tree curve of order `n` into which every tree curve
of order `n` embeds contains a topological image of `B_n`, for every choice of the construction:
`B_n` is a tree curve of order `n`. -/
theorem treeB_embedding_of_universal {n : ℕ∞} (hn : 3 ≤ n) {x y : List ℕ → ℝ²}
    {Δ : List ℕ → Set ℝ²} {T T' : List ℕ → Set ℝ²} {t' : List ℕ → ℝ²}
    (h : IsTreeSystem n x y Δ T T' t') {Y : Type*} [MetricSpace Y] (_hY : IsTreeCurve Y)
    (_hYn : ∀ z : Y, OrderLEENat z n)
    (huniv : ∀ (Z : Type) [MetricSpace Z], IsTreeCurve Z → (∀ z : Z, OrderLEENat z n) →
      ∃ f : Z → Y, IsEmbedding f) :
    ∃ f : treeB x y → Y, IsEmbedding f := by
  have hB := (treeB_isTreeCurve hn h).1
  exact huniv (treeB x y) hB (h.orderLEENat hn hB)

/-! ## The theorem of p. 108 -/

/-- **Theorem** (`thm:II-trees`, p. 108), first part. "Es existieren, und zwar in der Ebene,
umfassendste Baumkurven und ferner für jedes `n` Baumkurven `n`-ter Ordnung, die von jeder
Baumkurve `n`-ter Ordnung ein topologisches Bild als Teil enthalten": for every `n ∈ ℕ ∪ {ω}` there
is a subset `B` of the plane that is a tree curve of order `n` and into which every tree curve of
order `n` has a topological embedding. For `n = ω` (`⊤`), these are the universal tree curves.

For `n = 3, 4, …, ω` the paper's tree `B_n` is one (`treeB_universal`). For the other `n`, for which
the paper constructs no tree, a segment is one for `n = 2`, and a point for `n ≤ 1`. -/
theorem theorem_II_trees_universal (n : ℕ∞) :
    ∃ B : Set ℝ², IsTreeCurve B ∧ (∀ z : B, OrderLEENat z n) ∧
      ∀ (Y : Type) [MetricSpace Y], IsTreeCurve Y → (∀ y : Y, OrderLEENat y n) →
        ∃ f : Y → B, IsEmbedding f := by
  obtain ⟨a, b, hab⟩ := exists_pair_ne ℝ²
  rcases le_or_gt n 1 with h1 | h1
  · refine ⟨{a}, (isTreeCurve_singleton a).1, fun z => (isTreeCurve_singleton a).2 z n,
      fun Y _ hY hYn => ?_⟩
    have := subsingleton_of_orderLEENat hY h1 hYn
    exact ⟨fun _ => ⟨a, rfl⟩, .of_subsingleton _⟩
  · have h2 : 2 ≤ n := by
      rw [← one_add_one_eq_two]
      exact Order.add_one_le_of_lt h1
    rcases h2.eq_or_lt with rfl | h2
    · exact ⟨segment ℝ a b, (segment_isTreeCurve hab).1, (segment_isTreeCurve hab).2,
        exists_isEmbedding_segment hab⟩
    · have hn : 3 ≤ n := by
        rw [← two_add_one_eq_three]
        exact Order.add_one_le_of_lt h2
      obtain ⟨x, y, Δ, T, T', t', h, -, -⟩ := exists_isTreeSystem hn hab
      have hB := (treeB_isTreeCurve hn h).1
      exact ⟨treeB x y, hB, h.orderLEENat hn hB, treeB_universal hn h⟩

/-- **Theorem** (`thm:II-trees-iff`, p. 108, and p. 111), third part. "Damit eine Baumkurve `B` alle
Baumkurven `n`-ter Ordnung, bzw. alle Baumkurven überhaupt topologisch enthalte, ist notwendig und
hinreichend, dass `B` einen Teilbaum `B'` enthält, in dem die Punkte `n`-ter bzw. `ω`-ter Ordnung
von `B'` dicht liegen": a tree curve `Y` contains a topological image of every tree curve of order
`n` (for `n = ω`, of every tree curve) if and only if it has a subset `B'` that is a tree curve
whose branch points are all of order `n` (in `B'`) and whose points of order `n` are dense in `B'`.
For `n ≥ 3` the points of order `n` are branch points, and the condition says that the branch
points of `B'` are all of order `n` (for `n = ω`, of order `ω`) and dense in `B'`; for `n = 2` it
says that `B'` is an arc.

The printed condition, that the points of order `n` of `B'` be dense, is sufficient for `n = 2` and
`n = 3`, and is not for `n ≥ 4` (`treesIffLiteral_iff`): `B_ω` has a subtree in which the points of
order `n` are dense, but in which every arc contains an arc whose points are all of order at most
`3`, so that `B_n`, whose points of order `n` are dense on every arc, does not embed in it. The
condition used here is the one that Menger's derivation on p. 111 gives: "Jeder umfassendste Baum
`n`-ter Ordnung muss offenbar auch einen mit `B_n` homöomorphen Teil enthalten", and the branch
points of `B_n` are all of order `n` and dense (`II:trees-B-tree`, `II:trees-B-dense`), which
determines `B_n` up to homeomorphism (`II:trees-unique`). `theorem_II_trees_iff_arcs` states the
theorem with a condition that is weaker for one subtree `B'`, the density of the points of order `n`
on every arc of `B'`.

The proof is this derivation. If `Y` contains an image of every tree curve of order `n`, it contains
one of a universal tree curve of order `n`, which contains one of `B_n`
(`treeB_embedding_of_universal`). Conversely `B'` is homeomorphic to `B_n`
(`nonempty_homeomorph_of_dense_branchPoints`), which is universal (`treeB_universal`). For `n = 2`,
where the paper has no tree `B_n`, a segment takes its place.

The statement asks `n ≥ 2`. For `n = 1` it fails: the tree curves of order at most `1` are the
points, which every tree curve contains, while a segment has no subtree with dense end points
(`not_treesIffLiteral_one`). The paper's `n` are those of its trees `B_n`, `n = 3, 4, …, ω`. -/
theorem theorem_II_trees_iff (n : ℕ∞) (hn : 2 ≤ n) {Y : Type*} [MetricSpace Y]
    (_hY : IsTreeCurve Y) :
    (∀ (Z : Type) [MetricSpace Z], IsTreeCurve Z → (∀ z : Z, OrderLEENat z n) →
        ∃ f : Z → Y, IsEmbedding f) ↔
      ∃ B' : Set Y, IsTreeCurve B' ∧ (∀ z : B', IsBranchPoint z → HasOrderENat z n) ∧
        Dense {z : B' | HasOrderENat z n} := by
  obtain ⟨a, b, hab⟩ := exists_pair_ne ℝ²
  -- The image of a tree curve with the two properties has them.
  have himage : ∀ (X : Type) [MetricSpace X], IsTreeCurve X →
      (∀ z : X, IsBranchPoint z → HasOrderENat z n) → Dense {z : X | HasOrderENat z n} →
      (∃ f : X → Y, IsEmbedding f) →
      ∃ B' : Set Y, IsTreeCurve B' ∧ (∀ z : B', IsBranchPoint z → HasOrderENat z n) ∧
        Dense {z : B' | HasOrderENat z n} := by
    rintro X _ hX hXn hXd ⟨f, hf⟩
    obtain ⟨hB, e, he⟩ := IsTreeCurve.exists_homeomorph_range hX hf
    refine ⟨range f, hB, fun z hz => ?_, ?_⟩
    · obtain ⟨x, rfl⟩ := e.surjective z
      exact ((he x n).1).2 (hXn x (((he x n).2.2).1 hz))
    · refine (e.surjective.denseRange.dense_image e.continuous hXd).mono ?_
      rintro _ ⟨x, hx, rfl⟩
      exact ((he x n).1).2 hx
  rcases hn.eq_or_lt with rfl | hn
  · -- The case of an arc.
    have hseg := segment_isTreeCurve hab
    have := hseg.1.isDendrite
    have : Nontrivial (segment ℝ a b) :=
      ⟨⟨a, left_mem_segment ℝ a b⟩, ⟨b, right_mem_segment ℝ a b⟩,
        fun h => hab (Subtype.ext_iff.1 h)⟩
    refine ⟨fun huniv => ?_, fun ⟨B', hB', _, hd⟩ Z _ hZ hZ2 => ?_⟩
    · refine himage (segment ℝ a b) hseg.1 (fun z hz => absurd ((hseg.2 z).2 2 rfl) hz) ?_
        (huniv _ hseg.1 hseg.2)
      obtain ⟨u, v, huv⟩ := exists_isArc_univ_of_cutNumber_le_two
        fun z : segment ℝ a b => orderLEENat_iff_cutNumber_le.1 (hseg.2 z)
      simp only [hasOrderENat_iff_cutNumber_eq]
      exact dense_cutNumber_eq_two_of_isArc_univ huv
    · have := IsTreeCurve.nontrivial_of_dense hB' one_le_two hd
      obtain ⟨f, hf⟩ := exists_isEmbedding_of_isArc hB' (isArc_segment hab)
        (exists_isEmbedding_segment hab Z hZ hZ2)
      exact ⟨_, IsEmbedding.subtypeVal.comp hf⟩
  · have hn3 : 3 ≤ n := by
      rw [← two_add_one_eq_three]
      exact Order.add_one_le_of_lt hn
    obtain ⟨x, y, Δ, T, T', t', h, -, -⟩ := exists_isTreeSystem hn3 hab
    have hB := treeB_isTreeCurve hn3 h
    refine ⟨fun huniv => ?_, fun ⟨B', hB', hB'n, hd⟩ Z _ hZ hZn => ?_⟩
    · obtain ⟨U, hU, hUn, hUuniv⟩ := theorem_II_trees_universal n
      obtain ⟨g, hg⟩ := huniv U hU hUn
      obtain ⟨f, hf⟩ := treeB_embedding_of_universal hn3 h hU hUn hUuniv
      exact himage (treeB x y) hB.1 hB.2
        ((treeB_branchPoints_dense hn3 h).mono fun z hz => hB.2 z hz)
        ⟨_, hg.comp hf⟩
    · obtain ⟨e⟩ := nonempty_homeomorph_of_dense_branchPoints hB.1 hB.2
        (treeB_branchPoints_dense hn3 h) hB' hB'n
        (hd.mono fun z hz => HasOrderENat.isBranchPoint hn3 hz)
      obtain ⟨f, hf⟩ := treeB_universal hn3 h Z hZ hZn
      exact ⟨_, IsEmbedding.subtypeVal.comp (e.isEmbedding.comp hf)⟩

/-- **Theorem** (`thm:II-trees-iff`, p. 108, and p. 111), third part, with density on arcs: for
`n ≥ 2`, a tree curve `Y` contains a topological image of every tree curve of order `n` (for
`n = ω`, of every tree curve) if and only if it has a subset `B'` with more than one point that is
a tree curve in which the points of order `n` (in `B'`) are dense on every arc.

The printed condition asks that these points be dense in `B'`; the condition here asks it on every
arc of `B'`, as `universal_noOmega_iff` does for the trees without points of order `ω`. It allows
`B'` to have branch points of other orders. For one subtree `B'` it is weaker than the condition of
`theorem_II_trees_iff`, that the branch points of `B'` are all of order `n` and its points of order
`n` dense (`IsTreeCurve.denseOnArcs_of_dense`); a tree curve `Y` has a subtree of the one kind
exactly when it has one of the other.

The necessity is that of `theorem_II_trees_iff`. For the sufficiency, the embedding of p. 110 is
possible into `B'` itself: on every arc of `B'` the points at which at least `n - 2` trees are
attached are dense (`exists_isEmbedding_of_forall_denseOnArcs`). -/
theorem theorem_II_trees_iff_arcs (n : ℕ∞) (hn : 2 ≤ n) {Y : Type*} [MetricSpace Y]
    (hY : IsTreeCurve Y) :
    (∀ (Z : Type) [MetricSpace Z], IsTreeCurve Z → (∀ z : Z, OrderLEENat z n) →
        ∃ f : Z → Y, IsEmbedding f) ↔
      ∃ B' : Set Y, IsTreeCurve B' ∧ B'.Nontrivial ∧
        ∀ (A : Set B') (a b : B'), IsArc A a b → A ⊆ closure (A ∩ {z | HasOrderENat z n}) := by
  refine ⟨fun huniv => ?_, fun ⟨B', hB', hne, hd⟩ Z _ hZ hZn => ?_⟩
  · obtain ⟨B', hB', hB'n, hd⟩ := (theorem_II_trees_iff n hn hY).1 huniv
    have := hB'.isDendrite
    have := IsTreeCurve.nontrivial_of_dense hB' (one_le_two.trans hn) hd
    exact ⟨B', hB', nontrivial_coe_sort.1 this,
      denseOnArcs_iff.1 (IsTreeCurve.denseOnArcs_of_dense hB' hn hB'n hd)⟩
  · have := hB'.isDendrite
    have := hZ.isDendrite
    have := hne.coe_sort
    obtain ⟨f, hf⟩ := exists_isEmbedding_of_forall_denseOnArcs hB' hZ fun y _ =>
      (denseOnArcs_iff.2 hd).mono fun z (hz : HasOrderENat z n) =>
        (orderLEENat_iff_cutNumber_le.1 (hZn y)).trans_eq
          (hasOrderENat_iff_cutNumber_eq.1 hz).symm
    exact ⟨_, IsEmbedding.subtypeVal.comp hf⟩

/-- (`II:trees-literal`, p. 108) The third part of the theorem of p. 108 as printed, for `n`: a
tree curve contains a topological image of every tree curve of order `n` (for `n = ω`, of every
tree curve) if and only if it has a subset `B'` that is a tree curve in which the points of order
`n` (in `B'`) are dense. -/
def TreesIffLiteral (n : ℕ∞) : Prop :=
  ∀ (Y : Type) [MetricSpace Y], IsTreeCurve Y →
    ((∀ (Z : Type) [MetricSpace Z], IsTreeCurve Z → (∀ z : Z, OrderLEENat z n) →
        ∃ f : Z → Y, IsEmbedding f) ↔
      ∃ B' : Set Y, IsTreeCurve B' ∧ Dense {z : B' | HasOrderENat z n})

/-- The tree `B_ω`: a tree curve whose branch points are of order `ω` and dense. -/
theorem exists_treeB_omega : ∃ (Y : Type) (_ : MetricSpace Y), IsTreeCurve Y ∧ Nontrivial Y ∧
    (∀ y : Y, IsBranchPoint y → HasOrderENat y ⊤) ∧ Dense {y : Y | IsBranchPoint y} := by
  obtain ⟨a, b, hab⟩ := exists_pair_ne ℝ²
  obtain ⟨x, y, Δ, T, T', t', h, -, -⟩ := exists_isTreeSystem (n := ⊤) le_top hab
  exact ⟨treeB x y, inferInstance, (treeB_isTreeCurve le_top h).1, h.nontrivial_treeB le_top,
    (treeB_isTreeCurve le_top h).2, treeB_branchPoints_dense le_top h⟩

/-- (`II:trees-literal`, p. 108) The third part of the theorem of p. 108 as printed is false for
every `n ≥ 4`, `ω` included: `B_ω` has a subtree in which the points of order `n` are dense and
which contains no topological image of `B_n`, because each of its arcs contains an arc whose points
are all of order at most `3`.

The subtree keeps, at each branch point of `B_ω`, only some of the components of its complement
(`exists_isDendrite_cutNumber_rare`): `n` of them at the points `g_1, g_2, …`, and three at the
others. For a root `o` and a dense sequence `e_1, e_2, …`, the point `g_j` lies on the arc from `o`
to `e_j` and on none of the arcs from `o` to `e_i`, `i < j`. So the arc from `o` to `e_j` contains
only finitely many of the points `g_i`, while these points are dense in the subtree. -/
theorem not_treesIffLiteral {n : ℕ∞} (hn : 4 ≤ n) : ¬ TreesIffLiteral n := by
  intro hlit
  have hn3 : 3 ≤ n := le_trans (by norm_num) hn
  obtain ⟨Y, _, hY, _, hYω, hYd⟩ := exists_treeB_omega
  obtain ⟨P, hP, -, hPd, hPB⟩ :=
    exists_dense_not_isEmbedding hY hYd hYω (H := fun _ => n) fun _ => hn3
  have := hP.isDendrite
  obtain ⟨hP', e, he⟩ := IsTreeCurve.exists_homeomorph_range hP (IsEmbedding.id (X := P))
  have huniv := (hlit P hP).2 ⟨_, hP', (e.surjective.denseRange.dense_image e.continuous
    (hPd 0)).mono (by
      rintro _ ⟨z, ⟨_, _, hz⟩, rfl⟩
      exact ((he z n).1).2 (hasOrderENat_iff_cutNumber_eq.2 hz))⟩
  obtain ⟨a, b, hab⟩ := exists_pair_ne ℝ²
  obtain ⟨x, y, Δ, T, T', t', h, -, -⟩ := exists_isTreeSystem hn3 hab
  obtain ⟨hB, hBn⟩ := treeB_isTreeCurve hn3 h
  have hBd := treeB_branchPoints_dense hn3 h
  have := hB.isDendrite
  simp only [isBranchPoint_iff_three_le_cutNumber, hasOrderENat_iff_cutNumber_eq] at hBn hBd
  refine hPB (treeB x y) hB (h.nontrivial_treeB hn3) (fun u v huv => ?_)
    (huniv _ hB (h.orderLEENat hn3 hB))
  obtain ⟨z, hz, hz3⟩ := denseOnArcs_three_le_cutNumber hBd u v huv
  exact ⟨z, hz, lt_of_lt_of_le (by norm_num) (hn.trans_eq (hBn z hz3).symm)⟩

/-- (`II:trees-literal`, p. 108) For `n ≥ 2`, the third part of the theorem of p. 108 as printed
holds for `n = 2` and `n = 3` only.

For `n = 3` the printed condition is sufficient because the points of order `3` of `B'` are branch
points, and dense branch points are dense on every arc (`denseOnArcs_three_le_cutNumber`); so
branch points, all of order at least `3`, are dense on every arc of `B'`, and the embedding of
p. 110 into `B'` is possible for the tree curves of order `3`
(`exists_isEmbedding_of_forall_denseOnArcs`). For `n = 2` every tree curve with more than one point
contains the tree curves of order `2`, which are points and arcs. The necessity is that of
`theorem_II_trees_iff`. -/
theorem treesIffLiteral_iff {n : ℕ∞} (hn : 2 ≤ n) : TreesIffLiteral n ↔ n ≤ 3 := by
  refine ⟨fun h => not_lt.1 fun hlt => not_treesIffLiteral ?_ h, fun hn3 Y _ hY =>
    ⟨fun huniv => ?_, fun ⟨B', hB', hd⟩ Z _ hZ hZn => ?_⟩⟩
  · rw [← three_add_one_eq_four]
    exact Order.add_one_le_of_lt hlt
  · obtain ⟨B', hB', -, hd⟩ := (theorem_II_trees_iff n hn hY).1 huniv
    exact ⟨B', hB', hd⟩
  · have := hB'.isDendrite
    have := hZ.isDendrite
    have := IsTreeCurve.nontrivial_of_dense hB' (one_le_two.trans hn) hd
    obtain ⟨f, hf⟩ := exists_isEmbedding_of_forall_denseOnArcs hB' hZ fun y hy => by
      -- A branch point of `Z` is of order `n = 3`.
      have hyn := orderLEENat_iff_cutNumber_le.1 (hZn y)
      obtain rfl : n = 3 := hn3.antisymm (hy.trans hyn)
      exact (denseOnArcs_three_le_cutNumber (hd.mono fun z hz =>
        (hasOrderENat_iff_cutNumber_eq.1 hz).ge)).mono fun z hz => hyn.trans hz
    exact ⟨_, IsEmbedding.subtypeVal.comp hf⟩

/-- (`II:trees-literal`, p. 108) The third part of the theorem of p. 108 as printed is false for
`n = 1`, which the paper does not mention: a segment contains the tree curves of order `1`, which
are points, but the end points of a subtree of a segment, a point or an arc, are not dense in it.
So the condition `2 ≤ n` of `theorem_II_trees_iff` cannot be left out. -/
theorem not_treesIffLiteral_one : ¬ TreesIffLiteral 1 := by
  intro hlit
  obtain ⟨a, b, hab⟩ := exists_pair_ne ℝ²
  obtain ⟨hS, hS2⟩ := segment_isTreeCurve hab
  obtain ⟨B', hB', hd⟩ := (hlit _ hS).1 fun Z _ hZ hZ1 =>
    have := subsingleton_of_orderLEENat hZ le_rfl hZ1
    ⟨fun _ => ⟨a, left_mem_segment ℝ a b⟩, .of_subsingleton _⟩
  have := hS.isDendrite
  have := hB'.isDendrite
  have := IsTreeCurve.nontrivial_of_dense hB' le_rfl hd
  obtain ⟨u, v, huv⟩ := exists_isArc_univ_of_cutNumber_le_two fun z : B' =>
    (IsEmbedding.subtypeVal.cutNumber_le z).trans (orderLEENat_iff_cutNumber_le.1 (hS2 z))
  -- The end points of the arc `B'` are `u` and `v`.
  have hsub : {z : B' | HasOrderENat z 1} ⊆ {u, v} := fun z hz => by
    by_contra hne
    rw [mem_insert_iff, mem_singleton_iff, not_or] at hne
    have := two_le_cutNumber (huv.eq_cutInterval ▸ mem_univ z) (Ne.symm hne.1) (Ne.symm hne.2)
    rw [hasOrderENat_iff_cutNumber_eq.1 hz] at this
    exact absurd this (by norm_num)
  obtain ⟨x, -, hxu, hxv⟩ := exists_mem_cutInterval_ne huv.ne
  have hx := closure_minimal hsub (toFinite {u, v}).isClosed (hd x)
  exact hx.elim hxu hxv

/-! ## Trees without points of order `ω` (p. 111) -/

/-- A subtree of `B_ω` without points of order `ω` in which for every `m` the branch points of order
greater than `m` are dense on every arc. -/
theorem exists_noOmega_tree : ∃ (P : Type) (_ : MetricSpace P), IsTreeCurve P ∧ Nontrivial P ∧
    (∀ z : P, cutNumber z ≠ ⊤) ∧
      ∀ m : ℕ, DenseOnArcs {z : P | 3 ≤ cutNumber z ∧ (m : ℕ∞) < cutNumber z} := by
  obtain ⟨Y, _, hY, _, hYω, hYd⟩ := exists_treeB_omega
  obtain ⟨P, hP, hPn, hPω, hPd⟩ := exists_noOmega_denseOnArcs hY hYd hYω
  exact ⟨P, inferInstance, hP, hPn.coe_sort, hPω, hPd⟩

/-- (`II:trees-no-omega`, p. 111) "Es werde noch erwähnt, dass auch Bäume ohne Punkte der Ordnung
`ω` existieren, die alle Bäume ohne Punkte wachsender Ordnung topologisch enthalten": there is a
tree curve without points of order `ω` into which every tree curve without points of order `ω`
has a topological embedding.

The paper gives no argument. In the subtree of `B_ω` that keeps, at the branch points `p_0, p_1, …`
of `B_ω`, only `3, 4, 5, …` components of the complement, the branch points of order greater than
`m` are dense on every arc for every `m` (`exists_noOmega_tree`). This tree is, like `B_n`, a
system of arcs with trees attached at their branch points, and the embedding of p. 110 into it is
possible: for each branch point of a tree curve without points of order `ω`, the points of each arc
at which enough trees are attached are dense in this arc (`exists_isEmbedding_of_denseOnArcs`). -/
theorem exists_universal_noOmega :
    ∃ (Y : Type) (_ : MetricSpace Y), IsTreeCurve Y ∧ (∀ y : Y, ¬ HasOrderOmega y) ∧
      ∀ (Z : Type) [MetricSpace Z], IsTreeCurve Z → (∀ z : Z, ¬ HasOrderOmega z) →
        ∃ f : Z → Y, IsEmbedding f := by
  obtain ⟨P, _, hP, _, hPω, hPd⟩ := exists_noOmega_tree
  have := hP.isDendrite
  refine ⟨P, inferInstance, hP, fun y hy => hPω y (hasOrderOmega_iff_cutNumber_eq_top.1 hy),
    fun Z _ hZ hZω => ?_⟩
  have := hZ.isDendrite
  exact exists_isEmbedding_of_denseOnArcs hP
    (fun m => (hPd m).mono fun z hz => hz.2) hZ
    fun z hz => hZω z (hasOrderOmega_iff_cutNumber_eq_top.2 hz)

/-- (`II:trees-no-omega-iff`, p. 111) "Diese Bäume sind dadurch charakterisiert, dass sie einen
Teilbaum enthalten, in dem für jedes `n` die Verzweigungspunkte von einer Ordnung `> n` dicht
liegen": a tree curve `Y` without points of order `ω` contains a topological image of every tree
curve without points of order `ω` if and only if it has a subset `B'` with more than one point that
is a tree curve in which, for every `m`, the branch points of order greater than `m` (in `B'`) are
dense on every arc of `B'`.

The printed condition, that these branch points be dense in `B'`, is not sufficient
(`not_universalNoOmegaIffLiteral`): `B_ω` has a subtree without points of order `ω` in which the
branch points of order greater than `m` are dense for every `m`, but in which every arc contains an
arc whose points are all of order at most `3`; it contains no topological image of a tree without
points of order `ω` in which, for every `m`, the branch points of order greater than `m` are dense
on every arc. The condition used here, density on every arc, is what Menger's derivation for the
trees `B_n` (p. 111) gives in this class: a universal tree contains a topological image of such a
tree. For the trees `B_n`, whose branch points are all of order `n`, density in the tree and
density on every arc agree.

The paper gives no argument. The necessity is this derivation, with the tree of
`exists_noOmega_tree`; the sufficiency is the embedding of `exists_universal_noOmega` into `B'`. The
proof uses neither that `Y` is a tree curve nor that it has no point of order `ω`. -/
theorem universal_noOmega_iff {Y : Type*} [MetricSpace Y] (_hY : IsTreeCurve Y)
    (_hYω : ∀ y : Y, ¬ HasOrderOmega y) :
    (∀ (Z : Type) [MetricSpace Z], IsTreeCurve Z → (∀ z : Z, ¬ HasOrderOmega z) →
        ∃ f : Z → Y, IsEmbedding f) ↔
      ∃ B' : Set Y, IsTreeCurve B' ∧ B'.Nontrivial ∧
        ∀ m : ℕ, ∀ (A : Set B') (a b : B'), IsArc A a b →
          A ⊆ closure (A ∩ {z | IsBranchPoint z ∧ ¬ OrderLE z m}) := by
  constructor
  · intro huniv
    obtain ⟨P, _, hP, _, hPω, hPd⟩ := exists_noOmega_tree
    have := hP.isDendrite
    obtain ⟨f, hf⟩ := huniv P hP fun z hz => hPω z (hasOrderOmega_iff_cutNumber_eq_top.1 hz)
    obtain ⟨hB, e, -⟩ := IsTreeCurve.exists_homeomorph_range hP hf
    have := hB.isDendrite
    refine ⟨range f, hB, ?_, fun m => denseOnArcs_iff.1 fun a b hab => ?_⟩
    · obtain ⟨u, v, huv⟩ := exists_pair_ne P
      exact ⟨f u, mem_range_self u, f v, mem_range_self v, hf.injective.ne huv⟩
    · refine ((hPd m).image e a b hab).mono (inter_subset_inter_right _ ?_)
      rintro _ ⟨z, hz, rfl⟩
      rw [mem_ofPred_eq, isBranchPoint_iff_three_le_cutNumber, orderLE_iff_cutNumber_le, not_le,
        ← e.cutNumber_eq]
      exact hz
  · rintro ⟨B', hB', hne, hd⟩ Z _ hZ hZω
    have := hB'.isDendrite
    have := hZ.isDendrite
    have := hne.coe_sort
    obtain ⟨f, hf⟩ := exists_isEmbedding_of_denseOnArcs hB' (fun m =>
      (denseOnArcs_iff.2 (hd m)).mono fun z hz =>
        not_le.1 fun hle => hz.2 (orderLE_iff_cutNumber_le.2 hle)) hZ
      fun z hz => hZω z (hasOrderOmega_iff_cutNumber_eq_top.2 hz)
    exact ⟨_, IsEmbedding.subtypeVal.comp hf⟩

/-- (`II:trees-no-omega-literal`, p. 111) The characterization of p. 111 as printed: a tree curve
without points of order `ω` contains a topological image of every tree curve without points of order
`ω` if and only if it has a subset `B'` that is a tree curve in which, for every `m`, the branch
points of order greater than `m` (in `B'`) are dense. -/
def UniversalNoOmegaIffLiteral : Prop :=
  ∀ (Y : Type) [MetricSpace Y], IsTreeCurve Y → (∀ y : Y, ¬ HasOrderOmega y) →
    ((∀ (Z : Type) [MetricSpace Z], IsTreeCurve Z → (∀ z : Z, ¬ HasOrderOmega z) →
        ∃ f : Z → Y, IsEmbedding f) ↔
      ∃ B' : Set Y, IsTreeCurve B' ∧
        ∀ m : ℕ, Dense {z : B' | IsBranchPoint z ∧ ¬ OrderLE z m})

/-- (`II:trees-no-omega-literal`, p. 111) The characterization of p. 111 as printed is false: `B_ω`
has a subtree without points of order `ω` in which, for every `m`, the branch points of order
greater than `m` are dense, and which is not universal, because each of its arcs contains an arc
whose points are all of order at most `3`. The subtree is that of `not_treesIffLiteral`, with
`j + 4` components kept at the point `g_j`. -/
theorem not_universalNoOmegaIffLiteral : ¬ UniversalNoOmegaIffLiteral := by
  intro hlit
  obtain ⟨Y, _, hY, _, hYω, hYd⟩ := exists_treeB_omega
  obtain ⟨P, hP, hPo, hPd, hPB⟩ := exists_dense_not_isEmbedding hY hYd hYω
    (H := fun j => ((j + 4 : ℕ) : ℕ∞)) fun j => by exact_mod_cast (by omega : 3 ≤ j + 4)
  have := hP.isDendrite
  obtain ⟨hP', e, -⟩ := IsTreeCurve.exists_homeomorph_range hP (IsEmbedding.id (X := P))
  have := hP'.isDendrite
  have hPω : ∀ z : P, ¬ HasOrderOmega z := fun z hz => by
    rw [hasOrderOmega_iff_cutNumber_eq_top] at hz
    rcases hPo z with h | ⟨j, h⟩
    · exact absurd (hz ▸ h) (by norm_num)
    · exact ENat.natCast_ne_top _ (h.symm.trans hz)
  have huniv := (hlit P hP hPω).2 ⟨_, hP', fun m => (e.surjective.denseRange.dense_image
    e.continuous (hPd m)).mono (by
      rintro _ ⟨z, ⟨j, hj, hz⟩, rfl⟩
      rw [mem_ofPred_eq, isBranchPoint_iff_three_le_cutNumber, orderLE_iff_cutNumber_le, not_le,
        ← e.cutNumber_eq, hz]
      exact ⟨by exact_mod_cast (by omega : 3 ≤ j + 4), by exact_mod_cast (by omega : m < j + 4)⟩)⟩
  obtain ⟨B, _, hB, hBn, hBω, hBd⟩ := exists_noOmega_tree
  have := hB.isDendrite
  exact hPB B hB hBn ((hBd 3).mono fun z hz => hz.2)
    (huniv B hB fun z hz => hBω z (hasOrderOmega_iff_cutNumber_eq_top.1 hz))

end Menger1927
