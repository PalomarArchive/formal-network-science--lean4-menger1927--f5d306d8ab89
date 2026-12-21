module

public import Menger1927.PartII.Tetrahedron.Construction
public import Menger1927.PartII.Tetrahedron.Curve

/-! # Part II (pp. 107-108): the tetrahedral curve

The paper proposes, as a candidate for a universal curve of a special kind in `ℝ³`, the following
spatial analogue of Sierpiński's triangle curve: a regular tetrahedron with sides of length `1` is
the union of an octahedron with sides of length `1 / 2` and of four tetrahedra with sides of length
`1 / 2`; remove the inside of the octahedron, repeat in each of the four remaining tetrahedra, and
so on. The set obtained is `tetrahedralCurve`. The inside of the octahedron is taken relative to the
tetrahedron, in which the construction takes place: removing it leaves exactly the four corner
tetrahedra. Taken in `ℝ³`, it would leave the four faces of the octahedron that lie in the faces of
the tetrahedron, and the set obtained would be two-dimensional (see the docstring of
`tetrahedralCurve`).

* `tetrahedron_eq_union` (`II:tetra-split`): the decomposition of the tetrahedron.
* `tetraStepPaper_eq` (`II:tetra-construction`): the set that the paper's construction leaves after `n` steps is the union
  `tetraStep n` of the tetrahedra of step `n`, so that `tetrahedralCurve` is the set that the
  construction leaves (`tetrahedralCurve_eq_iInter_tetraStepPaper`).
* `tetrahedralCurve_order_six` (`II:tetrahedron`): the tetrahedral curve is a curve of order six.
* `tetrahedralCurve_decomposition` (`II:tetra-decomp`, footnote 1 of p. 108): every regular curve
  that embeds in the tetrahedral curve is, for every `ε > 0`, the union of finitely many continua of
  diameter less than `ε`, any two of which meet in at most one point.

The proofs work in the barycentric coordinates of the tetrahedron and are prepared in
`Tetrahedron/Coordinates.lean`, `Tetrahedron/Construction.lean` (the removal of the octahedra) and
`Tetrahedron/Curve.lean` (the order of the points).
-/

@[expose] public section

open Set Topology

namespace Menger1927

/-- (`II:tetra-split`, p. 107) "Jedes Tetraeder, dessen Seiten die Länge `1` haben, ist Summe von
einem Oktaeder, dessen Seiten die Länge `1/2` haben und von vier Tetraedern, deren Seiten die
Länge `1/2` haben": the sides of `tetrahedron` have length `1`, the sides of the inscribed
octahedron (between midpoints of edges with a common vertex) have length `1 / 2`, and the
tetrahedron is the union of the octahedron and of the four tetrahedra of the first step, each the
image of the tetrahedron under a homothety of ratio `1 / 2`. The paper gives no argument. A point of
the tetrahedron with a barycentric coordinate at least `1 / 2` lies in the corner tetrahedron at
that vertex; a point with all coordinates at most `1 / 2` lies in the octahedron. -/
theorem tetrahedron_eq_union :
    (∀ i j, i ≠ j → dist (tetraVertex i) (tetraVertex j) = 1) ∧
      (∀ i j k, i ≠ j → j ≠ k → i ≠ k →
        dist (midpoint ℝ (tetraVertex i) (tetraVertex j))
          (midpoint ℝ (tetraVertex i) (tetraVertex k)) = 1 / 2) ∧
      tetrahedron = tetraOctahedron ∪ ⋃ i : Fin 4, tetraPiece ![i] := by
  refine ⟨fun i j hij => dist_tetraVertex hij, fun i j k _ hjk _ => ?_, ?_⟩
  · have h : midpoint ℝ (tetraVertex i) (tetraVertex j) -
        midpoint ℝ (tetraVertex i) (tetraVertex k) =
          (1 / 2 : ℝ) • (tetraVertex j - tetraVertex k) := by
      simp only [midpoint_eq_smul_add, invOf_eq_inv]
      module
    rw [dist_eq_norm, h, norm_smul, ← dist_eq_norm, dist_tetraVertex hjk]
    norm_num
  · have hpiece : ∀ (i : Fin 4) (x : EuclideanSpace ℝ (Fin 3)), x ∈ tetraPiece ![i] ↔
        x ∈ tetrahedron ∧ 1 / 2 ≤ tetraCoord i x := by
      intro i x
      have hi : (![i] : Fin 1 → Fin 4) = (Fin.snoc (![] : Fin 0 → Fin 4) i : Fin 1 → Fin 4) := by
        funext k
        obtain rfl : k = Fin.last 0 := Fin.eq_zero k
        rw [Fin.snoc_last]
        rfl
      rw [hi, mem_tetraPiece_snoc_iff, tetraPiece_zero, tetraAddr_zero, Nat.cast_zero, zero_add,
        pow_zero, one_mul]
    ext x
    simp only [mem_union, mem_iUnion, hpiece, mem_tetraOctahedron_iff, mem_tetrahedron_iff]
    constructor
    · intro hx
      by_cases h : ∃ i, 1 / 2 ≤ tetraCoord i x
      · exact Or.inr (h.imp fun i hi => ⟨hx, hi⟩)
      · push Not at h
        exact Or.inl fun i => ⟨hx i, (h i).le⟩
    · rintro (h | ⟨i, h, -⟩)
      · exact fun i => (h i).1
      · exact h

/-- (`II:tetra-construction`, pp. 107-108) "Wir tilgen nun aus einem solchen Tetraeder das Innere dieses eingeschriebenen
Oktaeders, wiederholen dieses Verfahren in jedem der vier übrigbleibenden Tetraeder und fahren so ad
infinitum fort": the set that this construction leaves after `n` steps (`tetraStepPaper n`, with
the interior of an octahedron taken relative to the tetrahedron in which it is inscribed) is
`tetraStep n`, the union of the tetrahedra of the `n`-th step. From each tetrahedron of a step the
removal leaves its four corner tetrahedra, and it takes nothing from the other tetrahedra of the
step, which meet the first at most in a vertex. -/
theorem tetraStepPaper_eq (n : ℕ) : tetraStepPaper n = tetraStep n := by
  induction n with
  | zero => rw [tetraStepPaper, tetraStep_zero]
  | succ n ih =>
    rw [tetraStepPaper, ih]
    ext x
    constructor
    · rintro ⟨hx, hr⟩
      obtain ⟨w, hw⟩ := mem_iUnion.1 hx
      have h : x ∈ tetraPiece w \ tetraRemoved w := ⟨hw, fun h => hr (mem_iUnion.2 ⟨w, h⟩)⟩
      rw [tetraPiece_diff_tetraRemoved] at h
      obtain ⟨i, hi⟩ := mem_iUnion.1 h
      exact mem_iUnion.2 ⟨_, hi⟩
    · intro hx
      obtain ⟨v, hv⟩ := mem_iUnion.1 hx
      have h : x ∈ tetraPiece (Fin.init v) \ tetraRemoved (Fin.init v) := by
        rw [tetraPiece_diff_tetraRemoved]
        exact mem_iUnion.2 ⟨v (Fin.last n), by rwa [Fin.snoc_init_self]⟩
      refine ⟨mem_iUnion.2 ⟨_, h.1⟩, fun hr => ?_⟩
      obtain ⟨w, hw⟩ := mem_iUnion.1 hr
      by_cases hwv : w = Fin.init v
      · exact h.2 (hwv ▸ hw)
      · exact notMem_tetraRemoved_of_ne hwv h.1 hw

/-- (pp. 107-108) The tetrahedral curve is the set that the construction of the paper, continued ad
infinitum, leaves of the tetrahedron. -/
theorem tetrahedralCurve_eq_iInter_tetraStepPaper :
    tetrahedralCurve = ⋂ n : ℕ, tetraStepPaper n := by
  simp only [tetrahedralCurve, tetraStepPaper_eq]

/-- (`II:tetrahedron`, p. 108) "Es entsteht eine Kurve sechster Ordnung": the tetrahedral curve is
a curve, all of whose points are of order at most `6`, and some of whose points are of order `6`.
"Kurve sechster Ordnung" is read as a curve of order exactly six: of order at most six (p. 97) and
not of order at most five.

The paper gives no argument; it presents the curve as the spatial generalization of Sierpiński's
triangle curve. The curve is the intersection of a decreasing sequence of continua. Every point is
of order at most `6`, since a point lies in at most two tetrahedra of a step, and these meet the
others only in vertices (`orderLE_six`). At the midpoint of an edge of the first tetrahedron six
segments of the curve meet, as four do at the vertices of the triangles of Sierpiński's curve (C. R.
160 (1915), p. 305), and by p. 98 a point in which six arcs end that are otherwise disjoint is not
of order less than six (`OrderLE.card_le_of_isLeg`). -/
theorem tetrahedralCurve_order_six :
    IsCurve tetrahedralCurve ∧ (∀ x : tetrahedralCurve, OrderLE x 6) ∧
      ∃ x : tetrahedralCurve, HasOrder x 6 := by
  have : CompactSpace tetrahedralCurve := isCompact_iff_compactSpace.1 isCompact_tetrahedralCurve
  have : ConnectedSpace tetrahedralCurve :=
    isConnected_iff_connectedSpace.1 isConnected_tetrahedralCurve
  refine ⟨(isRegularCurve_of_forall_isRegularPoint fun x => (orderLE_six x).isRegularPoint).1,
    orderLE_six, ?_⟩
  obtain ⟨p, L, hL⟩ := exists_isLeg_tetrahedralCurve
  refine ⟨p, orderLE_six p, fun m hm h => ?_⟩
  have hcard := h.card_le_of_isLeg hL
  have h6 : Fintype.card TetraLegIndex = 6 := by decide
  omega

/-- (`II:tetra-decomp`, p. 108, footnote 1) "Alle reguläre Kurven, welche in eine Kurve der
geschilderten Art oder in eine ähnliche Kurve einbettbar sind, haben die Eigenschaft, dass sie in
endlich viele beliebig kleine Kontinua zerlegbar sind, die zu je zweien höchstens einen Punkt
gemein haben": every regular curve `K` that has a topological embedding into the tetrahedral curve
is, for every `ε > 0`, the union of finitely many continua (compact connected subsets) of diameter
less than `ε`, any two of which meet in at most one point. The statement covers the tetrahedral
curve; "eine ähnliche Kurve" (a similar curve) is not made precise in the paper.

The paper gives no argument. The one used is that of the theorem it compares the property with, that
a regular curve is a union of finitely many small continua with finite intersections (Menger 1925,
Satz XX, p. 300), with the tetrahedra of a step of sufficiently small diameter in place of the
neighbourhoods with finite frontiers: the part of `K` in one of them is a closed set whose frontier
is finite, since it lies in the vertices that the tetrahedron shares with others, so that it has
finitely many components (Hilfssatz B there), and two different tetrahedra have at most one common
point. -/
theorem tetrahedralCurve_decomposition {K : Type*} [MetricSpace K] (hK : IsRegularCurve K)
    (hemb : ∃ f : K → tetrahedralCurve, IsEmbedding f) {ε : ℝ} (hε : 0 < ε) :
    ∃ 𝒞 : Finset (Set K), (∀ C ∈ 𝒞, IsCompact C ∧ IsConnected C ∧ Metric.diam C < ε) ∧
      ⋃₀ (𝒞 : Set (Set K)) = univ ∧
      (𝒞 : Set (Set K)).Pairwise fun C D => (C ∩ D).Subsingleton := by
  classical
  obtain ⟨⟨hcpt, hconn, -⟩, -⟩ := hK
  obtain ⟨f, hf⟩ := hemb
  set g : K → EuclideanSpace ℝ (Fin 3) := fun x => f x with hgdef
  have hg : IsEmbedding g := IsEmbedding.subtypeVal.comp hf
  -- The inverse of the embedding is uniformly continuous.
  obtain ⟨δ, hδ, hgδ⟩ : ∃ δ > 0, ∀ x y : K, dist (g x) (g y) < δ → dist x y < ε / 2 := by
    have : CompactSpace (range g) := isCompact_iff_compactSpace.1 (isCompact_range hg.continuous)
    obtain ⟨δ, hδ, h⟩ := Metric.uniformContinuous_iff.1
      (CompactSpace.uniformContinuous_of_continuous hg.toHomeomorph.symm.continuous) (ε / 2)
      (half_pos hε)
    refine ⟨δ, hδ, fun x y hxy => ?_⟩
    have hxy' := @h (hg.toHomeomorph x) (hg.toHomeomorph y) hxy
    rwa [Homeomorph.symm_apply_apply, Homeomorph.symm_apply_apply] at hxy'
  obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one hδ (by norm_num : (1 / 2 : ℝ) < 1)
  -- The part of `K` in each tetrahedron of step `n` is closed and has a finite frontier.
  set D : (Fin n → Fin 4) → Set K := fun w => g ⁻¹' tetraPiece w with hDdef
  have hDc : ∀ w, IsClosed (D w) := fun w =>
    (isCompact_tetraPiece w).isClosed.preimage hg.continuous
  have hDinter : ∀ w w', w ≠ w' → (D w ∩ D w').Subsingleton := fun w w' hne x hx y hy =>
    hg.injective (subsingleton_tetraPiece_inter hne hx hy)
  have hDcover : ∀ x, ∃ w, x ∈ D w := fun x => exists_mem_tetraPiece (f x).2 n
  have hDfr : ∀ w, (frontier (D w)).Finite := by
    intro w
    refine (finite_iUnion fun w' : Fin n → Fin 4 =>
      finite_iUnion fun h : w ≠ w' => (hDinter w w' h).finite).subset fun x hx => ?_
    rw [(hDc w).frontier_eq] at hx
    by_contra hnot
    simp only [mem_iUnion, not_exists] at hnot
    have hO : IsOpen (⋂ (w') (_ : w ≠ w'), (D w')ᶜ) :=
      isOpen_iInter_of_finite fun w' => isOpen_iInter_of_finite fun _ => (hDc w').isOpen_compl
    refine hx.2 (mem_interior.2 ⟨_, fun y hy => ?_, hO,
      mem_iInter₂.2 fun w' hne hxw' => hnot w' hne ⟨hx.1, hxw'⟩⟩)
    obtain ⟨w', hyw'⟩ := hDcover y
    by_cases h : w = w'
    · exact h ▸ hyw'
    · exact absurd hyw' (mem_iInter₂.1 hy w' h)
  -- The components of these parts are the continua.
  have hfin : (⋃ w, {c | ∃ x ∈ D w, connectedComponentIn (D w) x = c}).Finite :=
    finite_iUnion fun w => (hDc w).finite_connectedComponentIn (hDfr w)
  refine ⟨hfin.toFinset, fun C hC => ?_, ?_, fun C hC C' hC' hne => ?_⟩
  · rw [Finite.mem_toFinset] at hC
    obtain ⟨w, x, hx, rfl⟩ := mem_iUnion.1 hC
    refine ⟨((hDc w).isClosed_connectedComponentIn x).isCompact,
      isConnected_connectedComponentIn_iff.2 hx, ?_⟩
    refine (Metric.diam_le_of_forall_dist_le (half_pos hε).le fun y hy z hz => ?_).trans_lt
      (half_lt_self hε)
    have hy' : g y ∈ tetraPiece w := connectedComponentIn_subset (D w) x hy
    have hz' : g z ∈ tetraPiece w := connectedComponentIn_subset (D w) x hz
    exact (hgδ y z ((dist_le_of_mem_tetraPiece hy' hz').trans_lt hn)).le
  · refine eq_univ_of_forall fun x => ?_
    obtain ⟨w, hw⟩ := hDcover x
    rw [Finite.coe_toFinset]
    exact ⟨_, mem_iUnion.2 ⟨w, x, hw, rfl⟩, mem_connectedComponentIn hw⟩
  · rw [Finite.coe_toFinset] at hC hC'
    obtain ⟨w, x, hx, rfl⟩ := mem_iUnion.1 hC
    obtain ⟨w', x', hx', rfl⟩ := mem_iUnion.1 hC'
    by_cases hww' : w = w'
    · subst hww'
      rintro y ⟨hy, hy'⟩
      exact absurd ((connectedComponentIn_eq hy).trans (connectedComponentIn_eq hy').symm) hne
    · exact (hDinter w w' hww').anti (inter_subset_inter (connectedComponentIn_subset _ _)
        (connectedComponentIn_subset _ _))

end Menger1927
