module

public import ContinuumTheory.Continuum.NestedIntersection
public import ContinuumTheory.Curve.Regular
public import ContinuumTheory.TopologicalGraph.Order
public import Menger1927.PartII.Tetrahedron.Coordinates
public import Mathlib.Analysis.Convex.PathConnected

/-! # The tetrahedral curve: continuum, orders of its points

* `tetraHalf i`: the homothety of ratio `1 / 2` with center `tetraVertex i`. The set
  `tetraStep (n + 1)` is the union of the images of `tetraStep n` under the four homotheties
  (`tetraStep_succ`).
* `isCompact_tetrahedralCurve`, `isConnected_tetrahedralCurve`: the curve is the intersection of a
  decreasing sequence of continua.
* `orderLE_six`: every point of the curve is of order at most `6`. The tetrahedra of step `n` that
  do not contain `x` leave a small neighbourhood of `x`, whose frontier consists of vertices, other
  than `x`, of the one or two tetrahedra of step `n` that contain `x`.
* `exists_isLeg_tetrahedralCurve`: the midpoint of an edge of the first tetrahedron, where two
  tetrahedra of the first step meet, is the vertex of a leg of six arcs of the curve: the edges of
  the two tetrahedra that end there.

## References

* W. Sierpiński, *Sur une courbe dont tout point est un point de ramification*, C. R. Acad. Sci.
  Paris 160 (1915), 302-305: the segments of the triangle curve that meet at the vertices of its
  triangles.
-/

@[expose] public section

open Set Topology

local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)

namespace Menger1927

/-! ### The four homotheties -/

/-- The homothety of ratio `1 / 2` with center `tetraVertex i`. -/
noncomputable def tetraHalf (i : Fin 4) (x : ℝ³) : ℝ³ :=
  (1 / 2 : ℝ) • tetraVertex i + (1 / 2 : ℝ) • x

theorem continuous_tetraHalf (i : Fin 4) : Continuous (tetraHalf i) := by
  unfold tetraHalf
  fun_prop

theorem tetraCoord_half (i j : Fin 4) (x : ℝ³) :
    tetraCoord j (tetraHalf i x) = ((if j = i then 1 else 0) + tetraCoord j x) / 2 := by
  rw [tetraHalf, tetraCoord_combo j _ _ (by norm_num), tetraCoord_vertex]
  ring

/-- The midpoint of the vertices `i` and `j` is the image of each under the homothety centered at
the other. -/
theorem tetraHalf_vertex_comm (i j : Fin 4) :
    tetraHalf i (tetraVertex j) = tetraHalf j (tetraVertex i) :=
  add_comm _ _

theorem tetraHalf_vertex_self (i : Fin 4) : tetraHalf i (tetraVertex i) = tetraVertex i := by
  rw [tetraHalf, ← add_smul]
  norm_num

/-- The address of a tetrahedron with a first letter added. -/
theorem tetraAddr_cons {n : ℕ} (i : Fin 4) (w : Fin n → Fin 4) (j : Fin 4) :
    (tetraAddr (Fin.cons i w : Fin (n + 1) → Fin 4) j : ℝ) =
      2 ^ n * (if j = i then 1 else 0) + tetraAddr w j := by
  rw [tetraAddr_eq_sum, tetraAddr_eq_sum, Fin.sum_univ_succ]
  simp only [Fin.cons_zero, Fin.cons_succ, Fin.val_zero, Fin.val_succ, zero_add, pow_one,
    eq_comm (a := i), mul_add]
  have h : ∀ k : Fin n, (2 ^ ((k : ℕ) + 1 + 1) : ℝ)⁻¹ * (if w k = j then 1 else 0) =
      2⁻¹ * ((2 ^ ((k : ℕ) + 1) : ℝ)⁻¹ * if w k = j then 1 else 0) := by
    intro k
    rw [pow_succ _ ((k : ℕ) + 1), mul_inv]
    ring
  simp only [h, ← Finset.mul_sum]
  rw [pow_succ]
  ring

/-- The homothety centered at the vertex `i` maps the tetrahedron with address `w` onto the one
whose address is `w` with the first letter `i` added. -/
theorem tetraHalf_mem_tetraPiece_iff {n : ℕ} {i : Fin 4} {w : Fin n → Fin 4} {x : ℝ³} :
    tetraHalf i x ∈ tetraPiece (Fin.cons i w : Fin (n + 1) → Fin 4) ↔ x ∈ tetraPiece w := by
  simp only [mem_tetraPiece_iff, tetraAddr_cons, tetraCoord_half]
  refine forall_congr' fun j => ?_
  have h : (2 : ℝ) ^ (n + 1) * (((if j = i then 1 else 0) + tetraCoord j x) / 2) =
      2 ^ n * (if j = i then 1 else 0) + 2 ^ n * tetraCoord j x := by
    rw [pow_succ]; ring
  rw [h, add_le_add_iff_left]

theorem tetraHalf_surjective (i : Fin 4) : Function.Surjective (tetraHalf i) := by
  intro x
  refine ⟨(2 : ℝ) • x - tetraVertex i, ?_⟩
  rw [tetraHalf]
  module

/-- The set of step `n + 1` consists of four copies of the set of step `n`. -/
theorem tetraStep_succ (n : ℕ) : tetraStep (n + 1) = ⋃ i, tetraHalf i '' tetraStep n := by
  ext x
  simp only [tetraStep, mem_iUnion, mem_image]
  constructor
  · rintro ⟨w, hw⟩
    obtain ⟨y, rfl⟩ := tetraHalf_surjective (w 0) x
    rw [← Fin.cons_self_tail w] at hw
    exact ⟨w 0, y, ⟨Fin.tail w, tetraHalf_mem_tetraPiece_iff.1 hw⟩, rfl⟩
  · rintro ⟨i, y, ⟨w, hw⟩, rfl⟩
    exact ⟨Fin.cons i w, tetraHalf_mem_tetraPiece_iff.2 hw⟩

/-! ### The steps decrease to a continuum -/

/-- A tetrahedron of step `n + 1` lies in the tetrahedron of step `n` whose address is without the
last letter. -/
theorem tetraPiece_subset_init {n : ℕ} (w : Fin (n + 1) → Fin 4) :
    tetraPiece w ⊆ tetraPiece fun k : Fin n => w k.castSucc := by
  intro x hx
  rw [mem_tetraPiece_iff] at hx ⊢
  intro i
  have h := hx i
  rw [tetraAddr_succ, pow_succ] at h
  push_cast at h
  have h0 : (0 : ℝ) ≤ if w (Fin.last n) = i then 1 else 0 := by split_ifs <;> norm_num
  linarith

theorem tetraStep_antitone : Antitone tetraStep := by
  refine antitone_nat_of_succ_le fun n => iUnion_subset fun w => ?_
  exact (tetraPiece_subset_init w).trans (subset_iUnion (fun w => tetraPiece w) _)

theorem isCompact_tetrahedron : IsCompact tetrahedron :=
  (finite_range tetraVertex).isCompact_convexHull (𝕜 := ℝ)

theorem isCompact_tetraPiece {n : ℕ} (w : Fin n → Fin 4) : IsCompact (tetraPiece w) :=
  isCompact_tetrahedron.image (by fun_prop)

theorem isCompact_tetraStep (n : ℕ) : IsCompact (tetraStep n) :=
  isCompact_iUnion fun w => isCompact_tetraPiece w

/-- The empty address is that of the first tetrahedron. -/
theorem tetraPiece_zero (w : Fin 0 → Fin 4) : tetraPiece w = tetrahedron := by
  ext x
  simp [mem_tetraPiece_iff, mem_tetrahedron_iff, tetraAddr_zero]

theorem tetraStep_zero : tetraStep 0 = tetrahedron := by
  simp only [tetraStep, tetraPiece_zero, iUnion_const]

/-- A segment between two vertices of the tetrahedron lies in every step: each of its halves is the
image of the segment under the homothety centered at one of its ends. -/
theorem segment_tetraVertex_subset_tetraStep (i j : Fin 4) (n : ℕ) :
    segment ℝ (tetraVertex i) (tetraVertex j) ⊆ tetraStep n := by
  induction n with
  | zero =>
    rw [tetraStep_zero]
    exact (convex_convexHull ℝ _).segment_subset (subset_convexHull ℝ _ (mem_range_self i))
      (subset_convexHull ℝ _ (mem_range_self j))
  | succ n ih =>
    rintro x ⟨a, b, ha, hb, hab, rfl⟩
    rw [tetraStep_succ, mem_iUnion]
    rcases le_total (1 / 2) a with h | h
    · refine ⟨i, (2 * a - 1) • tetraVertex i + (2 * b) • tetraVertex j,
        ih ⟨2 * a - 1, 2 * b, by linarith, by linarith, by linarith, rfl⟩, ?_⟩
      rw [tetraHalf]
      module
    · refine ⟨j, (2 * a) • tetraVertex i + (2 * b - 1) • tetraVertex j,
        ih ⟨2 * a, 2 * b - 1, by linarith, by linarith, by linarith, rfl⟩, ?_⟩
      rw [tetraHalf]
      module

theorem tetraVertex_mem_tetraStep (i : Fin 4) (n : ℕ) : tetraVertex i ∈ tetraStep n :=
  segment_tetraVertex_subset_tetraStep i i n (left_mem_segment ℝ _ _)

/-- Each step is connected: the four copies of the preceding step meet two by two in the midpoints
of the edges. -/
theorem isConnected_tetraStep (n : ℕ) : IsConnected (tetraStep n) := by
  induction n with
  | zero =>
    rw [tetraStep_zero]
    exact (convex_convexHull ℝ _).isConnected ((range_nonempty _).convexHull)
  | succ n ih =>
    have hc : ∀ i, IsConnected (tetraHalf i '' tetraStep n) := fun i =>
      ih.image _ (continuous_tetraHalf i).continuousOn
    rw [tetraStep_succ]
    refine IsConnected.iUnion_of_reflTransGen hc fun i j => Relation.ReflTransGen.single ?_
    exact ⟨tetraHalf i (tetraVertex j), mem_image_of_mem _ (tetraVertex_mem_tetraStep j n),
      tetraHalf_vertex_comm j i ▸ mem_image_of_mem _ (tetraVertex_mem_tetraStep i n)⟩

theorem isCompact_tetrahedralCurve : IsCompact tetrahedralCurve :=
  (isCompact_tetraStep 0).of_isClosed_subset
    (isClosed_iInter fun n => (isCompact_tetraStep n).isClosed) (iInter_subset _ 0)

theorem isConnected_tetrahedralCurve : IsConnected tetrahedralCurve :=
  .iInter_of_directed tetraStep_antitone.directed_ge isCompact_tetraStep isConnected_tetraStep

theorem exists_mem_tetraPiece {x : ℝ³} (hx : x ∈ tetrahedralCurve) (n : ℕ) :
    ∃ w : Fin n → Fin 4, x ∈ tetraPiece w :=
  mem_iUnion.1 (mem_iInter.1 hx n)

/-- The homotheties map the curve into itself. -/
theorem tetraHalf_mem_tetrahedralCurve (i : Fin 4) {x : ℝ³} (hx : x ∈ tetrahedralCurve) :
    tetraHalf i x ∈ tetrahedralCurve := by
  refine mem_iInter.2 fun n => tetraStep_antitone (Nat.le_succ n) ?_
  rw [tetraStep_succ]
  exact mem_iUnion.2 ⟨i, mem_image_of_mem _ (mem_iInter.1 hx n)⟩

/-- The edges of the tetrahedron lie in the curve. -/
theorem segment_tetraVertex_subset (i j : Fin 4) :
    segment ℝ (tetraVertex i) (tetraVertex j) ⊆ tetrahedralCurve :=
  subset_iInter fun n => segment_tetraVertex_subset_tetraStep i j n

/-! ### Small tetrahedra -/

/-- Two vertices of the tetrahedron have distance `1`. -/
theorem dist_tetraVertex {i j : Fin 4} (hij : i ≠ j) :
    dist (tetraVertex i) (tetraVertex j) = 1 := by
  have h : ‖tetraVertex i - tetraVertex j‖ ^ 2 = 1 := by
    rw [norm_sub_sq_real, ← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq,
      inner_tetraVertex, inner_tetraVertex, inner_tetraVertex, ite_eq_left rfl, ite_eq_left rfl,
      ite_eq_right hij]
    norm_num
  rw [dist_eq_norm]
  exact (sq_eq_sq₀ (norm_nonneg _) zero_le_one).1 (by rw [h, one_pow])

/-- Two points of a tetrahedron of step `n` have distance at most `2⁻ⁿ`. -/
theorem dist_le_of_mem_tetraPiece {n : ℕ} {w : Fin n → Fin 4} {x y : ℝ³} (hx : x ∈ tetraPiece w)
    (hy : y ∈ tetraPiece w) : dist x y ≤ (1 / 2) ^ n := by
  obtain ⟨x, hx, rfl⟩ := hx
  obtain ⟨y, hy, rfl⟩ := hy
  have hdiam : Metric.diam tetrahedron ≤ 1 := by
    rw [tetrahedron, convexHull_diam]
    refine Metric.diam_le_of_forall_dist_le zero_le_one ?_
    rintro _ ⟨i, rfl⟩ _ ⟨j, rfl⟩
    rcases eq_or_ne i j with rfl | hij
    · rw [dist_self]; exact zero_le_one
    · exact (dist_tetraVertex hij).le
  have h : dist x y ≤ 1 :=
    (Metric.dist_le_diam_of_mem isCompact_tetrahedron.isBounded hx hy).trans hdiam
  simp only [dist_add_right, dist_smul₀, norm_inv, norm_pow, Real.norm_ofNat]
  rw [one_div, inv_pow]
  exact mul_le_of_le_one_right (by positivity) h

/-! ### Every point is of order at most six -/

/-- The vertex of `tetraPiece w` at the corner `j`. -/
noncomputable def tetraCorner {n : ℕ} (w : Fin n → Fin 4) (j : Fin 4) : ℝ³ :=
  (2 ^ n : ℝ)⁻¹ • tetraVertex j + ∑ k : Fin n, (2 ^ ((k : ℕ) + 1) : ℝ)⁻¹ • tetraVertex (w k)

/-- For two different tetrahedra of the same step there is a vertex of the first that is their only
possible common point. -/
theorem exists_eq_tetraCorner {n : ℕ} {w w' : Fin n → Fin 4} (hne : w ≠ w') :
    ∃ j, ∀ x, x ∈ tetraPiece w → x ∈ tetraPiece w' → x = tetraCorner w j := by
  obtain ⟨j, hj⟩ := exists_two_pow_mul_tetraCoord_eq hne
  refine ⟨j, fun x hx hx' => eq_of_tetraCoord_eq fun i => ?_⟩
  have h2 : (2 : ℝ) ^ n ≠ 0 := by positivity
  refine mul_left_cancel₀ h2 ?_
  rw [hj x hx hx' i, tetraCorner, tetraCoord_address, tetraCoord_vertex, add_comm]

/-- The points other than `x` that a tetrahedron of step `n` containing `x` shares with tetrahedra
of the same step not containing `x` are among the vertices of the first; six vertices suffice for
all the tetrahedra of the step that contain `x`, since there are at most two of them, and `x` is a
vertex of both when there are two. -/
theorem exists_finset_corners {n : ℕ} {x : ℝ³} (hx : ∃ w : Fin n → Fin 4, x ∈ tetraPiece w) :
    ∃ F : Finset ℝ³, F.card ≤ 6 ∧ ∀ (w w' : Fin n → Fin 4) (y : ℝ³), x ∈ tetraPiece w →
      x ∉ tetraPiece w' → y ∈ tetraPiece w → y ∈ tetraPiece w' → y ∈ F := by
  classical
  obtain ⟨w₁, h₁⟩ := hx
  by_cases hex : ∃ w₂, w₂ ≠ w₁ ∧ x ∈ tetraPiece w₂
  · obtain ⟨w₂, hne, h₂⟩ := hex
    obtain ⟨j₁, hj₁⟩ := exists_eq_tetraCorner hne.symm
    obtain ⟨j₂, hj₂⟩ := exists_eq_tetraCorner hne
    have hx₁ := hj₁ x h₁ h₂
    have hx₂ := hj₂ x h₂ h₁
    refine ⟨(Finset.univ.erase j₁).image (tetraCorner w₁) ∪
      (Finset.univ.erase j₂).image (tetraCorner w₂), ?_, fun w w' y hxw hxw' hyw hyw' => ?_⟩
    · have hcard : ∀ (w : Fin n → Fin 4) (j : Fin 4),
          ((Finset.univ.erase j).image (tetraCorner w)).card ≤ 3 := fun w j =>
        Finset.card_image_le.trans (by rw [Finset.card_erase_of_mem (Finset.mem_univ j),
          Finset.card_univ, Fintype.card_fin])
      exact (Finset.card_union_le _ _).trans (Nat.add_le_add (hcard _ _) (hcard _ _))
    · have hww' : w ≠ w' := fun h => hxw' (h ▸ hxw)
      obtain ⟨j, hj⟩ := exists_eq_tetraCorner hww'
      have hy := hj y hyw hyw'
      have hyx : y ≠ x := fun h => hxw' (h ▸ hyw')
      have hw : w = w₁ ∨ w = w₂ := by
        by_contra! h
        exact not_three_tetraPiece h.1 h.2 hne.symm hxw h₁ h₂
      rw [Finset.mem_union, Finset.mem_image, Finset.mem_image]
      rcases hw with rfl | rfl
      · refine Or.inl ⟨j, Finset.mem_erase.2 ⟨fun h => hyx ?_, Finset.mem_univ j⟩, hy.symm⟩
        rw [hy, hx₁, h]
      · refine Or.inr ⟨j, Finset.mem_erase.2 ⟨fun h => hyx ?_, Finset.mem_univ j⟩, hy.symm⟩
        rw [hy, hx₂, h]
  · push Not at hex
    refine ⟨Finset.univ.image (tetraCorner w₁), Finset.card_image_le.trans (by
      rw [Finset.card_univ, Fintype.card_fin]; norm_num), fun w w' y hxw hxw' hyw hyw' => ?_⟩
    obtain rfl : w = w₁ := by
      by_contra h
      exact hex w h hxw
    have hww' : w ≠ w' := fun h => hxw' (h ▸ hxw)
    obtain ⟨j, hj⟩ := exists_eq_tetraCorner hww'
    exact Finset.mem_image.2 ⟨j, Finset.mem_univ j, (hj y hyw hyw').symm⟩

/-- Every point `x` of the tetrahedral curve is of order at most `6`: the points of the curve in no
tetrahedron of step `n` that misses `x` form an open neighbourhood of `x`, which lies in the union
of the tetrahedra of step `n` that contain `x` and is small for large `n`. A point of its frontier
lies in a tetrahedron of step `n` that contains `x` and in one that does not. -/
theorem orderLE_six (x : tetrahedralCurve) : OrderLE x 6 := by
  intro U hU
  obtain ⟨ε, hε, hεU⟩ := Metric.mem_nhds_iff.1 hU
  obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one hε (by norm_num : (1 / 2 : ℝ) < 1)
  have hcl : ∀ w : Fin n → Fin 4, IsClosed {y : tetrahedralCurve | (y : ℝ³) ∈ tetraPiece w} :=
    fun w => (isCompact_tetraPiece w).isClosed.preimage continuous_subtypeVal
  set V : Set tetrahedralCurve :=
    ⋂ (w : Fin n → Fin 4) (_ : (x : ℝ³) ∉ tetraPiece w), {y | (y : ℝ³) ∈ tetraPiece w}ᶜ with hVdef
  have hVo : IsOpen V :=
    isOpen_iInter_of_finite fun w => isOpen_iInter_of_finite fun _ => (hcl w).isOpen_compl
  have hxV : x ∈ V := mem_iInter₂.2 fun w hw => hw
  set D : Set tetrahedralCurve :=
    ⋃ (w : Fin n → Fin 4) (_ : (x : ℝ³) ∈ tetraPiece w), {y | (y : ℝ³) ∈ tetraPiece w} with hDdef
  have hDc : IsClosed D :=
    isClosed_iUnion_of_finite fun w => isClosed_iUnion_of_finite fun _ => hcl w
  have hVD : V ⊆ D := by
    intro y hy
    obtain ⟨w, hw⟩ := exists_mem_tetraPiece y.2 n
    have hxw : (x : ℝ³) ∈ tetraPiece w := by
      by_contra h
      exact mem_iInter₂.1 hy w h hw
    exact mem_iUnion₂.2 ⟨w, hxw, hw⟩
  refine ⟨V, hVo, hxV, fun y hy => hεU ?_, ?_⟩
  · obtain ⟨w, hxw, hyw⟩ := mem_iUnion₂.1 (hVD hy)
    exact (dist_le_of_mem_tetraPiece hyw hxw).trans_lt hn
  · obtain ⟨F, hF, hFy⟩ := exists_finset_corners (exists_mem_tetraPiece x.2 n)
    have hsub : Subtype.val '' frontier V ⊆ (F : Set ℝ³) := by
      rintro _ ⟨y, hy, rfl⟩
      rw [hVo.frontier_eq] at hy
      obtain ⟨w, hxw, hyw⟩ := mem_iUnion₂.1 (closure_minimal hVD hDc hy.1)
      obtain ⟨w', hw'⟩ := not_forall.1 fun h => hy.2 (mem_iInter.2 h)
      obtain ⟨hxw', hyw'⟩ : (x : ℝ³) ∉ tetraPiece w' ∧ (y : ℝ³) ∈ tetraPiece w' := by
        simpa only [mem_iInter, mem_compl_iff, mem_ofPred_eq, not_forall, not_not,
          exists_prop] using hw'
      exact hFy w w' y hxw hxw' hyw hyw'
    calc (frontier V).encard = (Subtype.val '' frontier V).encard :=
          (Subtype.val_injective.encard_image _).symm
      _ ≤ (F : Set ℝ³).encard := encard_le_encard hsub
      _ ≤ (6 : ℕ) := by rw [encard_coe_eq_coe_finsetCard]; exact_mod_cast hF

/-! ### A point of order six -/

/-- The six edges that end at the midpoint of the edge `0 1` of the first tetrahedron: the pair
`(c, k)` stands for the edge of the first-step tetrahedron at the vertex `c ∈ {0, 1}` from its
corner `k`, not the midpoint, to the midpoint. -/
abbrev TetraLegIndex : Type :=
  {p : Fin 4 × Fin 4 // (p.1 = 0 ∧ p.2 ≠ 1) ∨ (p.1 = 1 ∧ p.2 ≠ 0)}

/-- The coordinates of the points of the six edges. -/
theorem tetraCoord_leg (c k j : Fin 4) {a b : ℝ} (hab : a + b = 1) :
    tetraCoord j (a • tetraHalf c (tetraVertex k) + b • tetraHalf 0 (tetraVertex 1)) =
      a * ((if j = c then 1 else 0) + if j = k then 1 else 0) / 2 +
        b * ((if j = 0 then 1 else 0) + if j = 1 then 1 else 0) / 2 := by
  rw [tetraCoord_combo j _ _ hab, tetraCoord_half, tetraCoord_half, tetraCoord_vertex,
    tetraCoord_vertex]
  ring

/-- The midpoint of the edge `0 1` of the first tetrahedron is the vertex of a leg of six arcs of
the curve: the edges that end there of the two tetrahedra of the first step that meet there. For
the triangle curve, Sierpiński (1915, p. 305) observes in the same way that four segments of the
curve meet at each vertex of its triangles, the vertices of the first triangle excepted. -/
theorem exists_isLeg_tetrahedralCurve :
    ∃ (p : tetrahedralCurve) (L : TetraLegIndex → Set tetrahedralCurve), IsLeg p L := by
  have hmem : ∀ c k l : Fin 4,
      segment ℝ (tetraHalf c (tetraVertex k)) (tetraHalf c (tetraVertex l)) ⊆ tetrahedralCurve := by
    rintro c k l _ ⟨a, b, ha, hb, hab, rfl⟩
    have h := tetraHalf_mem_tetrahedralCurve c
      (segment_tetraVertex_subset k l ⟨a, b, ha, hb, hab, rfl⟩)
    have e : tetraHalf c (a • tetraVertex k + b • tetraVertex l) =
        a • tetraHalf c (tetraVertex k) + b • tetraHalf c (tetraVertex l) := by
      obtain rfl : b = 1 - a := by linarith
      simp only [tetraHalf]
      module
    rwa [e] at h
  have hseg : ∀ c k : Fin 4, (c = 0 ∧ k ≠ 1) ∨ (c = 1 ∧ k ≠ 0) →
      segment ℝ (tetraHalf c (tetraVertex k)) (tetraHalf 0 (tetraVertex 1)) ⊆
        tetrahedralCurve := by
    rintro c k (⟨rfl, -⟩ | ⟨rfl, -⟩)
    · exact hmem 0 k 1
    · rw [tetraHalf_vertex_comm 0 1]
      exact hmem 1 k 0
  have hne : ∀ c k : Fin 4, (c = 0 ∧ k ≠ 1) ∨ (c = 1 ∧ k ≠ 0) →
      tetraHalf c (tetraVertex k) ≠ tetraHalf 0 (tetraVertex 1) := by
    rintro c k (⟨rfl, hk⟩ | ⟨rfl, hk⟩) h
    · have h1 := congrArg (tetraCoord 1) h
      simp [tetraCoord_half, tetraCoord_vertex, hk.symm] at h1
    · have h0 := congrArg (tetraCoord 0) h
      simp [tetraCoord_half, tetraCoord_vertex, hk.symm] at h0
  have harc : ∀ i : TetraLegIndex, IsArc (segment ℝ (tetraHalf i.1.1 (tetraVertex i.1.2))
      (tetraHalf 0 (tetraVertex 1))) (tetraHalf i.1.1 (tetraVertex i.1.2))
      (tetraHalf 0 (tetraVertex 1)) := fun i => by
    rw [← Path.range_segment]
    exact Path.isArc_range _ (Path.segment_injective_of_ne (hne _ _ i.2))
  have hp : tetraHalf 0 (tetraVertex 1) ∈ tetrahedralCurve :=
    hmem 0 1 1 (left_mem_segment ℝ _ _)
  refine ⟨⟨_, hp⟩, fun i => Subtype.val ⁻¹' segment ℝ (tetraHalf i.1.1 (tetraVertex i.1.2))
    (tetraHalf 0 (tetraVertex 1)), fun i => ⟨_, (harc i).preimage_val (hseg _ _ i.2)⟩, ?_⟩
  -- Two of the segments meet only in the midpoint: compare the barycentric coordinates.
  intro i j hij
  refine Subset.antisymm ?_ (singleton_subset_iff.2
    ⟨right_mem_segment ℝ _ _, right_mem_segment ℝ _ _⟩)
  rintro ⟨z, hz⟩ ⟨⟨a, b, ha, hb, hab, h⟩, ⟨a', b', ha', hb', hab', h'⟩⟩
  rw [mem_singleton_iff, Subtype.mk.injEq]
  change _ = z at h h'
  rcases ha.eq_or_lt with rfl | ha
  · rw [zero_add] at hab
    rw [← h, hab, zero_smul, one_smul, zero_add]
  rcases ha'.eq_or_lt with rfl | ha'
  · rw [zero_add] at hab'
    rw [← h', hab', zero_smul, one_smul, zero_add]
  exfalso
  obtain ⟨⟨c, k⟩, hck⟩ := i
  obtain ⟨⟨d, l⟩, hdl⟩ := j
  have key : ∀ m, a * ((if m = c then 1 else 0) + if m = k then 1 else 0) / 2 +
        b * ((if m = 0 then 1 else 0) + if m = 1 then 1 else 0) / 2 =
      a' * ((if m = d then 1 else 0) + if m = l then 1 else 0) / 2 +
        b' * ((if m = 0 then 1 else 0) + if m = 1 then 1 else 0) / 2 := fun m => by
    rw [← tetraCoord_leg c k m hab, ← tetraCoord_leg d l m hab', h, h']
  have hite : ∀ m n : Fin 4, (0 : ℝ) ≤ if m = n then 1 else 0 := fun m n => by
    split_ifs <;> norm_num
  -- Edges of the same tetrahedron with the same corner are equal.
  have hsame : a = a' → c = d → b = b' → False := by
    rintro rfl rfl rfl
    have hk := key k
    have hkl : k ≠ l := fun hkl => hij (Subtype.ext (Prod.ext rfl hkl))
    rw [ite_eq_left rfl, ite_eq_right hkl] at hk
    linarith
  rcases hck with ⟨hc, hk⟩ | ⟨hc, hk⟩ <;> rcases hdl with ⟨hd, hl⟩ | ⟨hd, hl⟩ <;>
    simp only at hc hk hd hl <;> subst hc hd
  · have h1 := key 1
    simp only [ite_eq_right hk.symm, ite_eq_right hl.symm] at h1
    norm_num at h1
    exact hsame (by linarith) rfl h1
  · have h1 := key 1
    simp only [ite_eq_right hk.symm] at h1
    norm_num at h1
    linarith [mul_nonneg ha'.le (hite 1 l)]
  · have h1 := key 1
    simp only [ite_eq_right hl.symm] at h1
    norm_num at h1
    linarith [mul_nonneg ha.le (hite 1 k)]
  · have h1 := key 0
    simp only [ite_eq_right hk.symm, ite_eq_right hl.symm] at h1
    norm_num at h1
    exact hsame (by linarith) rfl h1

end Menger1927
