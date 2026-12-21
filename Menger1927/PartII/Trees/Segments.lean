module

public import ContinuumTheory.Dendrite.LimitInterval
public import Menger1927.External.Menger1925.OrderTwo
public import Menger1927.PartII.Trees.Choices
public import Menger1927.PartII.Trees.Limit

/-! # Part II (p. 108): `B_n` as a union of segments and end points

* `IsTreeSystem.isTreeCurve_treeB`: `B_n` is a tree curve, all of whose points are of order at most
  `n`.
* `IsTreeSystem.exists_segments`: `B_n` is the union of the countably many segments `S_w` and of the
  set of the points on none of them, which are end points and form a set of dimension `0`: such a
  point is the intersection of nested triangles `D_{i₁}, D_{i₁ i₂}, …`.
* `segment_isTreeCurve`, `segment_exists_segments`, `exists_isEmbedding_segment`: the case `n = 2`.
  A segment is the union of itself and of its two end points, and contains a topological image of
  every tree curve of order `2`, which is a point or an arc.
-/

@[expose] public section

open Set Topology unitInterval

local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)

namespace Menger1927

/-! ### The trees `B_n`, `n ≥ 3` -/

namespace IsTreeSystem

variable {n : ℕ∞} {x y : List ℕ → ℝ²} {Δ : List ℕ → Set ℝ²} {T T' : List ℕ → Set ℝ²}
  {t' : List ℕ → ℝ²} (h : IsTreeSystem n x y Δ T T' t')
include h

/-- Every branch point of `B_n` is of order `n`. -/
theorem hasOrderENat_of_isBranchPoint (hn : 3 ≤ n) {z : treeB x y} (hz : IsBranchPoint z) :
    HasOrderENat z n := by
  obtain ⟨k, w, hzx⟩ := h.exists_mem_T hn hz
  have h1 := h.hasOrderENat hn k w (hzx ▸ z.2)
  have h2 : z = ⟨x (k :: w), hzx ▸ z.2⟩ := Subtype.ext hzx
  rwa [h2]

/-- The points of `B_n` are of order at most `n`. -/
theorem orderLEENat (hn : 3 ≤ n) (hB : IsTreeCurve (treeB x y)) (z : treeB x y) :
    OrderLEENat z n := by
  refine ⟨fun _ => hB.1.2 z, fun m hm => ?_⟩
  by_cases hz : IsBranchPoint z
  · exact ((h.hasOrderENat_of_isBranchPoint hn hz).2 m hm).1
  · refine (not_not.mp hz : OrderLE z 2).mono ?_
    have : 3 ≤ m := by
      rw [← hm] at hn
      exact_mod_cast hn
    omega

/-- (p. 108) `B_n` is the union of the countably many segments `S_w` and of a set of dimension `0`
of end points: the points on none of the segments. -/
theorem exists_segments (hn : 3 ≤ n) :
    ∃ (𝒮 : Set (Set ℝ²)) (E : Set ℝ²), 𝒮.Countable ∧
      (∀ S ∈ 𝒮, ∃ a b : ℝ², a ≠ b ∧ S = segment ℝ a b) ∧ treeB x y = ⋃₀ 𝒮 ∪ E ∧
      smallInductiveDimension E = 0 ∧ ∀ z : treeB x y, (z : ℝ²) ∈ E → IsEndPoint z := by
  have : CompactSpace (treeB x y) := isCompact_iff_compactSpace.mp h.isCompact_treeB
  obtain ⟨γ, τ, D, hA, hγ⟩ := h.exists_isArcTree hn
  have hseg : ∀ (w : List ℕ) (z : treeB x y),
      (z : ℝ²) ∈ segment ℝ (x w) (y w) ↔ z ∈ range (γ w) := by
    intro w z
    rw [segment_eq_image_lineMap]
    constructor
    · rintro ⟨s, hs, hsz⟩
      exact ⟨⟨s, hs⟩, Subtype.ext ((hγ w ⟨s, hs⟩).trans hsz)⟩
    · rintro ⟨s, rfl⟩
      exact ⟨s, s.2, (hγ w s).symm⟩
  refine ⟨range fun w => segment ℝ (x w) (y w), Subtype.val '' (⋃ w, range (γ w))ᶜ,
    countable_range _, ?_, ?_, ?_, ?_⟩
  · rintro _ ⟨w, rfl⟩
    exact ⟨x w, y w, h.ne w, rfl⟩
  · refine Subset.antisymm (fun z hz => ?_) (union_subset ?_ (Subtype.coe_image_subset _ _))
    · by_cases hzw : (⟨z, hz⟩ : treeB x y) ∈ ⋃ w, range (γ w)
      · obtain ⟨w, hw⟩ := mem_iUnion.mp hzw
        exact Or.inl ⟨_, mem_range_self w, (hseg w ⟨z, hz⟩).mpr hw⟩
      · exact Or.inr ⟨⟨z, hz⟩, hzw, rfl⟩
    · rintro z ⟨_, ⟨w, rfl⟩, hz⟩
      exact h.segment_subset_treeB hn w hz
  · rw [← (IsEmbedding.subtypeVal.homeomorphImage
      ((⋃ w, range (γ w))ᶜ : Set (treeB x y))).smallInductiveDimension_congr]
    exact hA.smallInductiveDimension_compl
  · rintro z ⟨z', hz', hzz'⟩
    rw [← Subtype.ext hzz']
    exact hA.isEndPoint_of_notMem hz'

end IsTreeSystem

/-! ### The case `n = 2` -/

/-- A segment that is not a point is homeomorphic to the unit interval. -/
theorem exists_homeomorph_segment {a b : ℝ²} (hab : a ≠ b) :
    ∃ e : I ≃ₜ segment ℝ a b, (e 0 : ℝ²) = a ∧ (e 1 : ℝ²) = b := by
  let f : I → segment ℝ a b := fun s =>
    ⟨AffineMap.lineMap a b (s : ℝ), by
      rw [segment_eq_image_lineMap]
      exact mem_image_of_mem _ s.2⟩
  have hf : Continuous f := (AffineMap.lineMap_continuous.comp continuous_subtypeVal).subtype_mk _
  have hinj : Function.Injective f := fun s s' hs =>
    Subtype.ext (AffineMap.lineMap_injective ℝ hab (congrArg Subtype.val hs))
  have hsurj : Function.Surjective f := by
    rintro ⟨z, hz⟩
    have hz' := hz
    rw [segment_eq_image_lineMap] at hz'
    obtain ⟨s, hs, hsz⟩ := hz'
    exact ⟨⟨s, hs⟩, Subtype.ext hsz⟩
  let e : I ≃ₜ segment ℝ a b :=
    Continuous.homeoOfEquivCompactToT2 (f := Equiv.ofBijective f ⟨hinj, hsurj⟩) hf
  exact ⟨e, AffineMap.lineMap_apply_zero a b, AffineMap.lineMap_apply_one a b⟩

/-- A segment that is not a point is a tree curve, all of whose points are of order at most `2`. -/
theorem segment_isTreeCurve {a b : ℝ²} (hab : a ≠ b) :
    IsTreeCurve (segment ℝ a b) ∧ ∀ z : segment ℝ a b, OrderLEENat z 2 := by
  obtain ⟨e, -, -⟩ := exists_homeomorph_segment hab
  refine ⟨isTreeCurve_of_homeomorph_unitInterval e, fun z => ⟨fun h2 => ?_, fun m hm => ?_⟩⟩
  · exact absurd h2 (by norm_num)
  · obtain rfl : m = 2 := by exact_mod_cast hm
    have h1 := e.orderLE (unitInterval.orderLE_two (e.symm z))
    rwa [e.apply_symm_apply] at h1

/-- A segment that is not a point is the union of one segment and of its two end points. -/
theorem segment_exists_segments {a b : ℝ²} (hab : a ≠ b) :
    ∃ (𝒮 : Set (Set ℝ²)) (E : Set ℝ²), 𝒮.Countable ∧
      (∀ S ∈ 𝒮, ∃ a b : ℝ², a ≠ b ∧ S = segment ℝ a b) ∧ segment ℝ a b = ⋃₀ 𝒮 ∪ E ∧
      smallInductiveDimension E = 0 ∧
      ∀ z : segment ℝ a b, (z : ℝ²) ∈ E → IsEndPoint z := by
  obtain ⟨e, he0, he1⟩ := exists_homeomorph_segment hab
  refine ⟨{segment ℝ a b}, {a, b}, countable_singleton _, ?_, ?_, ?_, ?_⟩
  · rintro _ rfl
    exact ⟨a, b, hab, rfl⟩
  · rw [sUnion_singleton]
    exact (union_eq_self_of_subset_right
      (pair_subset (left_mem_segment ℝ a b) (right_mem_segment ℝ a b))).symm
  · have : Finite ({a, b} : Set ℝ²) := (toFinite {a, b}).to_subtype
    have : ZeroDimensionalSpace ({a, b} : Set ℝ²) := inferInstance
    have h1 := smallInductiveDimension_le (X := ({a, b} : Set ℝ²)) 0
    refine le_antisymm (by exact_mod_cast h1) (not_lt.mp fun hlt => ?_)
    have h2 := smallInductiveDimension_eq_bot.mp (WithBot.lt_coe_bot.mp hlt)
    exact h2.false ⟨a, mem_insert _ _⟩
  · rintro z (hz | hz)
    · rw [show z = e 0 from Subtype.ext (hz.trans he0.symm)]
      exact e.isEndPoint unitInterval.isEndPoint_zero
    · rw [show z = e 1 from Subtype.ext ((mem_singleton_iff.mp hz).trans he1.symm)]
      exact e.isEndPoint unitInterval.isEndPoint_one

/-- Every tree curve of order `2` has a topological embedding into a segment that is not a point: it
is a point or an arc, by the theorem on the curves of order `2` cited on p. 107. -/
theorem exists_isEmbedding_segment {a b : ℝ²} (hab : a ≠ b) (Y : Type) [MetricSpace Y]
    (hY : IsTreeCurve Y) (hY2 : ∀ z : Y, OrderLEENat z 2) :
    ∃ f : Y → segment ℝ a b, IsEmbedding f := by
  obtain ⟨e, -, -⟩ := exists_homeomorph_segment hab
  rcases External.Menger1925.subsingleton_or_arc_or_circle_of_orderLE_two hY.1.1
    fun z => (hY2 z).2 2 rfl with h1 | ⟨⟨g⟩⟩ | ⟨⟨g⟩⟩
  · exact ⟨fun _ => e 0, .of_subsingleton _⟩
  · exact ⟨e ∘ g, e.isEmbedding.comp g.isEmbedding⟩
  · exact absurd ⟨g.symm, g.symm.isEmbedding⟩ hY.2

end Menger1927
