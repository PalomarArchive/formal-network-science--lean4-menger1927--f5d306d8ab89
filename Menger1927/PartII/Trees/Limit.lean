module

public import Menger1927.PartII.Defs
public import ContinuumTheory.Dendrite.LimitOrder
public import Mathlib.Data.Set.Finite.List

/-! # Part II (p. 109): the tree `B_n` is a tree of arcs

For every choice of the construction of pp. 108-109, the segments `S_w` with the traces of the
triangles `D_w` on `B_n` are a tree of arcs (`IsArcTree`, `ContinuumTheory.Dendrite.Limit`), which
fills `B_n`: `IsTreeSystem.exists_isArcTree`. The conditions that the paper leaves out are used
here: the triangle `D_k` meets the segment it is attached to only in its vertex, and the triangles of
the `k`-th step shrink as `k` grows (`IsTreeSystem.finite_le_diam`).

* `IsTreeSystem.isCompact_treeB`: `B_n` is compact.
* `IsTreeSystem.hasOrderENat`: the points of the sets `T w` are of order `n` in `B_n`, since
  `n - 2` triangles of the next step have their vertex there; every branch point is one of them
  (`IsTreeSystem.exists_mem_T`).
-/

@[expose] public section

open Set Topology unitInterval

local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)

namespace Menger1927

namespace IsTreeSystem

variable {n : ℕ∞} {x y : List ℕ → ℝ²} {Δ : List ℕ → Set ℝ²} {T T' : List ℕ → Set ℝ²}
  {t' : List ℕ → ℝ²} (h : IsTreeSystem n x y Δ T T' t')
include h

/-- The segments are not points. -/
theorem ne (w : List ℕ) : x w ≠ y w := by
  rcases w with - | ⟨k, w⟩
  · exact h.ne_nil
  · exact ((h.isMSet w).ne k).symm

/-- The triangles are compact. -/
theorem isCompact_Δ (k : ℕ) (w : List ℕ) : IsCompact (Δ (k :: w)) := by
  obtain ⟨y', z, -, heq⟩ := (h.isMSet w).isTriangle k
  rw [heq]
  exact (toFinite _).isCompact_convexHull ℝ

theorem x_mem_Δ (k : ℕ) (w : List ℕ) : x (k :: w) ∈ Δ (k :: w) := by
  obtain ⟨y', z, -, heq⟩ := (h.isMSet w).isTriangle k
  rw [heq]
  exact subset_convexHull ℝ _ (mem_insert _ _)

theorem segment_subset_Δ (k : ℕ) (w : List ℕ) :
    segment ℝ (x (k :: w)) (y (k :: w)) ⊆ Δ (k :: w) := by
  intro z hz
  by_cases hzx : z = x (k :: w)
  · rw [hzx]
    exact h.x_mem_Δ k w
  · exact interior_subset ((h.isMSet w).diff_subset_interior k ⟨hz, hzx⟩)

theorem Δ_subset (k m : ℕ) (w : List ℕ) : Δ (k :: m :: w) ⊆ Δ (m :: w) := by
  have h1 := (h.isMSet (m :: w)).subset k
  rwa [ite_eq_right (List.cons_ne_nil m w)] at h1

/-- The triangle `D_{k :: w}` is attached to an inner point of the segment `S_w`. -/
theorem x_mem_openSegment (k : ℕ) (w : List ℕ) :
    x (k :: w) ∈ openSegment ℝ (x w) (y w) :=
  (h.isMSet w).subset_openSegment ((h.isMSet w).mem_T k)

/-- Two triangles attached to the same segment meet at most in a common vertex. -/
theorem Δ_inter_Δ {k m : ℕ} (hkm : k ≠ m) (w : List ℕ) :
    Δ (k :: w) ∩ Δ (m :: w) ⊆ {x (k :: w)} := by
  rcases lt_or_gt_of_ne hkm with hlt | hlt
  · rintro z ⟨hz, hz'⟩
    have h1 : z = x (m :: w) := (h.isMSet w).inter_subset m k hlt ⟨hz', hz⟩
    have h2 : x (m :: w) ∈ Δ (k :: w) ∩ segment ℝ (x w) (y w) :=
      ⟨h1 ▸ hz, openSegment_subset_segment _ _ _ (h.x_mem_openSegment m w)⟩
    rw [(h.isMSet w).inter_segment k] at h2
    exact h1.trans h2
  · exact (h.isMSet w).inter_subset k m hlt

/-- Every point of `T w` is the vertex of a triangle. -/
theorem exists_eq_x (hn : 3 ≤ n) {w : List ℕ} {z : ℝ²} (hz : z ∈ T w) : ∃ k, x (k :: w) = z := by
  have hT' : (T' w).Nonempty := by
    refine ne_empty_iff_nonempty.mp fun h0 => ?_
    have h1 := (h.isMSet w).encard_add_two
    rw [h0, encard_empty, zero_add] at h1
    rw [← h1] at hn
    exact absurd hn (by norm_num)
  obtain ⟨z', hz'⟩ := hT'
  obtain ⟨k, hk, -⟩ := (h.isMSet w).existsUnique z hz z' hz'
  exact ⟨k, hk.1⟩

/-- The segment of every address, the empty one included, lies in `B_n`. -/
theorem segment_subset_treeB (hn : 3 ≤ n) (w : List ℕ) :
    segment ℝ (x w) (y w) ⊆ treeB x y := by
  have hcons : ∀ k w, segment ℝ (x (k :: w)) (y (k :: w)) ⊆ treeG x y := fun k w z hz =>
    mem_iUnion.mpr ⟨w.length, mem_iUnion₂.mpr ⟨k :: w, by rw [List.length_cons], hz⟩⟩
  rcases w with - | ⟨k, w⟩
  · refine (h.isMSet []).segment_subset_closure.trans (closure_mono fun z hz => ?_)
    obtain ⟨k, rfl⟩ := h.exists_eq_x hn hz
    exact hcons k [] (left_mem_segment ℝ _ _)
  · exact (hcons k w).trans subset_closure

/-- The triangles of the later steps lie in those of the first step. -/
theorem Δ_subset_singleton (k : ℕ) (w : List ℕ) : ∃ m, Δ (k :: w) ⊆ Δ [m] := by
  induction w generalizing k with
  | nil => exact ⟨k, Subset.rfl⟩
  | cons j w ih =>
    obtain ⟨m, hm⟩ := ih j
    exact ⟨m, (h.Δ_subset k j w).trans hm⟩

/-- `B_n` is compact: the triangles of the first step have diameters less than `1`, and meet the
first segment. -/
theorem isCompact_treeB : IsCompact (treeB x y) := by
  have hS : IsCompact (segment ℝ (x []) (y [])) := by
    rw [segment_eq_image_lineMap]
    exact isCompact_Icc.image AffineMap.lineMap_continuous
  refine Metric.isCompact_of_isClosed_isBounded isClosed_closure
    ((hS.isBounded.cthickening (δ := 1)).subset
      (closure_minimal ?_ Metric.isClosed_cthickening))
  intro z hz
  obtain ⟨l, hz⟩ := mem_iUnion.mp hz
  obtain ⟨w, hw, hz⟩ := mem_iUnion₂.mp hz
  rcases w with - | ⟨k, w⟩
  · exact absurd hw (by simp)
  · obtain ⟨m, hm⟩ := h.Δ_subset_singleton k w
    refine Metric.mem_cthickening_of_dist_le z (x [m]) _ _
      (openSegment_subset_segment _ _ _ (h.x_mem_openSegment m [])) ?_
    refine (Metric.dist_le_diam_of_mem (h.isCompact_Δ m []).isBounded
      (hm (h.segment_subset_Δ k w hz)) (h.x_mem_Δ m [])).trans
        (((h.isMSet []).diam_lt m).le.trans ?_)
    rw [div_le_one (by positivity)]
    linarith [(Nat.cast_nonneg m : (0 : ℝ) ≤ m)]

/-- For every `ε > 0`, only finitely many triangles have diameter at least `ε`: their addresses have
bounded length, since the triangles of the `k`-th step shrink as `k` grows, and bounded entries by
condition 1). -/
theorem finite_le_diam {ε : ℝ} (hε : 0 < ε) :
    {w | w ≠ [] ∧ ε ≤ Metric.diam (Δ w)}.Finite := by
  obtain ⟨K, hK⟩ := h.diam_lt_of_length ε hε
  obtain ⟨M, hM⟩ := exists_nat_one_div_lt hε
  refine ((List.finite_length_lt (Fin M) K).image (List.map Fin.val)).subset ?_
  rintro w ⟨hw, hd⟩
  have hlen : w.length < K := by
    by_contra hlt
    exact not_lt.mpr hd (hK w hw (not_lt.mp hlt))
  -- The entries of the address are less than `M`.
  have hent : ∀ w : List ℕ, w ≠ [] → ε ≤ Metric.diam (Δ w) → ∀ k ∈ w, k < M := by
    intro w
    induction w with
    | nil => exact fun hw => absurd rfl hw
    | cons k w ih =>
      intro _ hd j hj
      rcases List.mem_cons.mp hj with rfl | hj
      · by_contra hjM
        have h1 := (h.isMSet w).diam_lt j
        have h2 : (1 : ℝ) / (j + 1) ≤ 1 / (M + 1) :=
          one_div_le_one_div_of_le (by positivity)
            (by exact_mod_cast Nat.succ_le_succ (not_lt.mp hjM))
        linarith
      · rcases w with - | ⟨m, w⟩
        · exact absurd hj List.not_mem_nil
        · exact ih (List.cons_ne_nil m w)
            (hd.trans (Metric.diam_mono (h.Δ_subset k m w) (h.isCompact_Δ m w).isBounded)) j hj
  refine ⟨w.pmap Fin.mk (hent w hw hd), ?_, ?_⟩
  · rw [mem_ofPred_eq, List.length_pmap]
    exact hlen
  · rw [List.map_pmap, List.pmap_eq_map, List.map_id']

/-- For every choice of the construction, the segments `S_w`, parametrized from `x w` to `y w`, are a
tree of arcs that fills `B_n`, with the traces of the triangles `D_w`. -/
theorem exists_isArcTree (hn : 3 ≤ n) :
    ∃ (γ : List ℕ → I → treeB x y) (τ : List ℕ → I) (D : List ℕ → Set (treeB x y)),
      IsArcTree γ τ D ∧ ∀ w s, (γ w s : ℝ²) = AffineMap.lineMap (x w) (y w) (s : ℝ) := by
  have hmem : ∀ w (s : I), AffineMap.lineMap (x w) (y w) (s : ℝ) ∈ segment ℝ (x w) (y w) :=
    fun w s => by
      rw [segment_eq_image_lineMap]
      exact mem_image_of_mem _ s.2
  let γ : List ℕ → I → treeB x y := fun w s =>
    ⟨AffineMap.lineMap (x w) (y w) (s : ℝ), h.segment_subset_treeB hn w (hmem w s)⟩
  have hτ : ∀ w : List ℕ, ∃ s : I, ∀ k v, w = k :: v → 0 < s ∧ s < 1 ∧
      x w = AffineMap.lineMap (x v) (y v) (s : ℝ) := by
    rintro (- | ⟨k, v⟩)
    · exact ⟨0, fun k v hkv => absurd hkv.symm (List.cons_ne_nil k v)⟩
    · have h1 := h.x_mem_openSegment k v
      rw [openSegment_eq_image_lineMap] at h1
      obtain ⟨s, hs, hsx⟩ := h1
      refine ⟨⟨s, hs.1.le, hs.2.le⟩, fun j u hju => ?_⟩
      obtain ⟨-, rfl⟩ := List.cons.inj hju
      exact ⟨hs.1, hs.2, hsx.symm⟩
  choose τ hτ using hτ
  have hrange : ∀ w z, z ∈ range (γ w) → (z : ℝ²) ∈ segment ℝ (x w) (y w) := by
    rintro w _ ⟨s, rfl⟩
    exact hmem w s
  have hγ0 : ∀ w, (γ w 0 : ℝ²) = x w := fun w => AffineMap.lineMap_apply_zero _ _
  let D : List ℕ → Set (treeB x y) := fun w => if w = [] then univ else Subtype.val ⁻¹' Δ w
  have hD : ∀ k w, D (k :: w) = Subtype.val ⁻¹' Δ (k :: w) := fun k w =>
    ite_eq_right (List.cons_ne_nil k w)
  have hD0 : D [] = univ := ite_eq_left rfl
  refine ⟨γ, τ, D, ?_, fun w s => rfl⟩
  exact {
    continuous := fun w =>
      (AffineMap.lineMap_continuous.comp continuous_subtypeVal).subtype_mk _
    injective := fun w s s' hs =>
      Subtype.ext (AffineMap.lineMap_injective ℝ (h.ne w) (congrArg Subtype.val hs))
    apply_zero := fun k w =>
      Subtype.ext ((hγ0 (k :: w)).trans (hτ (k :: w) k w rfl).2.2)
    pos := fun k w => (hτ (k :: w) k w rfl).1
    lt_one := fun k w => (hτ (k :: w) k w rfl).2.1
    isClosed := by
      rintro (- | ⟨k, w⟩)
      · rw [hD0]
        exact isClosed_univ
      · rw [hD]
        exact (h.isCompact_Δ k w).isClosed.preimage continuous_subtypeVal
    range_subset := by
      rintro (- | ⟨k, w⟩)
      · rw [hD0]
        exact subset_univ _
      · rw [hD]
        exact fun z hz => h.segment_subset_Δ k w (hrange _ z hz)
    subset := by
      rintro k (- | ⟨m, w⟩)
      · rw [hD0]
        exact subset_univ _
      · rw [hD, hD]
        exact preimage_mono (h.Δ_subset k m w)
    inter_range := by
      rintro k w z ⟨hz, hzr⟩
      rw [hD] at hz
      have h1 : (z : ℝ²) ∈ Δ (k :: w) ∩ segment ℝ (x w) (y w) := ⟨hz, hrange w z hzr⟩
      rw [(h.isMSet w).inter_segment k] at h1
      exact Subtype.ext (h1.trans (hγ0 (k :: w)).symm)
    inter := by
      rintro k m w hkm z ⟨hz, hz'⟩
      rw [hD] at hz hz'
      have h1 : (z : ℝ²) = x (k :: w) := h.Δ_inter_Δ hkm w ⟨hz, hz'⟩
      exact Subtype.ext (h1.trans (hγ0 (k :: w)).symm)
    null := fun ε hε => by
      refine ((h.finite_le_diam hε).insert []).subset fun w hw => ?_
      rcases w with - | ⟨k, w⟩
      · exact mem_insert _ _
      · refine Or.inr ⟨List.cons_ne_nil k w, ?_⟩
        rw [mem_ofPred_eq, hD, ← isometry_subtypeVal.diam_image] at hw
        exact hw.trans (Metric.diam_mono (image_preimage_subset _ _)
          (h.isCompact_Δ k w).isBounded)
    dense := by
      rw [Subtype.dense_iff]
      refine closure_mono fun z hz => ?_
      obtain ⟨l, hz⟩ := mem_iUnion.mp hz
      obtain ⟨w, -, hz⟩ := mem_iUnion₂.mp hz
      rw [segment_eq_image_lineMap] at hz
      obtain ⟨s, hs, rfl⟩ := hz
      exact ⟨γ w ⟨s, hs⟩, mem_iUnion.mpr ⟨w, mem_range_self _⟩, rfl⟩ }

/-- The triangles attached to `S_w` at a given point of `T w` are as many as the points of `T' w`. -/
theorem encard_eq (k : ℕ) (w : List ℕ) :
    {m : ℕ | x (m :: w) = x (k :: w)}.encard = (T' w).encard := by
  have h1 : BijOn (fun m : ℕ => t' (m :: w)) {m : ℕ | x (m :: w) = x (k :: w)} (T' w) := by
    have hu := (h.isMSet w).existsUnique (x (k :: w)) ((h.isMSet w).mem_T k)
    refine ⟨fun m _ => (h.isMSet w).mem_T' m, fun m hm m' hm' hmm => ?_, fun z hz => ?_⟩
    · exact (hu _ ((h.isMSet w).mem_T' m)).unique ⟨hm, rfl⟩ ⟨hm', hmm.symm⟩
    · obtain ⟨m, hm, -⟩ := hu z hz
      exact ⟨m, hm.1, hm.2⟩
  rw [← h1.image_eq, h1.injOn.encard_image]

/-- The points of `T w` are of order `n` in `B_n`: they are inner points of the segment `S_w`, to
which `n - 2` segments of the next step are attached there. -/
theorem hasOrderENat (hn : 3 ≤ n) (k : ℕ) (w : List ℕ) (hz : x (k :: w) ∈ treeB x y) :
    HasOrderENat (⟨x (k :: w), hz⟩ : treeB x y) n := by
  have : CompactSpace (treeB x y) := isCompact_iff_compactSpace.mp h.isCompact_treeB
  obtain ⟨γ, τ, D, hA, hγ⟩ := h.exists_isArcTree hn
  have hx : ∀ m, (γ w (τ (m :: w)) : ℝ²) = x (m :: w) := fun m => by
    rw [← hA.apply_zero, hγ]
    exact AffineMap.lineMap_apply_zero _ _
  have h1 := hA.hasOrderENat_apply (w := w) (hA.pos k w) (hA.lt_one k w)
  have h2 : {m | τ (m :: w) = τ (k :: w)} = {m : ℕ | x (m :: w) = x (k :: w)} := by
    ext m
    simp only [mem_ofPred_eq]
    rw [← hx m, ← hx k]
    exact ⟨fun hm => by rw [hm], fun hm => hA.injective w (Subtype.ext hm)⟩
  rw [h2, h.encard_eq k w, (h.isMSet w).encard_add_two] at h1
  have h3 : (⟨x (k :: w), hz⟩ : treeB x y) = γ w (τ (k :: w)) := Subtype.ext (hx k).symm
  rwa [h3]

/-- A branch point of `B_n` is a point of one of the sets `T w`, the vertex of a triangle. -/
theorem exists_mem_T (hn : 3 ≤ n) {z : treeB x y} (hz : IsBranchPoint z) :
    ∃ k w, (z : ℝ²) = x (k :: w) := by
  have : CompactSpace (treeB x y) := isCompact_iff_compactSpace.mp h.isCompact_treeB
  obtain ⟨γ, τ, D, hA, hγ⟩ := h.exists_isArcTree hn
  obtain ⟨k, w, rfl⟩ := hA.exists_of_isBranchPoint hz
  refine ⟨k, w, ?_⟩
  rw [← hA.apply_zero, hγ]
  exact AffineMap.lineMap_apply_zero _ _

end IsTreeSystem

/-- A point of order `n ≥ 3`, `n ∈ ℕ ∪ {ω}`, is a branch point. -/
theorem HasOrderENat.isBranchPoint {X : Type*} [TopologicalSpace X] {z : X} {n : ℕ∞} (hn : 3 ≤ n)
    (hz : HasOrderENat z n) : IsBranchPoint z := by
  rcases eq_or_ne n ⊤ with rfl | hfin
  · exact (hz.1 rfl).2 2
  · obtain ⟨m, rfl⟩ := ENat.ne_top_iff_exists.mp hfin
    refine (hz.2 m rfl).2 2 ?_
    have : 3 ≤ m := by exact_mod_cast hn
    omega

end Menger1927
