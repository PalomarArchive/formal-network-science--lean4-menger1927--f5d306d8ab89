module

public import Menger1927.PartII.Defs
public import Menger1927.PartII.Trees.UniversalEmbedding

/-! # Part II (pp. 109-111): the trees `B_n` as systems of arcs

* `IsTreeSystem.isTarget`: the segments `S_{i₁ … i_k}` and the triangles `D_{i₁ … i_k}` of the
  construction of `B_n` form a system of arcs in the sense of `IsTarget`. The segment chosen at the
  start, which comes with no triangle, gets a compact neighbourhood that contains the triangles of
  the first step (`treeSet`).
* `IsTreeSystem.exists_isEmbedding`: every tree curve of order `n` embeds in `B_n`.
* `IsTreeSystem.nonempty_homeomorph`: a tree curve whose branch points are all of order `n` and dense
  is homeomorphic to `B_n`.
-/

@[expose] public section

open Set Topology

local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)

/-- In a real topological vector space, a nondegenerate segment is an arc. -/
theorem isArc_segment {E : Type*} [AddCommGroup E] [Module ℝ E] [TopologicalSpace E]
    [IsTopologicalAddGroup E] [ContinuousSMul ℝ E] [T2Space E] {a b : E} (hab : a ≠ b) :
    IsArc (segment ℝ a b) a b := by
  let γ : Path a b := ⟨⟨fun t => AffineMap.lineMap a b (t : ℝ), by
    simp only [AffineMap.lineMap_apply_module]
    fun_prop⟩, by simp, by simp⟩
  have hγ : Function.Injective γ := fun s t hst =>
    Subtype.ext (AffineMap.lineMap_injective ℝ hab hst)
  convert γ.isArc_range hγ
  rw [segment_eq_image_lineMap]
  ext z
  exact ⟨fun ⟨t, ht, h⟩ => ⟨⟨t, ht⟩, h⟩, fun ⟨t, h⟩ => ⟨t, t.2, h⟩⟩

namespace Menger1927

variable {n : ℕ∞} {x y : List ℕ → ℝ²} {Δ : List ℕ → Set ℝ²} {T T' : List ℕ → Set ℝ²}
  {t' : List ℕ → ℝ²}

/-- The sets attached to the segments of the construction of `B_n`: the triangles, and for the
segment chosen at the start the points at distance at most `1` from it. -/
noncomputable def treeSet (x y : List ℕ → ℝ²) (Δ : List ℕ → Set ℝ²) (w : List ℕ) : Set ℝ² :=
  if w = [] then Metric.cthickening 1 (segment ℝ (x []) (y [])) else Δ w

theorem treeSet_nil : treeSet x y Δ [] = Metric.cthickening 1 (segment ℝ (x []) (y [])) :=
  ite_eq_left rfl

theorem treeSet_cons (k : ℕ) (w : List ℕ) : treeSet x y Δ (k :: w) = Δ (k :: w) :=
  ite_eq_right (List.cons_ne_nil k w)

namespace IsTreeSystem

variable (h : IsTreeSystem n x y Δ T T' t')

include h

theorem ne (w : List ℕ) : x w ≠ y w := by
  cases w with
  | nil => exact h.ne_nil
  | cons k w => exact ((h.isMSet w).ne k).symm

theorem left_mem_triangle (k : ℕ) (w : List ℕ) : x (k :: w) ∈ Δ (k :: w) := by
  obtain ⟨u, v, -, hΔ⟩ := (h.isMSet w).isTriangle k
  rw [hΔ]
  exact subset_convexHull ℝ _ (mem_insert _ _)

theorem isCompact_triangle (k : ℕ) (w : List ℕ) : IsCompact (Δ (k :: w)) := by
  obtain ⟨u, v, -, hΔ⟩ := (h.isMSet w).isTriangle k
  rw [hΔ]
  exact (toFinite _).isCompact_convexHull ℝ

theorem segment_subset_triangle (k : ℕ) (w : List ℕ) :
    segment ℝ (x (k :: w)) (y (k :: w)) ⊆ Δ (k :: w) := by
  intro z hz
  by_cases hzx : z = x (k :: w)
  · exact hzx ▸ h.left_mem_triangle k w
  · exact interior_subset ((h.isMSet w).diff_subset_interior k ⟨hz, hzx⟩)

theorem left_mem_parent (k : ℕ) (w : List ℕ) : x (k :: w) ∈ segment ℝ (x w) (y w) :=
  openSegment_subset_segment ℝ _ _ ((h.isMSet w).subset_openSegment ((h.isMSet w).mem_T k))

theorem isArcSystem : IsArcSystem (treeSet x y Δ) (fun w => segment ℝ (x w) (y w)) x := by
  have hinter : ∀ k w, Δ (k :: w) ∩ segment ℝ (x w) (y w) ⊆ {x (k :: w)} := fun k w =>
    ((h.isMSet w).inter_segment k).subset
  refine ⟨fun w => ?_, fun w => ?_, fun k w => ?_, fun k w => ?_, fun k l w hkl => ?_,
    fun k w hx => ?_, fun w ε hε => ?_, fun u z hz z' hz' => ?_⟩
  · cases w with
    | nil =>
      rw [treeSet_nil]
      exact (isArc_segment h.ne_nil).isCompact.cthickening
    | cons k w =>
      rw [treeSet_cons]
      exact h.isCompact_triangle k w
  · cases w with
    | nil =>
      rw [treeSet_nil]
      exact Metric.self_subset_cthickening _
    | cons k w =>
      rw [treeSet_cons]
      exact h.segment_subset_triangle k w
  · rw [treeSet_cons]
    cases w with
    | nil =>
      rw [treeSet_nil]
      intro z hz
      refine Metric.mem_cthickening_of_dist_le z _ _ _ (h.left_mem_parent k []) ?_
      refine (Metric.dist_le_diam_of_mem (h.isCompact_triangle k []).isBounded hz
        (h.left_mem_triangle k [])).trans (((h.isMSet []).diam_lt k).le.trans ?_)
      rw [div_le_one (by positivity)]
      linarith [(Nat.cast_nonneg k : (0 : ℝ) ≤ k)]
    | cons l w =>
      rw [treeSet_cons]
      have := (h.isMSet (l :: w)).subset k
      rwa [ite_eq_right (List.cons_ne_nil l w)] at this
  · rw [treeSet_cons]
    exact hinter k w
  · rw [treeSet_cons, treeSet_cons]
    rintro z ⟨hz, hz'⟩
    rcases lt_or_gt_of_ne hkl with hlt | hlt
    · have hzl : z = x (l :: w) := (h.isMSet w).inter_subset l k hlt ⟨hz', hz⟩
      exact hinter k w ⟨hz, hzl ▸ h.left_mem_parent l w⟩
    · exact (h.isMSet w).inter_subset k l hlt ⟨hz, hz'⟩
  · rw [treeSet_cons] at hx
    have hxk : x w = x (k :: w) := hinter k w ⟨hx, left_mem_segment ℝ _ _⟩
    have := (h.isMSet w).subset_openSegment ((h.isMSet w).mem_T k)
    rw [← hxk, left_mem_openSegment_iff] at this
    exact h.ne w this
  · obtain ⟨N, hN⟩ := exists_nat_one_div_lt hε
    refine (finite_lt_nat N).subset fun k hk => ?_
    by_contra hkN
    have hk' : ε ≤ Metric.diam (Δ (k :: w)) := by
      have : ε ≤ Metric.diam (treeSet x y Δ (k :: w)) := hk
      rwa [treeSet_cons] at this
    have h₁ : (1 : ℝ) / (k + 1) ≤ 1 / (N + 1) :=
      one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.succ_le_succ (not_lt.1 hkN))
    linarith [(h.isMSet w).diam_lt k]
  · refine dist_le_zero.1 (le_of_forall_pos_lt_add fun ε hε => ?_)
    obtain ⟨K, hK⟩ := h.diam_lt_of_length ε hε
    have hlen : ∀ k, (branchAddress u k).length = k := fun k => by
      induction k with
      | zero => rfl
      | succ k ih => rw [branchAddress, List.length_cons, ih]
    have hz₁ := mem_iInter.1 hz (K + 1)
    have hz₂ := mem_iInter.1 hz' (K + 1)
    rw [branchAddress, treeSet_cons] at hz₁ hz₂
    rw [zero_add]
    refine (Metric.dist_le_diam_of_mem (h.isCompact_triangle _ _).isBounded hz₁ hz₂).trans_lt
      (hK _ (List.cons_ne_nil _ _) ?_)
    rw [List.length_cons, hlen]
    exact Nat.le_succ K

/-- The segments and triangles of the construction of `B_n` form a system of arcs. -/
theorem isTarget : IsTarget (treeSet x y Δ) (fun w => segment ℝ (x w) (y w)) x y := by
  refine ⟨h.isArcSystem, fun w _ => isArc_segment (h.ne w), fun k w _ => ?_⟩
  have hk := (h.isMSet w).subset_openSegment ((h.isMSet w).mem_T k)
  refine ⟨h.left_mem_parent k w, fun hx => ?_, fun hx => ?_⟩
  · have hk' : x (k :: w) ∈ openSegment ℝ (x w) (y w) := hk
    rw [hx, left_mem_openSegment_iff] at hk'
    exact h.ne w hk'
  · have hk' : x (k :: w) ∈ openSegment ℝ (x w) (y w) := hk
    rw [hx, right_mem_openSegment_iff] at hk'
    exact h.ne w hk'

theorem nonempty_treeSet (w : List ℕ) : (treeSet x y Δ w).Nonempty :=
  ⟨x w, h.isArcSystem.arc_subset w (left_mem_segment ℝ _ _)⟩

/-- At each point of `T w`, the number of triangles of the next step is `n - 2`. -/
theorem targetNumber_add_two {w : List ℕ} {z : ℝ²} (hz : z ∈ T w) :
    targetNumber (treeSet x y Δ) x w z + 2 = n := by
  have hT := h.isMSet w
  rw [← hT.encard_add_two]
  congr 1
  have hinj : InjOn (fun k => t' (k :: w))
      {k ∈ usedNumbers (treeSet x y Δ) w | x (k :: w) = z} := by
    intro k hk l hl hkl
    exact (hT.existsUnique z hz (t' (k :: w)) (hT.mem_T' k)).unique ⟨hk.2, rfl⟩ ⟨hl.2, hkl.symm⟩
  rw [targetNumber, attachedNumber, ← hinj.encard_image]
  congr 1
  ext v
  constructor
  · rintro ⟨k, -, rfl⟩
    exact hT.mem_T' k
  · intro hv
    obtain ⟨k, ⟨hk, hkv⟩, -⟩ := hT.existsUnique z hz v hv
    exact ⟨k, ⟨h.nonempty_treeSet _, hk⟩, hkv⟩

/-- The segments of the construction lie in `B_n`; for the segment chosen at the start, because the
points at which the segments of the first step are attached are dense in it. -/
theorem segment_subset_treeB (hn : 3 ≤ n) (w : List ℕ) :
    segment ℝ (x w) (y w) ⊆ treeB x y := by
  have hcons : ∀ k w, segment ℝ (x (k :: w)) (y (k :: w)) ⊆ treeG x y := fun k w z hz =>
    mem_iUnion.2 ⟨w.length, mem_iUnion₂.2 ⟨k :: w, List.length_cons, hz⟩⟩
  cases w with
  | cons k w => exact (hcons k w).trans subset_closure
  | nil =>
    have hT := h.isMSet []
    refine hT.segment_subset_closure.trans (closure_mono fun z hz => ?_)
    have hT' : (T' []).Nonempty := by
      rw [← encard_pos, pos_iff_ne_zero]
      intro h0
      have := hT.encard_add_two
      rw [h0, zero_add] at this
      exact absurd (this ▸ hn) (by norm_num)
    obtain ⟨v, hv⟩ := hT'
    obtain ⟨k, ⟨hk, -⟩, -⟩ := hT.existsUnique z hz v hv
    exact hcons k [] (hk ▸ left_mem_segment ℝ _ _)

/-- The embedding of pp. 109-110: every tree curve of order `n` embeds in `B_n`. If its branch points
are all of order `n` and dense, the embedding is onto. -/
theorem exists_isEmbedding (hn : 3 ≤ n) {Y : Type*} [MetricSpace Y] (hY : IsTreeCurve Y)
    [Nontrivial Y] (hYn : ∀ z : Y, cutNumber z ≤ n) {full : Prop}
    (hfull : full → Dense {z : Y | 3 ≤ cutNumber z} ∧ ∀ z : Y, 3 ≤ cutNumber z → cutNumber z = n) :
    ∃ f : Y → ℝ², IsEmbedding f ∧ range f ⊆ treeB x y ∧ (full → range f = treeB x y) := by
  obtain ⟨f, hf, hfc, hfs⟩ := h.isTarget.exists_isEmbedding hY (h.nonempty_treeSet [])
    (fun w _ z _ => (h.isMSet w).segment_subset_closure.trans (closure_mono fun u hu =>
      ⟨openSegment_subset_segment ℝ _ _ ((h.isMSet w).subset_openSegment hu),
        (h.targetNumber_add_two hu).symm ▸ hYn z⟩))
    (full := full) fun hfu => ⟨(hfull hfu).1, fun w _ z hz k _ =>
      (h.targetNumber_add_two ((h.isMSet w).mem_T k)).trans ((hfull hfu).2 z hz).symm⟩
  have hsub : range f ⊆ treeB x y := by
    rintro _ ⟨z, rfl⟩
    exact closure_minimal (iUnion₂_subset fun w _ => h.segment_subset_treeB hn w) isClosed_closure
      (hfc z)
  refine ⟨f, hf, hsub, fun hfu => hsub.antisymm ?_⟩
  have := hY.1.1.1
  refine closure_minimal ?_ (isCompact_range hf.continuous).isClosed
  refine iUnion_subset fun k => iUnion₂_subset fun w _ => hfs hfu w (h.nonempty_treeSet w)

/-- (`II:trees-unique`, pp. 110-111, for `B_n`.) A tree curve whose branch points are all of order `n`
and dense is homeomorphic to `B_n`. -/
theorem nonempty_homeomorph (hn : 3 ≤ n) {Y : Type*} [MetricSpace Y] (hY : IsTreeCurve Y)
    (hYn : ∀ z : Y, 3 ≤ cutNumber z → cutNumber z = n) (hYd : Dense {z : Y | 3 ≤ cutNumber z}) :
    Nonempty (Y ≃ₜ treeB x y) := by
  have := hY.1.1.2.1
  obtain ⟨z, hz⟩ := hYd.nonempty
  have : Nontrivial Y := by
    obtain ⟨_, v, hv, -⟩ := one_le_encard_iff_nonempty.1 ((by norm_num : (1 : ℕ∞) ≤ 3).trans hz)
    exact ⟨v, z, hv⟩
  have hle : ∀ z : Y, cutNumber z ≤ n := fun z => by
    by_cases hz : 3 ≤ cutNumber z
    · exact (hYn z hz).le
    · exact (not_le.1 hz).le.trans hn
  obtain ⟨f, hf, -, hfs⟩ := h.exists_isEmbedding hn hY hle (full := True) fun _ => ⟨hYd, hYn⟩
  exact ⟨hf.toHomeomorph.trans (Homeomorph.setCongr (hfs trivial))⟩

end IsTreeSystem

end Menger1927
