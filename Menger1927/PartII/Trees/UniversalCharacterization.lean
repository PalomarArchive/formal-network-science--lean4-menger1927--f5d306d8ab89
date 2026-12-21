module

public import ContinuumTheory.Dendrite.Arc
public import ContinuumTheory.Dendrite.DenseOnArcs
public import Menger1927.PartII.Trees.UniversalTreeB

/-! # Part II (p. 108 and p. 111): subtrees of a tree curve

* `IsTreeCurve.exists_homeomorph_range`: a topological image of a tree curve in a tree curve is a
  subtree, homeomorphic to it by a map that keeps the orders of the points.
* `isTreeCurve_singleton`, `subsingleton_of_orderLEENat`: the tree curves of order at most `1` are
  the points.
* `IsTreeCurve.nontrivial_of_dense`, `IsTreeCurve.denseOnArcs_of_dense`: consequences of the
  density of the points of one order.
* `exists_isEmbedding_of_isArc`: a space that embeds in an arc, for example a tree curve of order at
  most `2`, embeds in every tree curve with more than one point.
-/

@[expose] public section

open Set Topology

namespace Menger1927

/-- A topological image of a tree curve is a tree curve, and the orders are kept. -/
theorem IsTreeCurve.exists_homeomorph_range {X Y : Type*} [MetricSpace X] [MetricSpace Y]
    (hX : IsTreeCurve X) {f : X → Y} (hf : IsEmbedding f) :
    IsTreeCurve (range f) ∧ ∃ e : X ≃ₜ range f, ∀ (x : X) (n : ℕ∞),
      (HasOrderENat (e x) n ↔ HasOrderENat x n) ∧ (OrderLEENat (e x) n ↔ OrderLEENat x n) ∧
        (IsBranchPoint (e x) ↔ IsBranchPoint x) := by
  have := hX.isDendrite
  have := hf.toHomeomorph.isDendrite
  refine ⟨IsDendrite.isTreeCurve _, hf.toHomeomorph, fun x n => ?_⟩
  simp only [hasOrderENat_iff_cutNumber_eq, orderLEENat_iff_cutNumber_le,
    isBranchPoint_iff_three_le_cutNumber, ← hf.toHomeomorph.cutNumber_eq, and_self]

/-- A point is a tree curve, of order `0`. -/
theorem isTreeCurve_singleton {X : Type*} [MetricSpace X] (p : X) :
    IsTreeCurve ({p} : Set X) ∧ ∀ (z : ({p} : Set X)) (n : ℕ∞), OrderLEENat z n := by
  have hd : IsDendrite ({p} : Set X) := by
    have : CompactSpace ({p} : Set X) := isCompact_iff_compactSpace.1 isCompact_singleton
    have : ConnectedSpace ({p} : Set X) := isConnected_iff_connectedSpace.1 isConnected_singleton
    refine ⟨fun ⟨f, hf⟩ => ?_⟩
    have h1 : (1 : Circle) = -1 := hf.injective (Subsingleton.elim _ _)
    have := congrArg (fun z : Circle => (z : ℂ).re) h1
    norm_num at this
  refine ⟨IsDendrite.isTreeCurve _, fun z n => orderLEENat_iff_cutNumber_le.2 ?_⟩
  have h0 : complComponents z = ∅ := eq_empty_of_forall_notMem fun C ⟨w, hw, _⟩ =>
    hw (Subsingleton.elim w z)
  rw [cutNumber, h0, encard_empty]
  exact zero_le

/-- A tree curve of order at most `1` has only one point. -/
theorem subsingleton_of_orderLEENat {Y : Type*} [MetricSpace Y] (hY : IsTreeCurve Y) {n : ℕ∞}
    (hn : n ≤ 1) (hYn : ∀ y : Y, OrderLEENat y n) : Subsingleton Y := by
  have := hY.isDendrite
  exact subsingleton_of_cutNumber_le_one fun y =>
    (orderLEENat_iff_cutNumber_le.1 (hYn y)).trans hn

/-- A tree curve with a dense set of points of one order `n ≥ 1` has more than one point. -/
theorem IsTreeCurve.nontrivial_of_dense {X : Type*} [MetricSpace X] (hX : IsTreeCurve X) {n : ℕ∞}
    (hn : 1 ≤ n) (hd : Dense {z : X | HasOrderENat z n}) : Nontrivial X := by
  have := hX.isDendrite
  obtain ⟨z, hz⟩ := hd.nonempty
  obtain ⟨_, v, hv, -⟩ := one_le_encard_iff_nonempty.1 (hn.trans_eq
    (hasOrderENat_iff_cutNumber_eq.1 hz).symm : 1 ≤ cutNumber z)
  exact ⟨v, z, hv⟩

/-- In a tree curve whose branch points are all of order `n ≥ 2` and whose points of order `n` are
dense, the points of order `n` are dense on every arc: for `n ≥ 3` they are the branch points
(`denseOnArcs_three_le_cutNumber`), and for `n = 2` all inner points of the arcs. -/
theorem IsTreeCurve.denseOnArcs_of_dense {X : Type*} [MetricSpace X] (hX : IsTreeCurve X) {n : ℕ∞}
    (hn : 2 ≤ n) (hXn : ∀ z : X, IsBranchPoint z → HasOrderENat z n)
    (hd : Dense {z : X | HasOrderENat z n}) : DenseOnArcs {z : X | HasOrderENat z n} := by
  have := hX.isDendrite
  simp only [isBranchPoint_iff_three_le_cutNumber, hasOrderENat_iff_cutNumber_eq] at hXn hd ⊢
  rcases hn.eq_or_lt with rfl | hn
  · intro a b hab
    obtain ⟨x, hx, hxa, hxb⟩ := exists_mem_cutInterval_ne hab
    refine ⟨x, hx, le_antisymm (not_lt.1 fun h => ?_) (two_le_cutNumber hx hxa.symm hxb.symm)⟩
    have h3 : 3 ≤ cutNumber x := by
      rw [← two_add_one_eq_three]
      exact Order.add_one_le_of_lt h
    exact h.ne' (hXn x h3)
  · have hn3 : 3 ≤ n := by
      rw [← two_add_one_eq_three]
      exact Order.add_one_le_of_lt hn
    have h3 : {z : X | cutNumber z = n} ⊆ {z | 3 ≤ cutNumber z} := fun z hz =>
      hn3.trans_eq (show cutNumber z = n from hz).symm
    exact (denseOnArcs_three_le_cutNumber (hd.mono h3)).mono hXn

/-- A tree curve with more than one point contains an arc, and so a topological image of every space
that embeds in an arc. -/
theorem exists_isEmbedding_of_isArc {X Y Z : Type*} [MetricSpace X] [MetricSpace Y]
    [TopologicalSpace Z] (hY : IsTreeCurve Y) [Nontrivial Y] {A : Set X} {a b : X}
      (hA : IsArc A a b)
    (hZ : ∃ f : Z → A, IsEmbedding f) : ∃ f : Z → Y, IsEmbedding f := by
  have := hY.isDendrite
  obtain ⟨u, v, huv⟩ := exists_pair_ne Y
  obtain ⟨e⟩ := hA.nonempty_homeomorph (isArc_cutInterval huv)
  obtain ⟨f, hf⟩ := hZ
  exact ⟨_, IsEmbedding.subtypeVal.comp (e.isEmbedding.comp hf)⟩

end Menger1927
