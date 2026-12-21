module

public import ContinuumTheory.Dendrite.Arc
public import Menger1927.PartII.Trees.UniversalTreeB

/-! # Part II (p. 108 and p. 111): subtrees of a tree curve

* `IsTreeCurve.exists_homeomorph_range`: a topological image of a tree curve in a tree curve is a
  subtree, homeomorphic to it by a map that keeps the orders of the points.
* `isTreeCurve_singleton`, `subsingleton_of_orderLEENat`: the tree curves of order at most `1` are
  the points.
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
