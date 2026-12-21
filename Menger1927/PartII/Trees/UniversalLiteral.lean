module

public import ContinuumTheory.Dendrite.RareOrders
public import Menger1927.PartII.Trees.UniversalCharacterization

/-! # Part II (p. 108 and p. 111): dense orders that are not dense on arcs

`exists_dense_not_isEmbedding`: in a tree curve whose branch points are of order `ω` and dense, for
example in `B_ω`, there is a subtree in which the points of prescribed orders are dense, and in
which every arc contains an arc on which all points are of order at most `3`. So it contains no
topological image of a tree curve in which the points of order greater than `3` are dense on every
arc. This refutes the two characterizations as printed, which ask only for dense points of certain
orders. -/

@[expose] public section

open Set Topology

namespace Menger1927

/-- In a tree curve whose branch points are of order `ω` and dense there is, for every sequence `H`
of orders at least `3`, a subtree `P` whose points are of order at most `3` or of an order `H j`,
in which the points of an order `H j` with `j ≥ J` are dense for every `J`, and which contains no
topological image of a tree curve in which the points of order greater than `3` are dense on every
arc. -/
theorem exists_dense_not_isEmbedding {Y : Type*} [MetricSpace Y] (hY : IsTreeCurve Y) [Nontrivial Y]
    (hd : Dense {y : Y | IsBranchPoint y}) (hω : ∀ y : Y, IsBranchPoint y → HasOrderENat y ⊤)
    {H : ℕ → ℕ∞} (hH : ∀ j, 3 ≤ H j) :
    ∃ P : Set Y, IsTreeCurve P ∧ (∀ z : P, cutNumber z ≤ 3 ∨ ∃ j, cutNumber z = H j) ∧
      (∀ J, Dense {z : P | ∃ j ≥ J, cutNumber z = H j}) ∧
      ∀ (B : Type) [MetricSpace B], IsTreeCurve B → Nontrivial B →
        DenseOnArcs {z : B | 3 < cutNumber z} → ¬ ∃ f : B → P, IsEmbedding f := by
  have := hY.isDendrite
  simp only [isBranchPoint_iff_three_le_cutNumber, hasOrderENat_iff_cutNumber_eq] at hd hω
  obtain ⟨P, hPc, hPconn, -, hP, hPr, hPd⟩ := exists_isDendrite_cutNumber_rare hd hω hH
  have hPt := hY.subtype hPc hPconn
  refine ⟨P, hPt, hP, hPd, fun B _ hB _ hBd ⟨f, hf⟩ => ?_⟩
  have := hPt.isDendrite
  have := hB.isDendrite
  obtain ⟨a, b, hab⟩ := exists_pair_ne B
  obtain ⟨u, hu, v, hv, huv, h3⟩ := hPr (f a) (f b) (hf.injective.ne hab)
  rw [← hf.image_cutInterval] at hu hv
  obtain ⟨a', -, rfl⟩ := hu
  obtain ⟨b', -, rfl⟩ := hv
  obtain ⟨x, hx, hx3⟩ := hBd a' b' fun h => huv (congrArg f h)
  exact absurd ((hf.cutNumber_le x).trans (h3 _ (hf.mem_cutInterval_iff.2 hx))) (not_le.2 hx3)

end Menger1927
