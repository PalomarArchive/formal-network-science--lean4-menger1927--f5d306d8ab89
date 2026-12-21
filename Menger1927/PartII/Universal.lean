module

public import DimensionTheory.Euclidean.Dimension
public import Mathlib.SetTheory.Cardinal.Finite
public import Mathlib.Topology.InductiveDimension.Functions
public import Mathlib.Topology.Instances.Nat
public import Mathlib.Topology.MetricSpace.Basic

/-! # Part II (p. 105): classes without a universal member

A member of a class of spaces is universal (*topologisch umfassendst*) when it contains a
topological image of every member of the class. The finite sets have no universal member, and
neither have the finite-dimensional spaces. The classes of p. 105 that have one are those of
`External.SierpinskiIrrationals` (the separable zero-dimensional spaces) and `External.Urysohn`
(the separable spaces).

* `finite_not_universal` (`II:finite`).
* `finiteDimensional_not_universal` (`II:finite-dim`).

Spaces are metric spaces, as in the paper, and a topological image of `Y` in `X` is a topological
embedding `Y → X`.
-/

@[expose] public section

open Topology

namespace Menger1927

/-- (`II:finite`, p. 105) "Unter den endlichen Mengen beispielsweise existiert sicherlich keine
umfassendste": no finite metric space contains a topological image of every finite metric space. A
space with one point more has no image in it. -/
theorem finite_not_universal :
    ¬ ∃ (X : Type) (_ : MetricSpace X), Finite X ∧
      ∀ (Y : Type) [MetricSpace Y], Finite Y → ∃ f : Y → X, IsEmbedding f := by
  rintro ⟨X, _, hX, h⟩
  obtain ⟨f, hf⟩ := h (Set.Iio (Nat.card X + 1)) inferInstance
  have hle := Nat.card_le_card_of_injective f hf.injective
  have hcard : Nat.card (Set.Iio (Nat.card X + 1)) = Nat.card X + 1 := by simp
  omega

/-- (`II:finite-dim`, p. 105) "Ebensowenig gibt es einen endlichdimensionalen Raum, welcher alle
endlichdimensionalen Räume topologisch enthalten würde": for every metric space of finite (small
inductive) dimension there is a finite-dimensional space, which can be taken compact, with no
topological image in it. Among all metric spaces the claim already follows from cardinality, a large
discrete space having no image in the given one; Menger's spaces are separable, and a compact space
answers his claim. The paper gives no argument; here the space is the cube `[0, 1]^(d+1)`, whose
dimension `d + 1` is, by the monotonicity of the dimension, not that of a subspace of a space of
dimension at most `d`. -/
theorem finiteDimensional_not_universal (X : Type) [MetricSpace X] {d : ℕ}
    (hX : smallInductiveDimension X ≤ d) :
    ∃ (Y : Type) (_ : MetricSpace Y), CompactSpace Y ∧ (∃ e : ℕ, smallInductiveDimension Y ≤ e) ∧
      ¬ ∃ f : Y → X, IsEmbedding f := by
  refine ⟨Fin (d + 1) → unitInterval, inferInstance, inferInstance,
    ⟨d + 1, (smallInductiveDimension_cube (d + 1)).le⟩, fun ⟨f, hf⟩ => ?_⟩
  have h := hf.isInducing.smallInductiveDimension_le.trans hX
  rw [smallInductiveDimension_cube] at h
  exact absurd (by exact_mod_cast h : d + 1 ≤ d) (Nat.not_succ_le_self d)

end Menger1927
