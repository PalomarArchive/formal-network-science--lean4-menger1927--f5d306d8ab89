module

public import Mathlib.NumberTheory.Real.Irrational
public import Mathlib.Topology.InductiveDimension.Functions
public import Mathlib.Topology.MetricSpace.Basic
public import Mathlib.Topology.UnitInterval

/-! # Sierpiński: the irrationals of the unit interval contain every zero-dimensional space

The theorem that Menger 1927 cites on p. 105 as "einem Sierpińskischen Satz zufolge", with no
reference: the set of the irrational points of the unit interval is zero-dimensional and contains a
topological image of every separable zero-dimensional space.
-/

@[expose] public section

open Set Topology

namespace External.SierpinskiIrrationals

/-- The irrational points of the unit interval `[0, 1]`. -/
def irrationalsUnitInterval : Set ℝ :=
  {x | x ∈ unitInterval ∧ Irrational x}

/-- **Theorem** (`II:sierpinski-irr`, p. 105; Sierpiński). The set of the irrational points of
the unit interval is zero-dimensional, and every separable zero-dimensional metric space is
homeomorphic to a subset of it. Zero-dimensional is small inductive dimension `0`, the empty space
being `(-1)`-dimensional. -/
theorem irrationalsUnitInterval_universal :
    smallInductiveDimension irrationalsUnitInterval = 0 ∧
      ∀ (Y : Type) [MetricSpace Y] [TopologicalSpace.SeparableSpace Y],
        smallInductiveDimension Y = 0 → ∃ f : Y → irrationalsUnitInterval, IsEmbedding f := by
  sorry

end External.SierpinskiIrrationals
