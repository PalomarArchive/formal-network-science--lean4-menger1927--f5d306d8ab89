module

public import DimensionTheory.ZeroDimensional.Cantor
public import Mathlib.Analysis.Real.Cardinality
public import Mathlib.NumberTheory.Real.Irrational
public import Mathlib.Topology.InductiveDimension.Functions
public import Mathlib.Topology.Instances.Irrational
public import Mathlib.Topology.GDelta.MetrizableSpace
public import Mathlib.Topology.MetricSpace.Polish
public import Mathlib.Topology.UnitInterval

/-! # Sierpiński: the irrationals of the unit interval contain every zero-dimensional space

The theorem that Menger 1927 cites on p. 105 as "einem Sierpińskischen Satz zufolge", with no
reference: the set of the irrational points of the unit interval is zero-dimensional and contains a
topological image of every separable zero-dimensional space. The theorem is attributed to
W. Sierpiński, *Sur les ensembles connexes et non connexes*, Fund. Math. 2 (1921), 81-95.

The set is zero-dimensional because the open intervals whose end points are not in it form a base
of the line. It is an uncountable Polish space, so it contains a topological image of the Cantor
space, in which every separable zero-dimensional metric space embeds: a point is sent to the
sequence that says in which members of a countable clopen base it lies
(`exists_isEmbedding_of_not_countable` of the package `DimensionTheory`).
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
being `(-1)`-dimensional. Proved through the Cantor space, which contains every separable
zero-dimensional metric space and is contained in every uncountable Polish space. -/
theorem irrationalsUnitInterval_universal :
    smallInductiveDimension irrationalsUnitInterval = 0 ∧
      ∀ (Y : Type) [MetricSpace Y] [TopologicalSpace.SeparableSpace Y],
        smallInductiveDimension Y = 0 → ∃ f : Y → irrationalsUnitInterval, IsEmbedding f := by
  have hI : (unitInterval ∩ {x | Irrational x}) = irrationalsUnitInterval := rfl
  -- The set is uncountable: the interval is, and its rational points are countably many.
  have hunc : ¬ irrationalsUnitInterval.Countable := fun h => by
    have hcov : Ioo (0 : ℝ) 1 ⊆ irrationalsUnitInterval ∪ range ((↑) : ℚ → ℝ) := fun x hx => by
      by_cases hq : x ∈ range ((↑) : ℚ → ℝ)
      · exact Or.inr hq
      · exact Or.inl ⟨Ioo_subset_Icc_self hx, hq⟩
    have := (h.union (countable_range _)).mono hcov
    rw [Cardinal.Real.Ioo_countable_iff] at this
    exact absurd this (by norm_num)
  have : Uncountable irrationalsUnitInterval := by
    rw [← not_countable_iff, countable_coe_iff]
    exact hunc
  refine ⟨?_, fun Y _ _ hY => ?_⟩
  · have hz : ZeroDimensionalSpace irrationalsUnitInterval := by
      refine Real.zeroDimensionalSpace_of_dense_compl (Rat.denseRange_cast.mono ?_)
      rintro _ ⟨q, rfl⟩ hq
      exact hq.2 ⟨q, rfl⟩
    exact_mod_cast smallInductiveDimension_eq 0 hz
      (by rw [hasSmallInductiveDimensionLT_zero_iff, not_isEmpty_iff]; infer_instance)
  · have hz : ZeroDimensionalSpace Y := smallInductiveDimension_le_iff.1 hY.le
    have : SecondCountableTopology Y := UniformSpace.secondCountable_of_separable Y
    have : PolishSpace irrationalsUnitInterval :=
      hI ▸ (isClosed_Icc.isGδ.inter IsGδ.setOfPred_irrational).polishSpace
    exact exists_isEmbedding_of_not_countable Y

end External.SierpinskiIrrationals
