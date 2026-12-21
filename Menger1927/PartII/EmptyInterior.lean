module

public import ContinuumTheory.Curve.Defs
public import DimensionTheory.Euclidean.Dimension
public import Menger1927.Introduction
public import Mathlib.Analysis.Normed.Module.Ball.Homeomorph

/-! # Part II (p. 106): curves of the plane have no interior points

Sierpiński's plane curves are the plane continua without interior points; Menger's are the
one-dimensional ones. `interior_eq_empty_of_isCurve`: a curve in `ℝⁿ`, `n ≥ 2`, has no interior
point, since a ball has dimension `n` and a curve has dimension `1`.
-/

@[expose] public section

open Set Topology

namespace Menger1927

/-- A curve in `ℝⁿ`, `n ≥ 2`, has empty interior: it would contain a ball, a homeomorphic image of
`ℝⁿ`, and the dimension of `ℝⁿ` is `n`, that of a curve with more than one point `1`. -/
theorem interior_eq_empty_of_isCurve {n : ℕ} (hn : 2 ≤ n) {K : Set (EuclideanSpace ℝ (Fin n))}
    (hK : IsCurve K) : interior K = ∅ := by
  rw [Set.eq_empty_iff_forall_notMem]
  intro c hc
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.1 (mem_interior_iff_mem_nhds.1 hc)
  have hf := (OpenPartialHomeomorph.univBall c ε).isOpenEmbedding
    (OpenPartialHomeomorph.univBall_source c ε)
  have hmem : ∀ x, OpenPartialHomeomorph.univBall c ε x ∈ K := fun x => hball <| by
    rw [← OpenPartialHomeomorph.univBall_target c hε]
    exact (OpenPartialHomeomorph.univBall c ε).map_source (by simp)
  have hg : IsEmbedding (codRestrict (OpenPartialHomeomorph.univBall c ε) K hmem) :=
    hf.isEmbedding.codRestrict K hmem
  have : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩
  have : Nontrivial K := hg.injective.nontrivial
  obtain ⟨_, _, -⟩ := id hK
  have h1 : smallInductiveDimension K = 1 := (intro_one_dim K).2 hK
  have h2 := hg.isInducing.smallInductiveDimension_le
  rw [smallInductiveDimension_euclideanSpace, h1] at h2
  have h3 : n ≤ 1 := by exact_mod_cast h2
  omega

end Menger1927
