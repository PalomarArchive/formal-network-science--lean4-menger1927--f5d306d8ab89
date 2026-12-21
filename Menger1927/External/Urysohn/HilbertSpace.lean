module

public import DimensionTheory.Embedding.HilbertCube

/-! # Urysohn: the Hilbert space contains every separable metric space

The theorem that Menger 1927 cites on p. 105 as "einem Urysohnschen Satz zufolge", with no
reference: the Hilbert space is separable, and every separable metric space embeds in it. It is the
theorem of P. Urysohn, *Der Hilbertsche Raum als Urbild der metrischen Räume*, Math. Ann. 92 (1924),
302-304.

The Hilbert space is `ℓ²`, the space of square-summable real sequences, Mathlib's
`lp (fun _ : ℕ => ℝ) 2`. The theorem is `exists_isEmbedding_l2` of the package `DimensionTheory`: a
separable metric space embeds in the Hilbert cube `[0, 1]^ℕ` by its distances to the points of a
dense sequence, and the Hilbert cube embeds in `ℓ²` by `x ↦ (xₙ / 2ⁿ)`.
-/

@[expose] public section

open Topology

namespace External.Urysohn

/-- **Theorem** (`II:urysohn`, p. 105; Urysohn). The Hilbert space `ℓ²` is separable, and every
separable metric space is homeomorphic to a subset of it ("ein separabler Raum, nämlich der
Hilbertsche Raum, in welchen jeder separable Raum einbettbar ist"). Proved through the Hilbert
cube. -/
theorem hilbertSpace_universal :
    TopologicalSpace.SeparableSpace (lp (fun _ : ℕ => ℝ) 2) ∧
      ∀ (Y : Type) [MetricSpace Y] [TopologicalSpace.SeparableSpace Y],
        ∃ f : Y → lp (fun _ : ℕ => ℝ) 2, IsEmbedding f :=
  ⟨lp.separableSpace_nat 2 (by norm_num), fun Y _ _ => exists_isEmbedding_l2 Y⟩

end External.Urysohn
