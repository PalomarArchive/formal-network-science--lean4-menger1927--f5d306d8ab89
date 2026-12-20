module

public import Mathlib.Analysis.Normed.Lp.lpSpace

/-! # Urysohn: the Hilbert space contains every separable metric space

The theorem that Menger 1927 cites on p. 105 as "einem Urysohnschen Satz zufolge", with no
reference: the Hilbert space is separable, and every separable metric space embeds in it.

The Hilbert space is `ℓ²`, the space of square-summable real sequences, Mathlib's
`lp (fun _ : ℕ => ℝ) 2`.
-/

@[expose] public section

open Topology

namespace External.Urysohn

/-- **Theorem** (`II:urysohn`, p. 105; Urysohn). The Hilbert space `ℓ²` is separable, and every
separable metric space is homeomorphic to a subset of it ("ein separabler Raum, nämlich der
Hilbertsche Raum, in welchen jeder separable Raum einbettbar ist"). -/
theorem hilbertSpace_universal :
    TopologicalSpace.SeparableSpace (lp (fun _ : ℕ => ℝ) 2) ∧
      ∀ (Y : Type) [MetricSpace Y] [TopologicalSpace.SeparableSpace Y],
        ∃ f : Y → lp (fun _ : ℕ => ℝ) 2, IsEmbedding f := by
  sorry

end External.Urysohn
