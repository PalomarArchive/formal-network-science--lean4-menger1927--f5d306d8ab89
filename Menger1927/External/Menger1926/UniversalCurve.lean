module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Topology.InductiveDimension.Functions

/-! # Menger 1926: the universal curve contains every compact one-dimensional space

K. Menger, *Allgemeine Räume und Cartesische Räume*, erste Mitteilung, Proc. Akad. Amsterdam 29
(1926), p. 476, and zweite Mitteilung, ibid. (June 1926), as Menger 1927 cites them on p. 106
(footnote 1): every compact one-dimensional space is homeomorphic to a subset of the universal
curve of `ℝ³` (now called the Menger sponge).

The universal curve is built from the unit cube `[0, 1]³` by dividing it into `27` subcubes of side
`1 / 3`, keeping those that meet an edge of the cube, and repeating this in every kept cube. A
subcube, with lower corner `d / 3` for `d ∈ {0, 1, 2}³`, meets an edge of the cube when at most one
coordinate of `d` is `1`.
-/

@[expose] public section

open Set Topology

namespace External.Menger1926

/-- The digits `d ∈ {0, 1, 2}³` of the subcubes that meet an edge of the cube: those with at most
one coordinate equal to `1`. -/
def edgeDigits : Finset (Fin 3 → Fin 3) :=
  Finset.univ.filter fun d => (Finset.univ.filter fun i => d i = 1).card ≤ 1

/-- The coordinate `i` of the lower corner of the cube with address `w` in the `n`-th ternary
subdivision of the unit cube: `∑_{k < n} w k i / 3^(k+1)`. -/
noncomputable def corner {n : ℕ} (w : Fin n → Fin 3 → Fin 3) (i : Fin 3) : ℝ :=
  ∑ k : Fin n, ((w k i : ℕ) : ℝ) / 3 ^ ((k : ℕ) + 1)

/-- The closed cube of side `3⁻ⁿ` with address `w`. -/
def cube {n : ℕ} (w : Fin n → Fin 3 → Fin 3) : Set (EuclideanSpace ℝ (Fin 3)) :=
  {x | ∀ i, corner w i ≤ x i ∧ x i ≤ corner w i + (3 ^ n : ℝ)⁻¹}

/-- The cubes kept at the `n`-th step. -/
def cubes (n : ℕ) : Set (Set (EuclideanSpace ℝ (Fin 3))) :=
  {C | ∃ w : Fin n → Fin 3 → Fin 3, (∀ k, w k ∈ edgeDigits) ∧ C = cube w}

/-- The universal curve: the intersection over `n ≥ 1` of the unions of the cubes kept at the
`n`-th step. -/
def universalCurve : Set (EuclideanSpace ℝ (Fin 3)) :=
  ⋂ n : ℕ, ⋃₀ cubes (n + 1)

/-- **Theorem** (`II:menger1926`, p. 106; Menger 1926). Every compact one-dimensional metric space
is homeomorphic to a subset of the universal curve. One-dimensional is small inductive dimension
`1`. -/
theorem exists_isEmbedding_universalCurve (Y : Type) [MetricSpace Y] [CompactSpace Y]
    (hY : smallInductiveDimension Y = 1) : ∃ f : Y → universalCurve, IsEmbedding f := by
  sorry

end External.Menger1926
