module

public import Mathlib.Analysis.InnerProductSpace.PiL2

/-! # Sierpiński 1916: a plane curve that contains every plane curve

W. Sierpiński, *Sur une courbe cantorienne qui contient une image biunivoque et continue de toute
courbe donnée*, C. R. Acad. Sci. Paris 162 (1916), 629-632, as Menger 1927 cites it on p. 106: the
curve now called the Sierpiński carpet contains a homeomorphic image of every plane curve. A plane
curve, in Sierpiński's (Cantor's) sense, is a plane continuum without interior points.

The carpet is built from the unit square `[0, 1]²` by dividing it into `9` subsquares of side
`1 / 3`, removing the open innermost one (with lower corner `(1/3, 1/3)`), and repeating this in
every remaining square: what is left at each step is the union of the remaining closed squares.
-/

@[expose] public section

open Set Topology

namespace External.Sierpinski1916

/-- The digits `d ∈ {0, 1, 2}²` of the subsquares kept at each step: all but `(1, 1)`. -/
def keptDigits : Finset (Fin 2 → Fin 3) :=
  Finset.univ.filter fun d => d ≠ fun _ => 1

/-- The coordinate `i` of the lower corner of the square with address `w` in the `n`-th ternary
subdivision of the unit square: `∑_{k < n} w k i / 3^(k+1)`. -/
noncomputable def corner {n : ℕ} (w : Fin n → Fin 2 → Fin 3) (i : Fin 2) : ℝ :=
  ∑ k : Fin n, ((w k i : ℕ) : ℝ) / 3 ^ ((k : ℕ) + 1)

/-- The closed square of side `3⁻ⁿ` with address `w`. -/
def square {n : ℕ} (w : Fin n → Fin 2 → Fin 3) : Set (EuclideanSpace ℝ (Fin 2)) :=
  {x | ∀ i, corner w i ≤ x i ∧ x i ≤ corner w i + (3 ^ n : ℝ)⁻¹}

/-- The squares kept at the `n`-th step. -/
def squares (n : ℕ) : Set (Set (EuclideanSpace ℝ (Fin 2))) :=
  {C | ∃ w : Fin n → Fin 2 → Fin 3, (∀ k, w k ∈ keptDigits) ∧ C = square w}

/-- Sierpiński's curve: the intersection over `n ≥ 1` of the unions of the squares kept at the
`n`-th step. -/
def carpet : Set (EuclideanSpace ℝ (Fin 2)) :=
  ⋂ n : ℕ, ⋃₀ squares (n + 1)

/-- **Theorem** (`II:sierpinski1916`, p. 106; Sierpiński 1916). The carpet is a plane continuum
without interior points, and every plane continuum without interior points (every plane curve) is
homeomorphic to a subset of it. A continuum is a compact connected set. -/
theorem carpet_universal :
    (IsCompact carpet ∧ IsConnected carpet ∧ interior carpet = ∅) ∧
      ∀ K : Set (EuclideanSpace ℝ (Fin 2)), IsCompact K → IsConnected K → interior K = ∅ →
        ∃ f : K → carpet, IsEmbedding f := by
  sorry

end External.Sierpinski1916
