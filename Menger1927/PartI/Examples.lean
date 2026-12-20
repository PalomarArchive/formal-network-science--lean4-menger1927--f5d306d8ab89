module

public import ContinuumTheory
public import Mathlib.Analysis.SpecialFunctions.Complex.Circle

/-! # Part I, the two examples of p. 99

Menger explains why two natural approaches to the Theorem fail.

* The spiral (`I:spiral`): a curve made of a segment and a spiral winding around the midpoint `m`
  of the segment. The point `m` is of order `2`, and the two halves of the segment are two arcs
  ending in `m`, otherwise disjoint; but once the spiral is chosen as the first arc ending in `m`,
  no second arc ending in `m` is disjoint from it except in `m`. So arcs cannot be chosen one at a
  time.
* The reduction theorem (`I:brouwer`): the property of having an `n`-leg at `p` is not inducible in
  Brouwer's sense: a decreasing sequence of regular curves, all of order `n` at `p`, can have as
  intersection a curve of order less than `n` at `p`.

The plane is `ℂ`. The spiral is the logarithmic spiral `t ↦ exp((-1 + i) t)`, `t ≥ 0`, together
with its limit point `0`, and the segment is `[-1, 1]` on the real axis, with midpoint `m = 0`;
the spiral starts at the end point `1` of the segment and crosses the segment at the points
`± exp(-kπ)`.
-/

@[expose] public section

open Set Topology

namespace Menger1927

/-- The segment `[-1, 1]` of the real axis. -/
def spiralSegment : Set ℂ :=
  (↑) '' Icc (-1 : ℝ) 1

/-- The spiral `exp((-1 + i) t)`, `t ≥ 0`, with its limit point `0`: it starts at `1` and winds
around `0`. -/
noncomputable def spiral : Set ℂ :=
  insert 0 (range fun t : Ici (0 : ℝ) => Complex.exp ((-1 + Complex.I) * ((t : ℝ) : ℂ)))

/-- Menger's curve of p. 99, made of a segment and a spiral winding around its midpoint `0`. -/
noncomputable def spiralCurve : Set ℂ :=
  spiralSegment ∪ spiral

/-- (`I:spiral`, p. 99) "Man denke eine Kurve bestehend aus einer Strecke und einer um den
Mittelpunkt `m` der Strecke sich herumwindenden Spirale. Der Punkt `m` ist von zweiter Ordnung und
tatsächlich lassen sich zwei in `m` endende, sonst fremde Teilbögen der Kurve angeben, nämlich die
beiden Streckenhälften. Hat man aber als ersten in `m` endenden Bogen die Spirale herausgegriffen,
dann enthält die Kurve keinen zweiten Bogen, welcher in `m` endet und sonst zum ersten
herausgegriffenen Bogen fremd ist." -/
theorem spiral_example :
    IsRegularCurve spiralCurve ∧
      (∀ h : (0 : ℂ) ∈ spiralCurve, HasOrder (⟨0, h⟩ : spiralCurve) 2) ∧
      IsLeg (0 : ℂ) ![(↑) '' Icc (-1 : ℝ) 0, (↑) '' Icc (0 : ℝ) 1] ∧
      IsArc spiral 1 0 ∧
      ¬ ∃ A ⊆ spiralCurve, ∃ a : ℂ, IsArc A a 0 ∧ A ∩ spiral = {0} := by
  sorry

/-- (`I:brouwer`, p. 99) "Man kann unschwer eine monoton abnehmende Folge von regulären Kurven
angeben, welche im Punkt `p` durchwegs von der Ordnung `n` sind und deren Durchschnitt zwar eine
Kurve, aber von geringerer als `n`-ter Ordnung im Punkte `p` ist." Stated for every `n ≥ 2`, in the
plane: for `n = 1` there is no such sequence, a point of order `0` of a curve being isolated. -/
theorem brouwer_example (n : ℕ) (hn : 2 ≤ n) :
    ∃ (K : ℕ → Set ℂ) (p : ℂ), Antitone K ∧ (∀ j, p ∈ K j) ∧ (∀ j, IsRegularCurve (K j)) ∧
      (∀ j (h : p ∈ K j), HasOrder (⟨p, h⟩ : K j) n) ∧ IsCurve (⋂ j, K j) ∧
      ∀ h : p ∈ ⋂ j, K j, OrderLE (⟨p, h⟩ : ↥(⋂ j, K j)) (n - 1) := by
  sorry

end Menger1927
