module

public import ContinuumTheory
public import Mathlib.Analysis.SpecialFunctions.Complex.Circle
public import Menger1927.PartI.Examples.Brouwer
public import Menger1927.PartI.Examples.Spiral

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
      ¬ ∃ A ⊆ spiralCurve, ∃ a : ℂ, IsArc A a 0 ∧ A ∩ spiral = {0} :=
  ⟨isRegularCurve_spiralCurve, hasOrder_spiralCurve_zero, isLeg_spiralSegment_halves, isArc_spiral,
    not_exists_isArc_inter_spiral_eq⟩

/-- (`I:brouwer`, p. 99) "Man kann unschwer eine monoton abnehmende Folge von regulären Kurven
angeben, welche im Punkt `p` durchwegs von der Ordnung `n` sind und deren Durchschnitt zwar eine
Kurve, aber von geringerer als `n`-ter Ordnung im Punkte `p` ist." Stated for every `n ≥ 2`, in the
plane. For `n = 1` the intersection would have order `0` at `p`, which makes `p` an isolated point:
for Menger, whose curves have more than one point, there is no such sequence, while `IsCurve`, which
admits the one-point space, would accept segments shrinking to `p`. The
sequence used, `brouwerCurve n`, has `p = 0`, and its `j`-th curve is the star of `n - 1` fixed
segments from `0` of distinct slopes and of the segment `[0, 1 / (j + 1)]` of the real axis, which
shrinks to `0`, so that the intersection is the star of the fixed segments. -/
theorem brouwer_example (n : ℕ) (hn : 2 ≤ n) :
    ∃ (K : ℕ → Set ℂ) (p : ℂ), Antitone K ∧ (∀ j, p ∈ K j) ∧ (∀ j, IsRegularCurve (K j)) ∧
      (∀ j (h : p ∈ K j), HasOrder (⟨p, h⟩ : K j) n) ∧ IsCurve (⋂ j, K j) ∧
      ∀ h : p ∈ ⋂ j, K j, OrderLE (⟨p, h⟩ : ↥(⋂ j, K j)) (n - 1) :=
  ⟨brouwerCurve n, 0, antitone_brouwerCurve n, zero_mem_brouwerCurve n,
    isRegularCurve_brouwerCurve hn, hasOrder_brouwerCurve hn, isCurve_iInter_brouwerCurve hn,
    orderLE_iInter_brouwerCurve hn⟩

end Menger1927
