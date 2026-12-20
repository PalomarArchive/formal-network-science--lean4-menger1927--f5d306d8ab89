module

public import Menger1927.PartI.Setup
public import Mathlib.Topology.MetricSpace.Bounded

/-! # Part I, the Theorem (p. 98): the n-Beinsatz

"Eine reguläre Kurve enthält zu jedem Punkt `p` von `n`-ter Ordnung ein topologisches `n`-Bein mit
`p` als Scheitel, d. h. es lassen sich aus der Kurve `n` in `p` endende und sonst fremde Bögen
herausgreifen. Zu jedem Punkt von wachsender Ordnung enthält eine reguläre Kurve abzählbar viele in
ihm endende, sonst fremde Teilbögen mit gegen Null konvergierenden Durchmessern. Die Ordnung eines
Punktes `p` einer regulären Kurve ist also die größte Zahl `n` von der Eigenschaft, dass sich aus
der Kurve ein topologisches `n`-Bein mit `p` als Scheitel herausgreifen lässt."
-/

@[expose] public section

open Set Topology Filter

namespace Menger1927

variable {X : Type*} [MetricSpace X]

/-- **Theorem** (`thm:I`, p. 98), first sentence: a regular curve has an `n`-leg at every point
of order `n`. -/
theorem theorem_I_leg (hX : IsRegularCurve X) {p : X} {n : ℕ} (hp : HasOrder p n) :
    ∃ L : Fin n → Set X, IsLeg p L := by
  sorry

/-- **Theorem** (`thm:I-omega`, p. 98), second sentence: at every point of increasing order, a regular
curve has countably many arcs ending in it, otherwise disjoint, with diameters tending to `0`. -/
theorem theorem_I_omega (hX : IsRegularCurve X) {p : X} (hp : HasOrderOmega p) :
    ∃ L : ℕ → Set X, IsLeg p L ∧ Tendsto (fun i => Metric.diam (L i)) atTop (𝓝 0) := by
  sorry

/-- **Theorem** (`thm:I-order`, p. 98), third sentence: the order of a point of a regular curve is the
largest `n` such that the curve has an `n`-leg at `p`. Stated for every `m`: the curve has an
`m`-leg at `p` exactly when `p` is of order at most no number below `m` (for a point of order `n`,
exactly when `m ≤ n`; for a point of increasing order, for every `m`). -/
theorem theorem_I_order (hX : IsRegularCurve X) (p : X) (m : ℕ) :
    (∃ L : Fin m → Set X, IsLeg p L) ↔ ∀ k < m, ¬ OrderLE p k := by
  sorry

end Menger1927
