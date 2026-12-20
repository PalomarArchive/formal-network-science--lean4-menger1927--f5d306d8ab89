module

public import ContinuumTheory

/-! # Menger 1925: finite decompositions of a regular curve into small continua

K. Menger, *Grundzüge einer Theorie der Kurven*, Math. Ann. 95 (1925), 277-306, p. 300, as Menger
1927 uses it (pp. 102 and 108): every regular curve is, for every `ε > 0`, the union of finitely
many continua of diameter less than `ε`, any two of which have a finite intersection.
-/

@[expose] public section

open Set

namespace External.Menger1925

/-- (Menger 1925, *Kurven*, p. 300) Every regular curve is, for every `ε > 0`, the union of
finitely many continua of diameter less than `ε`, any two of which have a finite intersection
("dass jede reguläre Kurve in endlich viele beliebig kleine Kontinua zerfällt, die zu je zweien
endliche Durchschnitte haben", Menger 1927, p. 108). -/
theorem exists_finite_decomposition {X : Type*} [MetricSpace X] (hX : IsRegularCurve X) {ε : ℝ}
    (hε : 0 < ε) :
    ∃ (m : ℕ) (C : Fin m → Set X), (∀ i, IsCompact (C i) ∧ IsConnected (C i) ∧
      Metric.diam (C i) < ε) ∧ (⋃ i, C i) = univ ∧ ∀ i j, i ≠ j → (C i ∩ C j).Finite := by
  sorry

end External.Menger1925
