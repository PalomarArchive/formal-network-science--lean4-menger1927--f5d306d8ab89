module

public import ContinuumTheory

/-! # Menger 1925: finite decompositions of a regular curve into small continua

K. Menger, *Grundzüge einer Theorie der Kurven*, Math. Ann. 95 (1925), 277-306, § 7, p. 300.

* Satz XX: "Damit das kompakte Kontinuum `K` eine reguläre Kurve sei, ist notwendig und
  hinreichend, daß `K` für jedes `ε > 0` Summe von endlich vielen Kontinua `< ε` sei, die zu je
  zweien höchstens endliche Durchschnitte haben." Menger 1927 uses its first half (pp. 102 and
  108), `exists_finite_decomposition`.
* Satz XXI: "Jede reguläre Kurve ist (so wie jede ihrer Teilkurven) zusammenhängend im kleinen".
  Menger 1927 uses it without citing it, on p. 100 and in applying Satz γ in the proof of Satz β,
  `locallyConnectedSpace_of_isRegularCurve`.
-/

@[expose] public section

open Set

namespace External.Menger1925

/-- (Menger 1925, *Kurven*, Satz XX, p. 300, first half) Every regular curve is, for every `ε > 0`, the union of
finitely many continua of diameter less than `ε`, any two of which have a finite intersection
("dass jede reguläre Kurve in endlich viele beliebig kleine Kontinua zerfällt, die zu je zweien
endliche Durchschnitte haben", Menger 1927, p. 108). -/
theorem exists_finite_decomposition {X : Type*} [MetricSpace X] (hX : IsRegularCurve X) {ε : ℝ}
    (hε : 0 < ε) :
    ∃ (m : ℕ) (C : Fin m → Set X), (∀ i, IsCompact (C i) ∧ IsConnected (C i) ∧
      Metric.diam (C i) < ε) ∧ (⋃ i, C i) = univ ∧ ∀ i j, i ≠ j → (C i ∩ C j).Finite := by
  sorry

/-- (Menger 1925, *Kurven*, Satz XXI, p. 300) Every regular curve is locally connected. -/
theorem locallyConnectedSpace_of_isRegularCurve {X : Type*} [MetricSpace X]
    (hX : IsRegularCurve X) : LocallyConnectedSpace X :=
  hX.locallyConnectedSpace

end External.Menger1925
