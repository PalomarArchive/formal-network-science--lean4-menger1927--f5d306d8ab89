module

public import Mathlib.Topology.MetricSpace.Basic
public import Mathlib.Data.Set.Countable

/-! # Menger 1924: a covering theorem (Überdeckungssatz)

K. Menger, *Einige Überdeckungssätze der Punktmengenlehre*, Sitzungsberichte der Akademie der
Wissenschaften in Wien 133 (1924), p. 423; also *Über die Dimension von Punktmengen II*,
Monatshefte für Mathematik und Physik 34 (1924), p. 142, and *Grundzüge einer Theorie der Kurven*,
Math. Ann. 95 (1925), p. 288. Menger 1927 uses it on p. 114 (footnote 3), "einem vielfach
verwendbaren Überdeckungssatz zufolge": to each point `q` of `B(U) - A`, where `B(U)` is the
boundary of an open set of a curve and `A` a finite subset, a neighbourhood `U(q)` is assigned, and
countably many `U(q)` are selected, `U₁, U₂, …`, such that

1) `B(U) - A ⊆ ⋃ Uₙ`, and
2) every neighbourhood of `A` contains almost all `Uₙ`.

## Readings

* The form stated is the one the paper uses: `B(U)` is a compact set `F` (a closed subset of a
  compact curve), `A` is finite, and the selected sets are those of a countable set `s ⊆ F - A` of
  points; "almost all" means all but finitely many, so a finite selection is allowed (and needed
  when `A = ∅`, where the empty set is a neighbourhood of `A`).
* Condition 2) cannot hold for arbitrary `U(q)` (all equal to the whole space, say). The paper
  chooses the `U(q)` among arbitrarily small neighbourhoods of `q`, so it may take them small near
  `A`. The smallness assumed here is that `U(q)` lies within the distance from `q` to each point of
  `A`: `U(q) ⊆ ball q (dist q a)` for every `a ∈ A`, which for nonempty `A` says
  `U(q) ⊆ ball q (infDist q A)` and for empty `A` says nothing.
-/

@[expose] public section

open Set

namespace External.Menger1924

/-- (`III:covering`, p. 114, footnote 3) In a metric space, let `F` be compact and `A` finite, and
assign to each point `q` of `F - A` an open set `U q` containing `q` and contained, for each
`a ∈ A`, in the ball about `q` of radius `dist q a`. Then there is a countable set `s ⊆ F - A`
such that 1) the sets `U q`, `q ∈ s`, cover `F - A`, and 2) every open set containing `A` contains
`U q` for all but finitely many `q ∈ s`. -/
theorem exists_countable_cover {X : Type*} [MetricSpace X] {F A : Set X} (hF : IsCompact F)
    (hA : A.Finite) (U : X → Set X) (hU : ∀ q ∈ F \ A, IsOpen (U q) ∧ q ∈ U q)
    (hsmall : ∀ q ∈ F \ A, ∀ a ∈ A, U q ⊆ Metric.ball q (dist q a)) :
    ∃ s : Set X, s.Countable ∧ s ⊆ F \ A ∧ F \ A ⊆ ⋃ q ∈ s, U q ∧
      ∀ W : Set X, IsOpen W → A ⊆ W → {q ∈ s | ¬ U q ⊆ W}.Finite := by
  sorry

end External.Menger1924
