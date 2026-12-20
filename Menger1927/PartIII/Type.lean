module

public import Menger1927.PartIII.Defs
public import Menger1927.External.Menger1924.Covering

/-! # Part III (pp. 114-115): the points of genus `≧ α` at a point of type `(α, n)`

"Es sei `α` eine isolierte Zahl der ersten oder zweiten Zahlenklasse. Ist `p` ein Punkt von einem
Typus `(α, n)` in der Kurve `K`, dann ist der Punkt `p` von einem Typus `≧ (1, n)` für die Menge
aller Punkte von `K`, deren Geschlecht `≧ α` ist."

## Readings

* "`p` ist von einem Typus `≧ (1, n)` für die Menge `G`" is read as the paper itself spells out its
  negation on p. 114: "dass die Menge aller Punkte von einem Geschlecht `≧ α` in `p` von einem Typus
  `< (1, n)` sei, d. h. ..., dass beliebig kleine Umgebungen von `p` existieren, deren Begrenzungen
  weniger als `n` Punkte enthalten, in denen `K` ein Geschlecht `≧ α` besitzt." So the conclusion
  is that `p` does not have arbitrarily small open neighbourhoods whose frontiers contain fewer
  than `n` points of `G`.
* The points of genus `≧ α` include those that are not semiregular (genus `⊤`). The proof needs
  them in `G`: it gives each point of the boundary outside `G` a small neighbourhood whose boundary
  has an empty derived set of order `α - 1`, which a point that is not semiregular lacks.
* In the remark of p. 115, "die Menge aller Punkte von einem Typus `≧ (α, 2)`" is read as the
  points of genus `> α` (whose types, when they have one, exceed `(α, 2)`; those of limit genus, and
  those that are not semiregular, are of higher genus than `α`) together with the points of type
  `(α, m)`, `m ≥ 2`. It is a subset of the points of genus `≧ α`: the remark strengthens the
  Theorem.

## The proof (pp. 114-115)

The paper derives a contradiction from a neighbourhood `U ⋐ Z(p)` whose boundary `B(U)` has,
outside a set `A` of at most `n - 1` points, only points of genus `< α`. It assigns to each
`q ∈ B(U) - A` a neighbourhood `U(q)` "so dass die `α`-te Ableitung der Begrenzung von `U(q)` leer
ist", selects `U₁, U₂, …` by the covering theorem (`External.Menger1924.exists_countable_cover`),
and shows `B^α(V) ⊆ A` for `V = U + ΣUₙ`. The contradiction needs the `(α - 1)`-th derived sets:
the hypothesis on `Z(p)` bounds `B^(α-1)` from below, and an `α`-th derived set with fewer than
`n` points contradicts nothing (a point of genus `α` has arbitrarily small neighbourhoods with
`B^α = ∅`). With `α - 1` throughout, which the hypothesis allows (a point of genus `< α` has genus
`≦ α - 1`, `α` being isolated), the argument goes through.

## References

* K. Menger, *Zur allgemeinen Kurventheorie*, Fund. Math. 10 (1927), 96-115, pp. 114-115.
-/

@[expose] public section

open Set Topology Ordinal

universe u

namespace Menger1927

variable {X : Type u} [MetricSpace X]

/-- **Theorem** (`thm:III-type`, p. 114) Let `α` be an isolated ordinal of the first or second
number class. If `p` is a point of type `(α, n)` of the curve, then `p` is of type `≧ (1, n)` for
the set of the points of genus `≧ α`: it does not have arbitrarily small open neighbourhoods whose
frontiers contain fewer than `n` points of genus `≧ α`. -/
theorem theorem_III_type (hX : IsCurve X) {α : Ordinal.{u}} (hiso : ∃ β : Ordinal.{u}, α = β + 1)
    (hα : α < ω₁) {p : X} {n : ℕ} (hp : HasType p α n) :
    ¬ ∀ U ∈ 𝓝 p, ∃ V, IsOpen V ∧ p ∈ V ∧ V ⊆ U ∧
      (frontier V ∩ {q : X | (α : WithTop Ordinal.{u}) ≤ genus q}).encard < n := by
  sorry

/-- (`III:remark-type2`, p. 115) "Es sei noch erwähnt, dass man mit Hilfe derselben Methode zeigen
kann, dass in einem Punkt vom Typus `(α, n)` nicht nur die Menge aller Punkte von einem Geschlecht
`≧ α`, sondern sogar die Menge aller Punkte von einem Typus `≧ (α, 2)` einen Typus `≧ (1, n)`
besitzt." At a point `p` of type `(α, n)`, `α` isolated below `ω₁`, there are no arbitrarily small
open neighbourhoods whose frontiers contain fewer than `n` points that are of genus `> α` or of
type `(α, m)` with `m ≥ 2`. The paper gives no proof. -/
theorem theorem_III_remark_type2 (hX : IsCurve X) {α : Ordinal.{u}}
    (hiso : ∃ β : Ordinal.{u}, α = β + 1) (hα : α < ω₁) {p : X} {n : ℕ} (hp : HasType p α n) :
    ¬ ∀ U ∈ 𝓝 p, ∃ V, IsOpen V ∧ p ∈ V ∧ V ⊆ U ∧
      (frontier V ∩ {q : X | (α : WithTop Ordinal.{u}) < genus q ∨
        ∃ m : ℕ∞, 2 ≤ m ∧ HasType q α m}).encard < n := by
  sorry

end Menger1927
