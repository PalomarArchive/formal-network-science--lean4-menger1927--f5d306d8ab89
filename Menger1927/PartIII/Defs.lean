module

public import ContinuumTheory.Curve.Defs
public import ContinuumTheory.Order.Genus
public import ContinuumTheory.Continuum.Defs
public import Mathlib.Topology.CantorBendixson
public import Mathlib.SetTheory.Cardinal.Aleph
public import Mathlib.Order.ConditionallyCompleteLattice.WithTop
public import Mathlib.Order.Prod.Lex.Basic
public import Mathlib.Topology.MetricSpace.Bounded

/-! # Part III (pp. 111-112): derived sets, semiregular points, genus and type

"Es liege in einem separabeln vollständigen Raum eine Menge `M` vor. `M¹` bezeichne die erste
Ableitung, d. h. die Menge aller Häufungspunkte von `M`, und für jede Ordinalzahl `α` der ersten und
zweiten Zahlenklasse bezeichne `M^α` die `α`-te Ableitung von `M`, d. h., falls `α` eine isolierte
Zahl ist, die erste Ableitung von `M^(α-1)`, falls `α` eine Grenzzahl ist, das Produkt aller Mengen
`M^β` (`β < α`)."

A point `p` of a curve is *semiregular* (halbregulär) when it has arbitrarily small neighbourhoods
with countable boundaries; a semiregular point that is not regular has *order `ℵ₀`*. It has
*genus at most `α`* when it has arbitrarily small neighbourhoods whose boundaries have empty `α`-th
derived sets, and *genus `α`* when `α` is least. When the genus `α` is isolated (a successor), the
point is of *type `(α, n)`* when `n` is least such that it has arbitrarily small neighbourhoods
whose boundaries have `(α - 1)`-th derived sets of `n` points, and of *type `(α, ω)`* when there
is no such `n`. Types are ordered lexicographically.

## Readings

* A neighbourhood (Umgebung) of a point is an open set containing it, its boundary (Begrenzung) is
  its frontier, and "arbitrarily small neighbourhoods with property `P`" means that every
  neighbourhood of the point contains an open neighbourhood with `P`, as in the package's
  `OrderLE` and `IsRegularPoint`.
* Ordinals start at `0`, with `M^0 = M`. Menger counts from `1` (`M¹` is the first derived set),
  and every set he derives is closed, so the convention at `0` and at limits changes nothing: see
  `transfiniteDerivedSet`.
* Menger defines the genus for semiregular points only. Here `genus x : WithTop Ordinal` is the
  least `α` with `GenusLE x α`, and `⊤` when there is none. In a compact metric space this happens
  exactly at the points that are not semiregular (`genus_eq_top_iff`), so "a point of genus `> α`"
  (the theorem of p. 113) includes the points that are not semiregular, which is what the system of
  p. 113 requires: its points of non-contraction are exactly the points without arbitrarily small
  neighbourhoods whose boundaries have empty `α`-th derived sets (`coe_lt_genus_iff`).
* "deren Begrenzungen ... `n` Punkte enthalten", with `n` least: the least `n` for which there are
  arbitrarily small neighbourhoods with at most `n` points in the derived boundary is also the least
  `n` for which there are arbitrarily small neighbourhoods with exactly `n` such points
  (`hasType_iff_exact`). The index `ω` of the type `(α, ω)` is `⊤ : ℕ∞`.
* The paper's types are the pairs `(α, n)` with `α` isolated in the first or second number class
  (`1 ≤ α < ω₁`, a successor) and `1 ≤ n ≤ ω`, ordered lexicographically: `Ordinal ×ₗ ℕ∞`.

## General notions

The general notions are in the package `ContinuumTheory`: `transfiniteDerivedSet`, `GenusLE`,
`genus`, `DerivedFrontierLE`, `HasType`, `IsCurveOfGenusLE` (`ContinuumTheory.Order.Genus`),
`IsSemiregularPoint`, `HasOrderAleph0` (`ContinuumTheory.Order.Semiregular`), `ContractsTo`, `IsFσ`,
`IsCondensedSet` (`ContinuumTheory.Continuum.Defs`).

## References

* K. Menger, *Zur allgemeinen Kurventheorie*, Fund. Math. 10 (1927), 96-115, pp. 111-114.
-/

@[expose] public section

open Set Topology Ordinal

universe u

/-! ## The paper's objects -/

namespace Menger1927

/-- (`def:type`, p. 112) The types of semiregular points: the pairs `(α, n)` with `α` an isolated
ordinal of the first or second number class (`α = β + 1 < ω₁`) and `1 ≤ n ≤ ω` (`n : ℕ∞`, with
`ω = ⊤`), ordered lexicographically: "Wir setzen `(α, m) > (β, n)`, wenn entweder `α > β`, oder
`α = β` und `m > n` gilt." -/
def typeSet : Set (Ordinal.{u} ×ₗ ℕ∞) :=
  {t | ∃ β : Ordinal.{u}, β + 1 < ω₁ ∧ ∃ n : ℕ∞, 1 ≤ n ∧ t = toLex (β + 1, n)}

/-- (p. 113) The system of all open sets whose frontiers have empty `α`-th derived sets ("das System
aller Umgebungen, deren Begrenzungen für eine bestimmte Ordinalzahl `α` eine leere `α`-te
Ableitung haben"). -/
def genusSystem (X : Type u) [TopologicalSpace X] (α : Ordinal.{u}) : Set (Set X) :=
  {U | IsOpen U ∧ transfiniteDerivedSet (frontier U) α = ∅}

/-- (p. 114) The decomposition property of the curves of genus at most `α`: for every `ε > 0`, the
space is the union of the closures of finitely many open sets of diameter `< ε`, any two of which
have closures whose intersection has empty `α`-th derived set ("für jedes `ε > 0` Summe von
endlich vielen Umgebungen `< ε`, die zu je zweien Durchschnitte haben, deren `α`-te Ableitungen
leer sind").

The paper's "Umgebungen" are read as closed neighbourhoods, the closures of open sets: in a curve
a nonempty open set has nonempty derived sets of every order, so finitely many open sets of
diameter `< ε` covering a curve, any two meeting in a set with empty `α`-th derived set, would be
pairwise disjoint, which connectedness forbids once `ε` is below the diameter. -/
def HasGenusDecomposition (X : Type u) [MetricSpace X] (α : Ordinal.{u}) : Prop :=
  ∀ ε > 0, ∃ (m : ℕ) (U : Fin m → Set X), (∀ i, IsOpen (U i)) ∧ (∀ i, Metric.diam (U i) < ε) ∧
    (⋃ i, closure (U i)) = Set.univ ∧
    ∀ i j, i ≠ j → transfiniteDerivedSet (closure (U i) ∩ closure (U j)) α = ∅

end Menger1927
