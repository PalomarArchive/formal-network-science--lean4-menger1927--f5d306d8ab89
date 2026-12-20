module

public import ContinuumTheory.Curve.Defs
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

The notions that do not depend on the paper's objects are in the root namespace, named as Mathlib
would name them: `transfiniteDerivedSet`, `IsSemiregularPoint`, `HasOrderAleph0`, `GenusLE`,
`genus`, `DerivedFrontierLE`, `HasType`, `IsCurveOfGenusLE`, `ContractsTo`, `IsFσ`,
`IsCondensedSet`.

## References

* K. Menger, *Zur allgemeinen Kurventheorie*, Fund. Math. 10 (1927), 96-115, pp. 111-114.
-/

@[expose] public section

open Set Topology Ordinal

universe u

/-! ## General notions -/

section GeneralNotions

variable {X : Type u} [TopologicalSpace X]

/-- (`def:derived`, p. 111) The `α`-th derived set `M^α` of a set `M`: `M^0 = M`, `M^(β + 1)` is
the derived set of `M^β` (the set of its accumulation points), and for a limit ordinal `γ`, `M^γ`
is the intersection of the sets `M^β`, `β < γ`.

Menger starts from `M¹`, the first derived set, and defines `M^α` for the ordinals of the first and
second number classes; `M^0 = M` starts the recursion. For a closed set `M` the sets `M^α`,
`α ≥ 0`, decrease, so the limit stages do not depend on whether `M^0` takes part in the
intersection, and they agree with Mathlib's `iteratedDerivedSet`, which iterates the relative
derived set `A ↦ derivedSet A ∩ A` (`transfiniteDerivedSet_eq_iteratedDerivedSet`). Every set that
the paper derives is closed: frontiers, intersections of closures, and compact linear sets. -/
noncomputable def transfiniteDerivedSet (M : Set X) (α : Ordinal.{u}) : Set X :=
  Ordinal.limitRecOn (motive := fun _ => Set X) α M (fun _ s => derivedSet s)
    (fun γ _ f => ⋂ (β : Ordinal.{u}) (h : β < γ), f β h)

/-- On closed sets, Menger's derived sets are Mathlib's iterated (relative) derived sets. -/
theorem transfiniteDerivedSet_eq_iteratedDerivedSet {M : Set X} (hM : IsClosed M)
    (α : Ordinal.{u}) : transfiniteDerivedSet M α = iteratedDerivedSet M α := by
  sorry

/-- (`def:semiregular`, p. 111) `x` is semiregular (halbregulär): every neighbourhood of `x`
contains an open neighbourhood of `x` with countable frontier. -/
def IsSemiregularPoint (x : X) : Prop :=
  ∀ U ∈ 𝓝 x, ∃ V, IsOpen V ∧ x ∈ V ∧ V ⊆ U ∧ (frontier V).Countable

/-- (`def:semiregular`, p. 111) `x` is of order `ℵ₀`: semiregular and not regular. -/
def HasOrderAleph0 (x : X) : Prop :=
  IsSemiregularPoint x ∧ ¬ IsRegularPoint x

/-- (`def:genus`, pp. 111-112) `x` has genus at most `α` (Geschlecht `≦ α`): every neighbourhood of
`x` contains an open neighbourhood of `x` whose frontier has empty `α`-th derived set.

Menger defines it for semiregular points. A point with this property is semiregular in a second
countable space (a closed set with an empty derived set of some order is countable), so the
definition does not ask for it. -/
def GenusLE (x : X) (α : Ordinal.{u}) : Prop :=
  ∀ U ∈ 𝓝 x, ∃ V, IsOpen V ∧ x ∈ V ∧ V ⊆ U ∧ transfiniteDerivedSet (frontier V) α = ∅

/-- (`def:genus`, p. 112) The genus of `x` (Geschlecht): the least ordinal `α` such that `x` has
genus at most `α`, and `⊤` when there is none. In a compact metric space the genus is `⊤` exactly
at the points that are not semiregular (`genus_eq_top_iff`). -/
noncomputable def genus (x : X) : WithTop Ordinal.{u} :=
  ⨅ (α : Ordinal.{u}) (_ : GenusLE x α), (α : WithTop Ordinal.{u})

/-- The genus is at most `α` exactly when the point has genus at most `α` in the sense of
`GenusLE`. -/
theorem genus_le_coe_iff (x : X) (α : Ordinal.{u}) :
    genus x ≤ (α : WithTop Ordinal.{u}) ↔ GenusLE x α := by
  sorry

/-- A point has genus `> α` exactly when it does not have arbitrarily small neighbourhoods whose
frontiers have empty `α`-th derived sets: the points that are not semiregular included. -/
theorem coe_lt_genus_iff (x : X) (α : Ordinal.{u}) :
    (α : WithTop Ordinal.{u}) < genus x ↔ ¬ GenusLE x α := by
  sorry

/-- `x` has arbitrarily small open neighbourhoods whose frontiers have `β`-th derived sets of at
most `n` points. For `β + 1` the genus of `x`, Menger's type `(β + 1, n)` asks for the least such
`n`. -/
def DerivedFrontierLE (x : X) (β : Ordinal.{u}) (n : ℕ) : Prop :=
  ∀ U ∈ 𝓝 x, ∃ V, IsOpen V ∧ x ∈ V ∧ V ⊆ U ∧ (transfiniteDerivedSet (frontier V) β).encard ≤ n

/-- (`def:type`, p. 112) `x` is of type `(α, n)` (Typus): the genus of `x` is the isolated ordinal
`α = β + 1`, and `n` is the least natural number such that `x` has arbitrarily small open
neighbourhoods whose frontiers have `β`-th derived sets of at most `n` points, or `n = ⊤` (Menger's
`ω`) when there is no such number. Both cases are the single condition that, for every natural
number `m`, such neighbourhoods with at most `m` points exist exactly when `n ≤ m`.

Such a point has `1 ≤ n`, since `n = 0` would give genus at most `β`. -/
def HasType (x : X) (α : Ordinal.{u}) (n : ℕ∞) : Prop :=
  genus x = α ∧ ∃ β : Ordinal.{u}, α = β + 1 ∧ ∀ m : ℕ, (DerivedFrontierLE x β m ↔ n ≤ m)

/-- Menger's wording of the type: for a natural number `n`, `x` is of type `(β + 1, n)` exactly
when its genus is `β + 1` and `n` is the least number such that `x` has arbitrarily small open
neighbourhoods whose frontiers have `β`-th derived sets of exactly `n` points. -/
theorem hasType_iff_exact (x : X) (β : Ordinal.{u}) (n : ℕ) :
    HasType x (β + 1) n ↔ genus x = ((β + 1 : Ordinal.{u}) : WithTop Ordinal.{u}) ∧
      (∀ U ∈ 𝓝 x, ∃ V, IsOpen V ∧ x ∈ V ∧ V ⊆ U ∧
        (transfiniteDerivedSet (frontier V) β).encard = n) ∧
      ∀ m : ℕ, m < n → ¬ ∀ U ∈ 𝓝 x, ∃ V, IsOpen V ∧ x ∈ V ∧ V ⊆ U ∧
        (transfiniteDerivedSet (frontier V) β).encard = m := by
  sorry

/-- (p. 114) A curve of genus at most `α` (Kurve von einem Geschlecht `≦ α`): a curve all of whose
points have genus at most `α`. -/
def IsCurveOfGenusLE (X : Type u) [TopologicalSpace X] (α : Ordinal.{u}) : Prop :=
  IsCurve X ∧ ∀ x : X, genus x ≤ (α : WithTop Ordinal.{u})

/-- (p. 113) A system `S` of sets contracts to `x` (die Umgebungen des Systems ziehen sich auf `x`
zusammen): every neighbourhood of `x` contains a set of `S` that contains `x`. -/
def ContractsTo (S : Set (Set X)) (x : X) : Prop :=
  ∀ U ∈ 𝓝 x, ∃ V ∈ S, x ∈ V ∧ V ⊆ U

/-- An `F_σ` set: a countable union of closed sets. -/
def IsFσ (s : Set X) : Prop :=
  ∃ T : Set (Set X), (∀ t ∈ T, IsClosed t) ∧ T.Countable ∧ s = ⋃₀ T

/-- A condensed set (kondensierte Menge): every point of `C` is a condensation point of `C`, that
is, every neighbourhood of it meets `C` in uncountably many points. -/
def IsCondensedSet (C : Set X) : Prop :=
  ∀ x ∈ C, ∀ U ∈ 𝓝 x, ¬ (U ∩ C).Countable

end GeneralNotions

section GeneralMetric

variable {X : Type u} [MetricSpace X]

/-- In a compact metric space, the genus is `⊤` exactly at the points that are not semiregular:
a semiregular point has a genus below `ω₁` (Cantor's theorem on countable closed sets), and a point
with a genus is semiregular. -/
theorem genus_eq_top_iff [CompactSpace X] (x : X) : genus x = ⊤ ↔ ¬ IsSemiregularPoint x := by
  sorry

end GeneralMetric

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
