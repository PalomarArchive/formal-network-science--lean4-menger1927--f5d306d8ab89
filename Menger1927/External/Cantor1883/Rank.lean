module

public import ContinuumTheory.Order.CantorBendixson
public import ContinuumTheory.Order.CantorRankOmega
public import Mathlib.Topology.CantorBendixson
public import Mathlib.SetTheory.Cardinal.Aleph
public import Mathlib.Topology.MetricSpace.Basic
public import Mathlib.Topology.UniformSpace.Cauchy

/-! # Cantor: the derived sets of a countable closed set vanish below `ω₁`

"Zu jeder abgeschlossenen abzählbaren Menge `A` existiert nach dem Cantorschen Theorem in der
ersten oder zweiten Zahlenklasse eine kleinste Ordinalzahl `α` (und zwar eine isolierte Zahl), so
dass die `α`-te Ableitung von `A` leer ist" (Menger 1927, p. 111, in a separable complete space).

The derived sets are Mathlib's `iteratedDerivedSet`, which on closed sets are Cantor's (and
Menger's) derived sets. The ordinals start at `0`, with `A^0 = A`, so the least `α` with
`A^α = ∅` is `0` for `A = ∅`, where Menger, counting from `1`, has `1`.

The parenthesis "und zwar eine isolierte Zahl" holds for compact sets, which are all that the paper
applies it to (the frontiers of open sets of a curve), and fails for closed sets in general:
`exists_isLeast_eq_omega0` gives a countable closed set of real numbers whose least such ordinal
is `ω`. So the statement is split: the existence of `α < ω₁` for closed countable sets of a
separable complete metric space, and the isolatedness for compact countable sets.
-/

@[expose] public section

open Set Ordinal

universe u

namespace External.Cantor1883

/-- (`III:cantor`, p. 111) In a separable complete metric space, a closed countable set `A` has a
least ordinal `α` with `A^α = ∅`, and `α < ω₁` (it is in the first or second number class). -/
theorem exists_isLeast_iteratedDerivedSet_eq_empty {X : Type u} [MetricSpace X] [CompleteSpace X]
    [TopologicalSpace.SeparableSpace X] {A : Set X} (hA : IsClosed A) (hc : A.Countable) :
    ∃ α : Ordinal.{u}, α < ω₁ ∧ IsLeast {β | iteratedDerivedSet A β = ∅} α :=
  hA.exists_isLeast_iteratedDerivedSet_eq_empty hc

/-- (`III:cantor-compact`, p. 111, "und zwar eine isolierte Zahl") For a compact countable set `A` of a
metric space, the least ordinal `α` with `A^α = ∅` exists, is below `ω₁`, and is not a limit
ordinal: it is `0` (when `A = ∅`) or a successor. -/
theorem exists_isLeast_iteratedDerivedSet_eq_empty_of_isCompact {X : Type u} [MetricSpace X]
    {A : Set X} (hA : IsCompact A) (hc : A.Countable) :
    ∃ α : Ordinal.{u}, α < ω₁ ∧ IsLeast {β | iteratedDerivedSet A β = ∅} α ∧
      ¬ Order.IsSuccLimit α :=
  hA.exists_isLeast_iteratedDerivedSet_eq_empty hc

/-- (`III:cantor-noncompact`, p. 111) The isolatedness of `III:cantor` needs compactness: in the
separable complete space `ℝ`, the closed countable set `⋃ₙ (n + Cₙ)`, with `Cₙ ⊆ [0, 1/2]` a closed
countable set whose `n`-th derived set is `{0}`, has nonempty `k`-th derived sets for every finite
`k` and an empty `ω`-th derived set. -/
theorem exists_isLeast_eq_omega0 :
    ∃ A : Set ℝ, IsClosed A ∧ A.Countable ∧ IsLeast {β | iteratedDerivedSet A β = ∅} ω :=
  exists_isClosed_countable_isLeast_omega0

end External.Cantor1883
