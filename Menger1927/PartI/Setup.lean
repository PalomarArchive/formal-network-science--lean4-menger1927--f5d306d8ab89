module

public import ContinuumTheory

/-! # Part I: legs at a point of order `n`, and the neighbourhoods of a regular point

* `not_exists_leg_succ_of_hasOrder` (`I:at-most-n`, p. 98): at a point of order `n` there are no
  `n + 1` arcs ending in it and otherwise disjoint.
* `IsMengerSequence` and `exists_isMengerSequence` (`I:setup`, p. 99): a regular point `p` has a
  sequence of open neighbourhoods `U k` contracting to `p`, with `closure (U (k + 1)) ⊆ U k`, whose
  frontiers `B k` have `n k` points, the frontier of every open neighbourhood of `p` inside `U k`
  having at least `n k` points; for a point of order `n` all `n k` equal `n`, for a point of order
  `ω` they increase to infinity.
* `annulus U k`: Menger's `R_k = closure (U k) \ U (k + 1)`.
-/

@[expose] public section

open Set Topology Filter

namespace Menger1927

variable {X : Type*} [MetricSpace X]

/-- (`I:at-most-n`, p. 98) "Mehr als `n` im Punkte `p` endende und sonst fremde Teilbögen von `K`
existieren, falls `p` von `n`-ter Ordnung ist, sicher nicht": at a point of order `n` there is no
leg of `n + 1` arcs. The statement holds in every metric space, the curve `K` of the paper
included. -/
theorem not_exists_leg_succ_of_hasOrder {p : X} {n : ℕ} (hp : HasOrder p n) :
    ¬ ∃ L : Fin (n + 1) → Set X, IsLeg p L := by
  sorry

/-- The sequence of neighbourhoods of a regular point `p` of p. 99: open neighbourhoods `U k` of `p`
contracting to `p` (every neighbourhood of `p` contains all but finitely many of them), with
`closure (U (k + 1)) ⊆ U k`, whose frontiers `B_k = frontier (U k)` have `n k` points, while the
frontier of every open neighbourhood of `p` contained in `U k` has at least `n k` points. -/
structure IsMengerSequence (p : X) (U : ℕ → Set X) (n : ℕ → ℕ) : Prop where
  isOpen : ∀ k, IsOpen (U k)
  mem : ∀ k, p ∈ U k
  eventually_subset : ∀ W ∈ 𝓝 p, ∀ᶠ k in atTop, U k ⊆ W
  closure_subset : ∀ k, closure (U (k + 1)) ⊆ U k
  encard_frontier : ∀ k, (frontier (U k)).encard = n k
  le_encard_frontier : ∀ k V, IsOpen V → p ∈ V → V ⊆ U k → (n k : ℕ∞) ≤ (frontier V).encard

/-- Menger's `R_k = closure (U_k) - U_{k+1}` (p. 99). -/
def annulus (U : ℕ → Set X) (k : ℕ) : Set X :=
  closure (U k) \ U (k + 1)

/-- (`I:setup`, p. 99) Every point `p` of a regular curve has a sequence of neighbourhoods as on
p. 99. If `p` is of order `n`, the sequence may be taken with all frontiers of exactly `n` points
("wir können daher eine Folge ... annehmen, so dass alle `B_k` genau `n` Punkte enthalten"); if `p`
is of order `ω`, then `n k ≤ n (k + 1)` and `n k → ∞`. -/
theorem exists_isMengerSequence (hX : IsRegularCurve X) (p : X) :
    ∃ (U : ℕ → Set X) (n : ℕ → ℕ), IsMengerSequence p U n ∧
      (∀ m, HasOrder p m → ∀ k, n k = m) ∧ (HasOrderOmega p → Monotone n ∧ Tendsto n atTop atTop) := by
  sorry

end Menger1927
