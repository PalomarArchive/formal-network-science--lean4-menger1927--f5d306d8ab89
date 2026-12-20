module

public import ContinuumTheory

/-! # Part I, Satz δ: Satz β for ordinary one-dimensional spaces (pp. 101-102)

An ordinary one-dimensional space `K` is a finite union of arcs, any two meeting at most in common
end points (`IsOrdinaryCurve`). Given finite sets `P` and `Q` in `K`, Menger calls a point-like
piece (punktförmiges Stück) of `K(P, Q)` every point of `P ∪ Q` and every end point or branch point
of `K`; the connected pieces (zusammenhängende Stücke) are the components of the complement of the
point-like pieces, and their number is the degree (Grad) of `K(P, Q)`. Satz δ is proved by
induction on the degree.

* `pointPieces K P Q`, `degree K P Q`.
* `satz_delta`: an ordinary space `n`-point connected between `P` and `Q` contains `n` disjoint arcs
  joining `P` and `Q`.
* The steps of the proof: `n_le_degree`, `eq_iUnion_arcs_of_degree_eq` (p. 101, "man zeigt
  leicht"), `exists_irreducible` (p. 101), `exists_pointPiece_not_mem` (p. 102),
  `exists_separating_pointPieces` (p. 102).
-/

@[expose] public section

open Set Topology

namespace Menger1927

variable {X : Type*} [MetricSpace X]

/-- The point-like pieces of `K(P, Q)` (p. 101): the points of `P ∪ Q` and the end points and
branch points of `K`, the order of a point being taken in the space `K`. -/
def pointPieces (K P Q : Set X) : Set X :=
  P ∪ Q ∪ {x | ∃ hx : x ∈ K, IsEndPoint (⟨x, hx⟩ : K) ∨ IsBranchPoint (⟨x, hx⟩ : K)}

/-- The degree of `K(P, Q)` (p. 101): the number of connected pieces, the components of the
complement in `K` of the point-like pieces. -/
noncomputable def degree (K P Q : Set X) : ℕ :=
  Nat.card (ConnectedComponents ↥(K \ pointPieces K P Q))

/-- **Satz δ** (`satz:delta`, p. 101). Satz β for ordinary one-dimensional spaces: an ordinary
one-dimensional space `K`, `n`-point connected between the finite sets `P` and `Q`, contains `n`
pairwise disjoint arcs, each joining a point of `P` and a point of `Q`. -/
theorem satz_delta {K P Q : Set X} (hK : IsOrdinaryCurve K) (hP : P.Finite) (hQ : Q.Finite)
    {n : ℕ} (h : IsNPointConnected K P Q n) :
    ∃ A : Fin n → Set X, (∀ i, A i ⊆ K ∧ ∃ a ∈ P, ∃ b ∈ Q, IsArc (A i) a b) ∧
      Pairwise (fun i j => Disjoint (A i) (A j)) := by
  sorry

/-- (`delta:base-ge`, p. 101) "Man zeigt leicht, dass der Grad jedes zwischen zwei Mengen `P` und
`Q` `n`-punktig zusammenhängenden Raumes `≥ n` ist". -/
theorem n_le_degree {K P Q : Set X} (hK : IsOrdinaryCurve K) (hP : P.Finite) (hQ : Q.Finite)
    {n : ℕ} (h : IsNPointConnected K P Q n) : n ≤ degree K P Q := by
  sorry

/-- (`delta:base-eq`, p. 101) "... und dass jeder zwischen `P` und `Q` `n`-punktig
zusammenhängende Raum vom Grad `n` aus `n` paarweise fremden Bögen zwischen `P` und `Q` besteht":
such a space is the union of `n` pairwise disjoint arcs joining `P` and `Q`. -/
theorem eq_iUnion_arcs_of_degree_eq {K P Q : Set X} (hK : IsOrdinaryCurve K) (hP : P.Finite)
    (hQ : Q.Finite) {n : ℕ} (h : IsNPointConnected K P Q n) (hdeg : degree K P Q = n) :
    ∃ A : Fin n → Set X, (∀ i, ∃ a ∈ P, ∃ b ∈ Q, IsArc (A i) a b) ∧
      Pairwise (fun i j => Disjoint (A i) (A j)) ∧ K = ⋃ i, A i := by
  sorry

/-- (`delta:irreducible`, p. 101) "Man kann aus `K` offenbar einen zwischen `P` und `Q`
irreduzibel `n`-punktig zusammenhängenden Teil herausgreifen": a part of `K`, itself an ordinary
space, that is `n`-point connected between `P` and `Q` while no proper subset of it is. -/
theorem exists_irreducible {K P Q : Set X} (hK : IsOrdinaryCurve K) (hP : P.Finite)
    (hQ : Q.Finite) {n : ℕ} (h : IsNPointConnected K P Q n) :
    ∃ K' ⊆ K, IsOrdinaryCurve K' ∧ IsIrreduciblyNPointConnected K' P Q n := by
  sorry

/-- (`delta:s`, p. 102) "Offenbar enthält dann `K'` ein punktförmiges Stück `s`, welches in der
Menge `P + Q` nicht enthalten ist": an irreducibly `n`-point connected ordinary space of degree
greater than `n` has a point-like piece outside `P ∪ Q`. -/
theorem exists_pointPiece_not_mem {K P Q : Set X} (hK : IsOrdinaryCurve K) (hP : P.Finite)
    (hQ : Q.Finite) {n : ℕ} (h : IsIrreduciblyNPointConnected K P Q n) (hdeg : n < degree K P Q) :
    ∃ s ∈ pointPieces K P Q, s ∉ P ∪ Q := by
  sorry

/-- (`delta:S`, p. 102) "In `K' - s` sind `n - 1` Punkte und daher auch `n - 1` punktförmige
Stücke `s₂, s₃, ..., sₙ` enthalten, so dass `P` und `Q` durch die Menge `S = {s, s₂, ..., sₙ}`
getrennt sind": for a point-like piece `s` outside `P ∪ Q` of an irreducibly `n`-point connected
ordinary space (`n ≥ 1`), a set of `n` point-like pieces containing `s` separates `P` and `Q`. -/
theorem exists_separating_pointPieces {K P Q : Set X} (hK : IsOrdinaryCurve K) (hP : P.Finite)
    (hQ : Q.Finite) {n : ℕ} (hn : 1 ≤ n) (h : IsIrreduciblyNPointConnected K P Q n) {s : X}
    (hs : s ∈ pointPieces K P Q) (hsPQ : s ∉ P ∪ Q) :
    ∃ S : Finset X, s ∈ S ∧ S.card = n ∧ ↑S ⊆ pointPieces K P Q ∧ SeparatesIn K S P Q := by
  sorry

end Menger1927
