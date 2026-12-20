module

public import ContinuumTheory

/-! # Part I, Satz β (p. 100), and the remark that follows it

* `satz_beta`: a compact space all of whose points are regular, `n`-point connected between finite
  sets `P` and `Q`, contains `n` pairwise disjoint arcs joining `P` and `Q`.
* `isIrreduciblyNPointConnected_iUnion_arcs` and `exists_ssubset_nPointConnected` (`I:arcs-irreducible`, `I:arcs-reducible`):
  `n` disjoint arcs are irreducibly `n`-point connected between the two `n`-tuples of their end
  points, and every other compact set of regular points, `n`-point connected between them, is
  reducible.
-/

@[expose] public section

open Set Topology

namespace Menger1927

variable {X : Type*} [MetricSpace X]

/-- **Satz β** (`satz:beta`, p. 100). "Ist `K` ein kompakter regulär eindimensionaler Raum, welcher
zwischen den beiden endlichen Mengen `P` und `Q` `n`-punktig zusammenhängend ist, dann enthält `K`
`n` paarweise fremde Bögen, von denen jeder einen Punkt von `P` und einen Punkt von `Q` verbindet."
A regular one-dimensional space is one all of whose points are regular (p. 99). -/
theorem satz_beta [CompactSpace X] (hreg : ∀ x : X, IsRegularPoint x) {P Q : Set X}
    (hP : P.Finite) (hQ : Q.Finite) {n : ℕ} (h : IsNPointConnected univ P Q n) :
    ∃ A : Fin n → Set X, (∀ i, ∃ a ∈ P, ∃ b ∈ Q, IsArc (A i) a b) ∧ Pairwise (fun i j => Disjoint (A i) (A j)) := by
  sorry

/-- (`I:arcs-irreducible`, p. 100, first part) "So wie der einfache Bogen zwischen seinen
Endpunkten irreduzibel zusammenhängend ist, so sind `n` Bögen irreduzibel `n`-punktig
zusammenhängend zwischen den beiden `n`-Tupeln ihrer Endpunkte." -/
theorem isIrreduciblyNPointConnected_iUnion_arcs {n : ℕ} {A : Fin n → Set X} {a b : Fin n → X}
    (hA : ∀ i, IsArc (A i) (a i) (b i)) (hdisj : Pairwise (fun i j => Disjoint (A i) (A j))) :
    IsIrreduciblyNPointConnected (⋃ i, A i) (range a) (range b) n := by
  sorry

/-- (`I:arcs-reducible`, p. 100) "Jede andere zwischen den beiden `n`-Tupeln
`n`-punktig zusammenhängende regulär-eindimensionale Menge ist hingegen hinsichtlich dieser
Eigenschaften reduzibel, da sie nach Satz β `n` fremde Bögen zwischen den beiden `n`-Tupeln
enthält": a compact set `M`, all of whose points are regular in `M`, `n`-point connected between
two sets of `n` points, is either the union of `n` disjoint arcs joining them or has a proper
subset that is `n`-point connected between them. -/
theorem exists_ssubset_nPointConnected {M P Q : Set X} (hM : IsCompact M)
    (hreg : ∀ x : M, IsRegularPoint x) {n : ℕ} (hP : P.encard = n) (hQ : Q.encard = n)
    (h : IsNPointConnected M P Q n) :
    (∃ A : Fin n → Set X, (∀ i, ∃ a ∈ P, ∃ b ∈ Q, IsArc (A i) a b) ∧ Pairwise (fun i j => Disjoint (A i) (A j)) ∧
      M = ⋃ i, A i) ∨ ∃ M' ⊂ M, IsNPointConnected M' P Q n := by
  sorry

end Menger1927
