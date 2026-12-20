module

public import ContinuumTheory
public import Menger1927.PartI.Delta.Graph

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
  leicht"), `exists_irreducible_part` (p. 101), `exists_pointPiece_not_mem` (p. 102),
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

/-- Satz δ for the space of a graph realized by arcs (`ArcGraph`), the vertices containing `P` and
`Q`: the form in which Satz δ is applied to `G_k` in the proof of Satz β, whose special points may
be isolated vertices. An ordinary space is such a space once subdivided at `P ∪ Q`
(`IsOrdinaryCurve.exists_arcGraph`). -/
theorem satz_delta_arcGraph (Γ : ArcGraph X) {P Q : Set X} (hPV : P ⊆ Γ.V) (hQV : Q ⊆ Γ.V)
    {n : ℕ} (h : IsNPointConnected Γ.space P Q n) :
    ∃ A : Fin n → Set X, (∀ i, A i ⊆ Γ.space ∧ ∃ a ∈ P, ∃ b ∈ Q, IsArc (A i) a b) ∧
      Pairwise (fun i j => Disjoint (A i) (A j)) := by
  classical
  obtain ⟨-, -, hPQ, -, -, hsep⟩ := h
  set P' : Finset Γ.V := Finset.univ.filter fun v => (v : X) ∈ P with hP'
  set Q' : Finset Γ.V := Finset.univ.filter fun v => (v : X) ∈ Q with hQ'
  have hmapP : (P'.map (Function.Embedding.subtype _) : Set X) = P := by
    ext x
    simp only [hP', Finset.coe_map, Finset.coe_filter, Finset.mem_univ, true_and,
      Function.Embedding.subtype_apply, mem_image, mem_setOf_eq, Subtype.exists, exists_and_right,
      exists_eq_right]
    exact ⟨fun ⟨_, hx⟩ => hx, fun hx => ⟨hPV hx, hx⟩⟩
  have hmapQ : (Q'.map (Function.Embedding.subtype _) : Set X) = Q := by
    ext x
    simp only [hQ', Finset.coe_map, Finset.coe_filter, Finset.mem_univ, true_and,
      Function.Embedding.subtype_apply, mem_image, mem_setOf_eq, Subtype.exists, exists_and_right,
      exists_eq_right]
    exact ⟨fun ⟨_, hx⟩ => hx, fun hx => ⟨hQV hx, hx⟩⟩
  have hdisj : Disjoint P' Q' := by
    refine Finset.disjoint_left.2 fun v hvP hvQ => ?_
    simp only [hP', hQ', Finset.mem_filter, Finset.mem_univ, true_and] at hvP hvQ
    exact disjoint_left.1 hPQ hvP hvQ
  -- A set of fewer than `n` vertices separating `P` and `Q` in the graph would separate them in
  -- `K`: the graph is `n`-connected between `P` and `Q`.
  have hconn : IsNConnectedBetween Γ.toSimpleGraph P' Q' n := by
    intro T hT hTsep
    have := Γ.separatesIn_of_forall_walk T P' Q' hTsep
    rw [hmapP, hmapQ] at this
    refine hsep (T.map (Function.Embedding.subtype _)) ?_ (by rwa [Finset.card_map]) this
    intro x hx
    simp only [Finset.coe_map, Function.Embedding.subtype_apply, mem_image] at hx
    obtain ⟨v, -, rfl⟩ := hx
    exact Or.inl v.2
  -- Menger's induction on the graph gives `n` disjoint paths; their arcs are the arcs of Satz δ.
  obtain ⟨u, v, w, hw, hwdisj⟩ := menger_graph Γ.toSimpleGraph hdisj hconn
  have huv : ∀ i, u i ≠ v i := fun i h => Finset.disjoint_left.1 hdisj (hw i).1 (h ▸ (hw i).2.1)
  choose A hAK hA hAsupp using fun i => Γ.exists_isArc_of_isPath (w i) (hw i).2.2 (huv i)
  refine ⟨A, fun i => ⟨hAK i, u i, ?_, v i, ?_, hA i⟩, fun i j hij => ?_⟩
  · have := (hw i).1
    simp only [hP', Finset.mem_filter, Finset.mem_univ, true_and] at this
    exact this
  · have := (hw i).2.1
    simp only [hQ', Finset.mem_filter, Finset.mem_univ, true_and] at this
    exact this
  · refine Γ.disjoint_of_isPath (w i) (w j) ?_ (hAsupp i) (hAsupp j)
    have := hwdisj i j hij
    rw [Finset.disjoint_left] at this ⊢
    intro x hx hx'
    exact this (List.mem_toFinset.2 (List.mem_toFinset.1 hx))
      (List.mem_toFinset.2 (List.mem_toFinset.1 hx'))


/-- **Satz δ** (`satz:delta`, p. 101). Satz β for ordinary one-dimensional spaces: an ordinary
one-dimensional space `K`, `n`-point connected between the finite sets `P` and `Q`, contains `n`
pairwise disjoint arcs, each joining a point of `P` and a point of `Q`. -/
theorem satz_delta {K P Q : Set X} (hK : IsOrdinaryCurve K) (hP : P.Finite) (hQ : Q.Finite)
    {n : ℕ} (h : IsNPointConnected K P Q n) :
    ∃ A : Fin n → Set X, (∀ i, A i ⊆ K ∧ ∃ a ∈ P, ∃ b ∈ Q, IsArc (A i) a b) ∧
      Pairwise (fun i j => Disjoint (A i) (A j)) := by
  -- The graph of `K`: its arcs subdivided at the points of `P ∪ Q`.
  obtain ⟨Γ, hΓK, hPQV⟩ := hK.exists_arcGraph (hP.union hQ) (union_subset h.1 h.2.1)
  subst hΓK
  exact satz_delta_arcGraph Γ (fun x hx => hPQV (Or.inl hx)) (fun x hx => hPQV (Or.inr hx)) h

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
irreduzibel `n`-punktig zusammenhängenden Teil herausgreifen": a part `K'` of `K` that is
`n`-point connected between `P` and `Q` while no proper subset of it is. The part is the space of a
graph realized by arcs (`ArcGraph`), which may have isolated vertices: points of `P ∪ Q` that no arc
of an irreducible part needs stay in it as isolated points (for `n = 1`, `P` of two points and `Q`
of one, and `K` two arcs from the points of `P` to the point of `Q`, every irreducible part is one
arc and the other point of `P`), so it need not be an ordinary space; Menger's induction runs over
such spaces. -/
theorem exists_irreducible_part {K P Q : Set X} (hK : IsOrdinaryCurve K) (hP : P.Finite)
    (hQ : Q.Finite) {n : ℕ} (h : IsNPointConnected K P Q n) :
    ∃ K' ⊆ K, (∃ Γ : ArcGraph X, Γ.space = K') ∧ IsIrreduciblyNPointConnected K' P Q n := by
  sorry

/-- (`delta:s`, p. 102) "Offenbar enthält dann `K'` ein punktförmiges Stück `s`, welches in der
Menge `P + Q` nicht enthalten ist": an irreducibly `n`-point connected space of degree greater
than `n`, the space of a graph realized by arcs as the irreducible part of `delta:irreducible` is,
has a point-like piece outside `P ∪ Q`. -/
theorem exists_pointPiece_not_mem {K P Q : Set X} (hK : ∃ Γ : ArcGraph X, Γ.space = K)
    (hP : P.Finite)
    (hQ : Q.Finite) {n : ℕ} (h : IsIrreduciblyNPointConnected K P Q n) (hdeg : n < degree K P Q) :
    ∃ s ∈ pointPieces K P Q, s ∉ P ∪ Q := by
  sorry

/-- (`delta:S`, p. 102) "In `K' - s` sind `n - 1` Punkte und daher auch `n - 1` punktförmige
Stücke `s₂, s₃, ..., sₙ` enthalten, so dass `P` und `Q` durch die Menge `S = {s, s₂, ..., sₙ}`
getrennt sind": for a point-like piece `s` outside `P ∪ Q` of an irreducibly `n`-point connected
space (`n ≥ 1`), the space of a graph realized by arcs, a set of `n` point-like pieces containing
`s` separates `P` and `Q`. -/
theorem exists_separating_pointPieces {K P Q : Set X} (hK : ∃ Γ : ArcGraph X, Γ.space = K)
    (hP : P.Finite)
    (hQ : Q.Finite) {n : ℕ} (hn : 1 ≤ n) (h : IsIrreduciblyNPointConnected K P Q n) {s : X}
    (hs : s ∈ pointPieces K P Q) (hsPQ : s ∉ P ∪ Q) :
    ∃ S : Finset X, s ∈ S ∧ S.card = n ∧ ↑S ⊆ pointPieces K P Q ∧ SeparatesIn K S P Q := by
  sorry

end Menger1927
