module

public import ContinuumTheory
public import Menger1927.PartI.Delta.Graph

/-! # Satz δ: from the graph of a space to disjoint arcs in the space

The claims inside Menger's proof of Satz δ (`Menger1927.PartI.SatzDelta`) are proved from Satz δ on
the graph of the space (`menger_graph`), through these steps between an arc graph and the simple
graph on its vertices:

* `isNConnectedBetween_of_isNPointConnected`: the simple graph of an arc graph whose space is
  `n`-point connected between sets `P` and `Q` of vertices is `n`-connected between them.
* `exists_path_first_last`: a walk from `P` to `Q` contains a path from `P` to `Q` that meets `P`
  only in its first vertex and `Q` only in its last.
* `exists_disjoint_arcs`: `n` disjoint arcs in such a space, each joining `P` and `Q`, meeting
  `P ∪ Q` only in its ends, and a neighbourhood in the space of each of its other points at which
  the degree is at most `2`.
-/

@[expose] public section

open Set Topology

namespace Menger1927

variable {X : Type*} [MetricSpace X]

/-- The simple graph of an arc graph whose space is `n`-point connected between sets `P` and `Q` of
vertices is `n`-connected between them: a set of fewer than `n` vertices separating `P` and `Q` in
the graph would separate them in the space (`ArcGraph.separatesIn_of_forall_walk`). -/
theorem isNConnectedBetween_of_isNPointConnected (Γ : ArcGraph X) {P Q : Set X}
    {P' Q' : Finset Γ.V} (hP' : ∀ v, v ∈ P' ↔ (v : X) ∈ P) (hQ' : ∀ v, v ∈ Q' ↔ (v : X) ∈ Q)
    (hPV : P ⊆ Γ.V) (hQV : Q ⊆ Γ.V) {n : ℕ} (h : IsNPointConnected Γ.space P Q n) :
    IsNConnectedBetween Γ.toSimpleGraph P' Q' n := by
  classical
  obtain ⟨-, -, -, -, -, hsep⟩ := h
  have hmap : ∀ {S : Set X} {S' : Finset Γ.V}, (∀ v, v ∈ S' ↔ (v : X) ∈ S) → S ⊆ Γ.V →
      (S'.map (Function.Embedding.subtype _) : Set X) = S := by
    intro S S' hS' hSV
    ext x
    rw [Finset.coe_map, mem_image]
    constructor
    · rintro ⟨v, hv, rfl⟩
      exact (hS' v).1 hv
    · intro hx
      exact ⟨⟨x, hSV hx⟩, (hS' _).2 hx, rfl⟩
  intro T hT hTsep
  have := Γ.separatesIn_of_forall_walk T P' Q' hTsep
  rw [hmap hP' hPV, hmap hQ' hQV] at this
  refine hsep (T.map (Function.Embedding.subtype _)) ?_ (by rwa [Finset.card_map]) this
  intro x hx
  rw [Finset.coe_map, mem_image] at hx
  obtain ⟨v, -, rfl⟩ := hx
  exact Or.inl v.2

/-- A walk from a vertex of `P` to a vertex of `Q` contains a path from a vertex `p'` of `P` to a
vertex `q'` of `Q` that meets `P` only in `p'` and `Q` only in `q'`: the walk is followed from its
last visit to `P` to its next visit to `Q`, and loops are cut out. -/
theorem exists_path_first_last {V : Type*} [DecidableEq V] {G : SimpleGraph V} {P Q : Finset V}
    {p q : V} (hp : p ∈ P) (hq : q ∈ Q) (w : G.Walk p q) :
    ∃ p' ∈ P, ∃ q' ∈ Q, ∃ w' : G.Walk p' q', w'.IsPath ∧ w'.support ⊆ w.support ∧
      ∀ y ∈ w'.support, (y ∈ P → y = p') ∧ (y ∈ Q → y = q') := by
  obtain ⟨p', hp', w₁, hsub₁, hd₁⟩ :=
    exists_prefix_first_mem P w.reverse ⟨p, w.reverse.end_mem_support, hp⟩
  obtain ⟨q', hq', w₂, hsub₂, hd₂⟩ :=
    exists_prefix_first_mem Q w₁.reverse ⟨q, w₁.reverse.end_mem_support, hq⟩
  -- The vertices of a walk other than its last are the first ends of its darts.
  have hlast : ∀ {a b : V} (u : G.Walk a b) (S : Finset V), (∀ d ∈ u.darts, d.fst ∉ S) →
      ∀ y ∈ u.support, y ∈ S → y = b := by
    intro a b u S hd y hy hyS
    rw [← u.map_fst_darts_append, List.mem_append, List.mem_map, List.mem_singleton] at hy
    rcases hy with ⟨d, hd', rfl⟩ | rfl
    · exact absurd hyS (hd d hd')
    · rfl
  have hsub : ∀ y ∈ w₂.bypass.support, y ∈ w₁.support := fun y hy => by
    have := hsub₂ (w₂.support_bypass_subset_support hy)
    rwa [SimpleGraph.Walk.support_reverse, List.mem_reverse] at this
  refine ⟨p', hp', q', hq', w₂.bypass, w₂.bypass_isPath, fun y hy => ?_, fun y hy =>
    ⟨fun hyP => hlast w₁ P hd₁ y (hsub y hy) hyP,
      fun hyQ => hlast w₂ Q hd₂ y (w₂.support_bypass_subset_support hy) hyQ⟩⟩
  have := hsub₁ (hsub y hy)
  rwa [SimpleGraph.Walk.support_reverse, List.mem_reverse] at this

/-- `n` pairwise disjoint arcs in the space of an arc graph that is `n`-point connected between
sets `P` and `Q` of vertices, each joining a point of `P` and a point of `Q`, meeting `P ∪ Q` only
in its ends, and a neighbourhood in the space of each of its other points at which the degree is at
most `2`: Satz δ on the graph (`menger_graph`) gives `n` vertex disjoint paths, each is shortened to
meet `P` and `Q` only in its ends (`exists_path_first_last`), and each traces such an arc
(`ArcGraph.exists_isArc_of_isPath_nhds`). -/
theorem exists_disjoint_arcs (Γ : ArcGraph X) {P Q : Set X} (hPV : P ⊆ Γ.V) (hQV : Q ⊆ Γ.V)
    {n : ℕ} (h : IsNPointConnected Γ.space P Q n) :
    ∃ (A : Fin n → Set X) (a b : Fin n → X),
      (∀ i, A i ⊆ Γ.space ∧ a i ∈ P ∧ b i ∈ Q ∧ IsArc (A i) (a i) (b i)) ∧
      Pairwise (fun i j => Disjoint (A i) (A j)) ∧
      (∀ i, ∀ x ∈ A i, x ∈ P ∪ Q → x = a i ∨ x = b i) ∧
      ∀ i, ∀ x ∈ A i, x ∉ P ∪ Q → (x ∈ Γ.V → Γ.degreeAt x ≤ 2) →
        ∀ᶠ z in 𝓝 x, z ∈ Γ.space → z ∈ A i := by
  classical
  have hPQ : Disjoint P Q := h.2.2.1
  set P' : Finset Γ.V := Finset.univ.filter fun v => (v : X) ∈ P with hP'
  set Q' : Finset Γ.V := Finset.univ.filter fun v => (v : X) ∈ Q with hQ'
  have hP'm : ∀ v, v ∈ P' ↔ (v : X) ∈ P := fun v => by simp [hP']
  have hQ'm : ∀ v, v ∈ Q' ↔ (v : X) ∈ Q := fun v => by simp [hQ']
  have hdisj : Disjoint P' Q' := Finset.disjoint_left.2 fun v hvP hvQ =>
    disjoint_left.1 hPQ ((hP'm v).1 hvP) ((hQ'm v).1 hvQ)
  obtain ⟨u, v, w, hw, hwdisj⟩ := menger_graph Γ.toSimpleGraph hdisj
    (isNConnectedBetween_of_isNPointConnected Γ hP'm hQ'm hPV hQV h)
  choose p hp q hq w' hw' hsub hends using
    fun i => exists_path_first_last (hw i).1 (hw i).2.1 (w i)
  have hpq : ∀ i, p i ≠ q i := fun i h' => Finset.disjoint_left.1 hdisj (hp i) (h' ▸ hq i)
  choose A hAK hA hAx hAV hAloc using
    fun i => Γ.exists_isArc_of_isPath_nhds (w' i) (hw' i) (hpq i)
  refine ⟨A, fun i => p i, fun i => q i,
    fun i => ⟨hAK i, (hP'm _).1 (hp i), (hQ'm _).1 (hq i), hA i⟩, ?_, ?_, ?_⟩
  · intro i j hij
    refine Γ.disjoint_of_isPath (w' i) (w' j) ?_ (hAx i) (hAx j)
    have := hwdisj i j hij
    rw [Finset.disjoint_left] at this ⊢
    intro y hy hy'
    exact this (List.mem_toFinset.2 (hsub i (List.mem_toFinset.1 hy)))
      (List.mem_toFinset.2 (hsub j (List.mem_toFinset.1 hy')))
  · intro i x hx hxPQ
    obtain ⟨y, hy, rfl⟩ := hAV i x hx (hxPQ.elim (fun h' => hPV h') (fun h' => hQV h'))
    rcases hxPQ with hyP | hyQ
    · exact Or.inl (congrArg Subtype.val ((hends i y hy).1 ((hP'm y).2 hyP)))
    · exact Or.inr (congrArg Subtype.val ((hends i y hy).2 ((hQ'm y).2 hyQ)))
  · intro i x hx hxPQ hdeg
    refine hAloc i x hx (fun h' => hxPQ (Or.inl ?_)) (fun h' => hxPQ (Or.inr ?_)) hdeg
    · rw [h']
      exact (hP'm _).1 (hp i)
    · rw [h']
      exact (hQ'm _).1 (hq i)

end Menger1927
