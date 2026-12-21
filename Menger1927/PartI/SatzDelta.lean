module

public import ContinuumTheory
public import Menger1927.PartI.Delta.Graph
public import Menger1927.PartI.Delta.Pieces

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
  `exists_separating_pointPieces` (p. 102). They are proved from Satz δ on the graph of the space
  (`menger_graph`), through the disjoint arcs of `exists_disjoint_arcs`.
* `mem_pointPieces_iff`: in the space of an arc graph, the point-like pieces are the points of
  `P ∪ Q` and the vertices of degree `1` or more than `2`.
* `IsIrreduciblyNPointConnected.eq_union_iUnion_arcs`, `IsIrreduciblyNPointConnected.hasOrder_two`,
  `IsIrreduciblyNPointConnected.degree_eq`: an irreducibly `n`-point connected space of an arc graph
  is `P ∪ Q` with `n` disjoint arcs joining `P` and `Q`, its points outside `P ∪ Q` have order `2`,
  and its degree is `n`.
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

/-! ### Point-like pieces in the space of an arc graph -/

section Order

variable {Y : Type*} [TopologicalSpace Y]

private theorem orderLE_of_le {x : Y} {a b : ℕ} (h : OrderLE x a) (hab : a ≤ b) : OrderLE x b :=
  fun U hU => by
    obtain ⟨V, hVo, hxV, hVU, hcard⟩ := h U hU
    exact ⟨V, hVo, hxV, hVU, hcard.trans (by exact_mod_cast hab)⟩

private theorem eq_of_hasOrder {x : Y} {a b : ℕ} (ha : HasOrder x a) (hb : HasOrder x b) :
    a = b := by
  by_contra hne
  rcases lt_or_gt_of_ne hne with h | h
  · exact hb.2 a h ha.1
  · exact ha.2 b h hb.1

end Order

/-- The point-like pieces in the space of an arc graph are the points of `P ∪ Q` and the vertices
of degree `1` or more than `2`. A point of the space has the order of its degree
(`ArcGraph.hasOrder_degreeAt`): it is an end point exactly when it is a vertex of degree `1`, and a
branch point exactly when it is a vertex of degree more than `2`, since a point inside an edge has
order `2`. -/
theorem mem_pointPieces_iff (Γ : ArcGraph X) {P Q : Set X} {x : X} (hx : x ∈ Γ.space) :
    x ∈ pointPieces Γ.space P Q ↔
      x ∈ P ∪ Q ∨ (x ∈ Γ.V ∧ (Γ.degreeAt x = 1 ∨ 2 < Γ.degreeAt x)) := by
  have hord : HasOrder (⟨x, hx⟩ : Γ.space) (Γ.degreeAt x) := Γ.hasOrder_degreeAt ⟨x, hx⟩
  have key : (IsEndPoint (⟨x, hx⟩ : Γ.space) ∨ IsBranchPoint (⟨x, hx⟩ : Γ.space)) ↔
      (Γ.degreeAt x = 1 ∨ 2 < Γ.degreeAt x) := by
    constructor
    · rintro (h | h)
      · exact Or.inl (eq_of_hasOrder hord h)
      · exact Or.inr (lt_of_not_ge fun hle => h (orderLE_of_le hord.1 hle))
    · rintro (h | h)
      · left
        have h1 := hord
        rw [h] at h1
        exact h1
      · exact Or.inr (hord.2 2 h)
  have hV : x ∉ Γ.V → Γ.degreeAt x = 2 := fun h => by rw [ArcGraph.degreeAt, ite_eq_right h]
  constructor
  · rintro (h | ⟨hx', h⟩)
    · exact Or.inl h
    · have h' := key.1 h
      by_cases hxV : x ∈ Γ.V
      · exact Or.inr ⟨hxV, h'⟩
      · rw [hV hxV] at h'
        omega
  · rintro (h | ⟨-, h⟩)
    · exact Or.inl h
    · exact Or.inr ⟨hx, key.2 h⟩

/-- The point-like pieces in the space of an arc graph are points of `P ∪ Q` or vertices. -/
theorem pointPieces_subset (Γ : ArcGraph X) (P Q : Set X) :
    pointPieces Γ.space P Q ⊆ P ∪ Q ∪ Γ.V := by
  intro x hx
  by_cases hxK : x ∈ Γ.space
  · rcases (mem_pointPieces_iff Γ hxK).1 hx with h | ⟨h, -⟩
    · exact Or.inl h
    · exact Or.inr h
  · rcases hx with h | ⟨h, -⟩
    · exact Or.inl h
    · exact absurd h hxK

/-- `P ∪ Q` with pairwise disjoint arcs joining `P` and `Q`, each meeting `P ∪ Q` only in its ends,
is the space of the arc graph whose vertices are the points of `P ∪ Q` and whose edges are the
arcs; it is a neighbourhood in that space of each point of an arc outside `P ∪ Q`. -/
private theorem exists_arcGraph_of_arcs {P Q : Set X} (hP : P.Finite) (hQ : Q.Finite) {n : ℕ}
    {A : Fin n → Set X} {a b : Fin n → X} (hA : ∀ i, a i ∈ P ∧ b i ∈ Q ∧ IsArc (A i) (a i) (b i))
    (hdisj : Pairwise fun i j => Disjoint (A i) (A j))
    (hends : ∀ i, ∀ x ∈ A i, x ∈ P ∪ Q → x = a i ∨ x = b i) :
    ∃ Γ : ArcGraph X, Γ.space = P ∪ Q ∪ ⋃ i, A i ∧ (∀ x, x ∈ Γ.V ↔ x ∈ P ∪ Q) ∧
      ∀ i, ∀ x ∈ A i, x ∉ P ∪ Q → ∀ᶠ z in 𝓝 x, z ∈ P ∪ Q ∪ ⋃ i, A i → z ∈ A i := by
  classical
  set F : Finset X := hP.toFinset ∪ hQ.toFinset with hF
  have hFm : ∀ x, x ∈ F ↔ x ∈ P ∪ Q := fun x => by simp [hF]
  let Γ := ArcGraph.ofArcs F A a b (fun i => (hA i).2.2) (fun i => (hFm _).2 (Or.inl (hA i).1))
    (fun i => (hFm _).2 (Or.inr (hA i).2.1)) hdisj
    (fun i v hv hvi => hends i v hvi ((hFm v).1 hv))
  have hΓ : Γ.space = P ∪ Q ∪ ⋃ i, A i := by
    change ↑F ∪ ⋃ i, A i = P ∪ Q ∪ ⋃ i, A i
    congr 1
    ext x
    exact hFm x
  refine ⟨Γ, hΓ, hFm, fun i x hx hxPQ => ?_⟩
  rw [← hΓ]
  exact Γ.eventually_mem_edge (e := i) hx fun h => hxPQ ((hFm x).1 h)

/-- (`satz:delta`, p. 101, for an arc graph) Satz δ for the space of a graph realized by arcs
(`ArcGraph`), the vertices containing `P` and `Q`. An ordinary space is such a space once subdivided
at `P ∪ Q` (`IsOrdinaryCurve.exists_arcGraph`); the space of an arc graph may also have isolated
vertices, as the set `G_k` to which Satz δ is applied in the proof of Satz β. -/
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
      Function.Embedding.subtype_apply, mem_image, mem_ofPred_eq, Subtype.exists, exists_and_right,
      exists_eq_right]
    exact ⟨fun ⟨_, hx⟩ => hx, fun hx => ⟨hPV hx, hx⟩⟩
  have hmapQ : (Q'.map (Function.Embedding.subtype _) : Set X) = Q := by
    ext x
    simp only [hQ', Finset.coe_map, Finset.coe_filter, Finset.mem_univ, true_and,
      Function.Embedding.subtype_apply, mem_image, mem_ofPred_eq, Subtype.exists, exists_and_right,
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

/-- The arcs of `exists_disjoint_arcs` in an ordinary space `K`, with the graph of `K`: the
point-like pieces form a finite set and the connected pieces are finitely many; each arc contains
the connected piece of each of its points that is not a point-like piece, and it has such a point,
so that distinct arcs give distinct connected pieces. The connected pieces are finitely many
because the edges and the vertices of the graph, without the point-like pieces, are preconnected and
cover the complement of the point-like pieces (`surjective_connectedComponents_mk`); an arc contains
the connected pieces of its points because it is a neighbourhood in `K` of each of them
(`connectedComponentIn_subset_of_eventually`). -/
private theorem exists_arcs_connectedPieces {K P Q : Set X} (hK : IsOrdinaryCurve K)
    (hP : P.Finite) (hQ : Q.Finite) {n : ℕ} (h : IsNPointConnected K P Q n) :
    (pointPieces K P Q).Finite ∧ Finite (ConnectedComponents ↥(K \ pointPieces K P Q)) ∧
      ∃ A : Fin n → Set X, (∀ i, A i ⊆ K ∧ ∃ a ∈ P, ∃ b ∈ Q, IsArc (A i) a b) ∧
        Pairwise (fun i j => Disjoint (A i) (A j)) ∧
        (∀ i, ∀ x ∈ K \ pointPieces K P Q, x ∈ A i →
          connectedComponentIn (K \ pointPieces K P Q) x ⊆ A i) ∧
        ∃ y : Fin n → ↥(K \ pointPieces K P Q), (∀ i, (y i : X) ∈ A i) ∧
          Function.Injective fun i => ConnectedComponents.mk (y i) := by
  classical
  obtain ⟨Γ, hΓK, hPQV⟩ := hK.exists_arcGraph (hP.union hQ) (union_subset h.1 h.2.1)
  subst hΓK
  obtain ⟨A, a, b, hA, hdisj, -, hloc⟩ := exists_disjoint_arcs Γ
    (fun x hx => hPQV (Or.inl hx)) (fun x hx => hPQV (Or.inr hx)) h
  set W := pointPieces Γ.space P Q with hW
  have hWV : W ⊆ Γ.V := fun x hx =>
    (pointPieces_subset Γ P Q hx).elim (fun h' => hPQV h') id
  have hWfin : W.Finite := Γ.V.finite_toSet.subset hWV
  -- A point of the space that is not a point-like piece.
  have hnotW : ∀ x ∈ Γ.space \ W, x ∉ P ∪ Q ∧ (x ∈ Γ.V → Γ.degreeAt x ≤ 2) := by
    rintro x ⟨hx, hxW⟩
    rw [hW, mem_pointPieces_iff Γ hx] at hxW
    push Not at hxW
    exact ⟨hxW.1, fun hxV => by have := hxW.2 hxV; omega⟩
  have hlocF : ∀ i, ∀ x ∈ Γ.space \ W, x ∈ A i → ∀ᶠ z in 𝓝 x, z ∈ Γ.space \ W → z ∈ A i := by
    intro i x hx hxA
    obtain ⟨hxPQ, hdeg⟩ := hnotW x hx
    filter_upwards [hloc i x hxA hxPQ hdeg] with z hz hzF using hz hzF.1
  -- Each arc has a point that is not a point-like piece.
  have hy : ∀ i, ∃ y, y ∈ A i ∧ y ∉ W := by
    intro i
    have harc := (hA i).2.2.2
    obtain ⟨y, hy⟩ := closure_nonempty_iff.1 ⟨_,
      harc.isConnected.isPreconnected.subset_closure_sdiff
        ⟨_, harc.left_mem, _, harc.right_mem, harc.ne⟩ hWfin harc.left_mem⟩
    exact ⟨y, hy.1, hy.2⟩
  choose y hyA hyW using hy
  let y' : Fin n → ↥(Γ.space \ W) := fun i => ⟨y i, (hA i).1 (hyA i), hyW i⟩
  refine ⟨hWfin, ?_, A, fun i => ⟨(hA i).1, a i, (hA i).2.1, b i, (hA i).2.2.1, (hA i).2.2.2⟩,
    hdisj, fun i x _ hxA => connectedComponentIn_subset_of_eventually (hA i).2.2.2.isClosed hxA
      (hlocF i), y', hyA,
    injective_connectedComponents_mk (y := y') (fun i => (hA i).2.2.2.isClosed) hdisj hlocF hyA⟩
  -- The edges and the vertices without the point-like pieces.
  have hedge : ∀ e, Γ.edge e \ W = Γ.edge e \ (W ∩ {Γ.src e, Γ.tgt e}) := by
    intro e
    ext x
    constructor
    · rintro ⟨hx, hxW⟩
      exact ⟨hx, fun h' => hxW h'.1⟩
    · rintro ⟨hx, hxW⟩
      refine ⟨hx, fun h' => hxW ⟨h', ?_⟩⟩
      rcases Γ.eq_of_mem_edge e x (hWV h') hx with h'' | h''
      · exact Or.inl h''
      · exact Or.inr h''
  let S : Fin Γ.m ⊕ Γ.V → Set X := Sum.elim (fun e => Γ.edge e \ W) (fun v => {(v : X)} \ W)
  have hSpre : ∀ j, IsPreconnected (S j) := by
    rintro (e | v)
    · change IsPreconnected (Γ.edge e \ W)
      rw [hedge e]
      exact (Γ.isArc e).isPreconnected_diff inter_subset_right
    · exact (subsingleton_singleton.anti sdiff_subset).isPreconnected
  have hSF : ∀ j, S j ⊆ Γ.space \ W := by
    rintro (e | v) x ⟨hx, hxW⟩
    · exact ⟨Γ.edge_subset_space e hx, hxW⟩
    · exact ⟨Or.inl ((mem_singleton_iff.1 hx) ▸ v.2), hxW⟩
  have hz : ∀ j : {j // (S j).Nonempty}, ∃ z : ↥(Γ.space \ W), (z : X) ∈ S j.1 := fun j =>
    ⟨⟨j.2.some, hSF j.1 j.2.some_mem⟩, j.2.some_mem⟩
  choose z hzS using hz
  refine Finite.of_surjective _ (surjective_connectedComponents_mk
    (S := fun j : {j // (S j).Nonempty} => S j.1) (fun j => hSpre j.1) (fun j => hSF j.1) ?_ hzS)
  rintro x ⟨hx, hxW⟩
  rcases hx with hxV | hx
  · exact mem_iUnion.2 ⟨⟨Sum.inr ⟨x, hxV⟩, x, rfl, hxW⟩, rfl, hxW⟩
  · obtain ⟨e, hxe⟩ := mem_iUnion.1 hx
    exact mem_iUnion.2 ⟨⟨Sum.inl e, x, hxe, hxW⟩, hxe, hxW⟩

/-- (`delta:base-ge`, p. 101) "Man zeigt leicht, dass der Grad jedes zwischen zwei Mengen `P` und
`Q` `n`-punktig zusammenhängenden Raumes `≥ n` ist". Menger gives no argument. Departure from the
paper, whose induction uses the claim: the induction runs on graphs, with `card_edgeFinset_ge` for
this step, and the claim on spaces is derived from its result. Satz δ on the graph
of `K` gives `n` disjoint arcs joining `P` and `Q` (`exists_disjoint_arcs`); each contains a point
that is not a point-like piece, and with it the whole connected piece of that point, so that
distinct arcs give distinct connected pieces; and the connected pieces are finitely many, since the
edges and the vertices of the graph of `K`, without the point-like pieces, are preconnected and
cover them. -/
theorem n_le_degree {K P Q : Set X} (hK : IsOrdinaryCurve K) (hP : P.Finite) (hQ : Q.Finite)
    {n : ℕ} (h : IsNPointConnected K P Q n) : n ≤ degree K P Q := by
  obtain ⟨-, hfin, A, -, -, -, y, -, hinj⟩ := exists_arcs_connectedPieces hK hP hQ h
  have := Nat.card_le_card_of_injective _ hinj
  rw [Nat.card_fin] at this
  exact this

/-- (`delta:base-eq`, p. 101) "... und dass jeder zwischen `P` und `Q` `n`-punktig zusammenhängende
Raum vom Grad `n` aus `n` paarweise fremden Bögen zwischen `P` und `Q` besteht": such a space is the
union of `n` pairwise disjoint arcs joining `P` and `Q`. Menger gives no argument. Departure from
the paper as in `n_le_degree`; the step of the induction is `exists_paths_of_card_edgeFinset_eq`.
The `n` disjoint arcs of `n_le_degree` contain distinct connected pieces; when there are exactly `n`
connected pieces, each lies on one of the arcs, and so does each point of `K`, as a limit of points
of connected pieces. -/
theorem eq_iUnion_arcs_of_degree_eq {K P Q : Set X} (hK : IsOrdinaryCurve K) (hP : P.Finite)
    (hQ : Q.Finite) {n : ℕ} (h : IsNPointConnected K P Q n) (hdeg : degree K P Q = n) :
    ∃ A : Fin n → Set X, (∀ i, ∃ a ∈ P, ∃ b ∈ Q, IsArc (A i) a b) ∧
      Pairwise (fun i j => Disjoint (A i) (A j)) ∧ K = ⋃ i, A i := by
  obtain ⟨hWfin, hfin, A, hA, hdisj, hcomp, y, hyA, hinj⟩ :=
    exists_arcs_connectedPieces hK hP hQ h
  have hbij := hinj.bijective_of_nat_card_le (by rw [Nat.card_fin]; exact hdeg.le)
  -- Every point that is not a point-like piece lies on an arc.
  have hF : K \ pointPieces K P Q ⊆ ⋃ i, A i := by
    intro z hz
    obtain ⟨i, hi⟩ := hbij.2 (ConnectedComponents.mk ⟨z, hz⟩)
    exact mem_iUnion.2 ⟨i, hcomp i _ (y i).2 (hyA i)
      (ConnectedComponents.mk_eq_mk_iff_mem_connectedComponentIn.1 hi.symm)⟩
  have hclosed : IsClosed (⋃ i, A i) := isClosed_iUnion_of_finite fun i => by
    obtain ⟨-, a, -, b, -, hab⟩ := hA i
    exact hab.isClosed
  refine ⟨A, fun i => (hA i).2, hdisj, Subset.antisymm ?_ (iUnion_subset fun i => (hA i).1)⟩
  -- Every point of `K` lies on an arc of `K`, and is a limit of points that are not point-like
  -- pieces.
  obtain ⟨m, B, c, d, hB, hKB, -⟩ := hK
  intro x hx
  rw [hKB] at hx
  obtain ⟨j, hxj⟩ := mem_iUnion.1 hx
  refine closure_minimal (fun z (hz : z ∈ B j \ pointPieces K P Q) => hF ⟨?_, hz.2⟩) hclosed
    ((hB j).isConnected.isPreconnected.subset_closure_sdiff
      ⟨c j, (hB j).left_mem, d j, (hB j).right_mem, (hB j).ne⟩ hWfin hxj)
  rw [hKB]
  exact mem_iUnion.2 ⟨j, hz.1⟩

/-- (`delta:irreducible`, p. 101) "Man kann aus `K` offenbar einen zwischen `P` und `Q`
irreduzibel `n`-punktig zusammenhängenden Teil herausgreifen": a part `K'` of `K` that is
`n`-point connected between `P` and `Q` while no proper subset of it is. The part is the space of a
graph realized by arcs (`ArcGraph`), which may have isolated vertices: points of `P ∪ Q` that no arc
of an irreducible part needs stay in it as isolated points (for `n = 1`, `P` of two points and `Q`
of one, and `K` two arcs from the points of `P` to the point of `Q`, every irreducible part is one
arc and the other point of `P`), so it need not be an ordinary space; Menger's induction runs over
such spaces. Menger gives no argument. Departure from the paper as in `n_le_degree`; the step of
the induction is `exists_irreducible`. The part taken here is `P ∪ Q` with the `n` disjoint arcs
that Satz δ on the graph of `K` gives (`exists_disjoint_arcs`), each meeting `P ∪ Q` only in its
ends: it is irreducibly `n`-point connected (`isIrreduciblyNPointConnected_union_iUnion_arcs`). -/
theorem exists_irreducible_part {K P Q : Set X} (hK : IsOrdinaryCurve K) (hP : P.Finite)
    (hQ : Q.Finite) {n : ℕ} (h : IsNPointConnected K P Q n) :
    ∃ K' ⊆ K, (∃ Γ : ArcGraph X, Γ.space = K') ∧ IsIrreduciblyNPointConnected K' P Q n := by
  obtain ⟨Γ, hΓK, hPQV⟩ := hK.exists_arcGraph (hP.union hQ) (union_subset h.1 h.2.1)
  subst hΓK
  obtain ⟨A, a, b, hA, hdisj, hends, -⟩ := exists_disjoint_arcs Γ
    (fun x hx => hPQV (Or.inl hx)) (fun x hx => hPQV (Or.inr hx)) h
  obtain ⟨Γ', hΓ', -, -⟩ := exists_arcGraph_of_arcs hP hQ (fun i => (hA i).2) hdisj hends
  exact ⟨P ∪ Q ∪ ⋃ i, A i, union_subset (union_subset h.1 h.2.1) (iUnion_subset fun i => (hA i).1),
    ⟨Γ', hΓ'⟩, isIrreduciblyNPointConnected_union_iUnion_arcs hP hQ h.2.2.1
      (fun i => (hA i).2.2.2) (fun i => (hA i).2.1) (fun i => (hA i).2.2.1) hdisj hends⟩

/-- An irreducibly `n`-point connected space of an arc graph is `P ∪ Q` with `n` pairwise disjoint
arcs, each joining a point of `P` and a point of `Q` and meeting `P ∪ Q` only in its ends. Satz δ
on the graph, its edges subdivided at the points of `P ∪ Q`, gives such arcs in the space
(`exists_disjoint_arcs`); their union with `P ∪ Q` is `n`-point connected
(`isNPointConnected_of_disjoint_arcs`), so that by irreducibility it is the whole space. -/
theorem IsIrreduciblyNPointConnected.eq_union_iUnion_arcs {K P Q : Set X}
    (hK : ∃ Γ : ArcGraph X, Γ.space = K) (hP : P.Finite) (hQ : Q.Finite) {n : ℕ}
    (h : IsIrreduciblyNPointConnected K P Q n) :
    ∃ (A : Fin n → Set X) (a b : Fin n → X), (∀ i, a i ∈ P ∧ b i ∈ Q ∧ IsArc (A i) (a i) (b i)) ∧
      Pairwise (fun i j => Disjoint (A i) (A j)) ∧
      (∀ i, ∀ x ∈ A i, x ∈ P ∪ Q → x = a i ∨ x = b i) ∧ K = P ∪ Q ∪ ⋃ i, A i := by
  obtain ⟨Γ, rfl⟩ := hK
  obtain ⟨Γ', hΓ', hPQV⟩ :=
    Γ.exists_subdivide_finite (hP.union hQ) (union_subset h.1.1 h.1.2.1)
  rw [← hΓ'] at h ⊢
  obtain ⟨A, a, b, hA, hdisj, hends, -⟩ := exists_disjoint_arcs Γ'
    (fun x hx => hPQV (Or.inl hx)) (fun x hx => hPQV (Or.inr hx)) h.1
  refine ⟨A, a, b, fun i => (hA i).2, hdisj, hends, ?_⟩
  have hsub : P ∪ Q ∪ ⋃ i, A i ⊆ Γ'.space :=
    union_subset (union_subset h.1.1 h.1.2.1) (iUnion_subset fun i => (hA i).1)
  by_contra hne
  exact h.2 _ (hsub.ssubset_of_ne (Ne.symm hne)) (isNPointConnected_of_disjoint_arcs hP hQ
    h.1.2.2.1 (fun x hx => Or.inl (Or.inl hx)) (fun x hx => Or.inl (Or.inr hx))
    (fun i => (hA i).2.2.2) (fun i => (hA i).2.1) (fun i => (hA i).2.2.1)
    (fun i x hx => Or.inr (mem_iUnion.2 ⟨i, hx⟩)) hdisj)

/-- In an irreducibly `n`-point connected space of an arc graph, every point outside `P ∪ Q` has
order `2`: the space is the space of the arc graph whose vertices are the points of `P ∪ Q` and
whose edges are the arcs of `IsIrreduciblyNPointConnected.eq_union_iUnion_arcs`, and the point lies
inside an edge. -/
theorem IsIrreduciblyNPointConnected.hasOrder_two {K P Q : Set X}
    (hK : ∃ Γ : ArcGraph X, Γ.space = K) (hP : P.Finite) (hQ : Q.Finite) {n : ℕ}
    (h : IsIrreduciblyNPointConnected K P Q n) {x : X} (hx : x ∈ K) (hxPQ : x ∉ P ∪ Q) :
    HasOrder (⟨x, hx⟩ : K) 2 := by
  obtain ⟨A, a, b, hA, hdisj, hends, hKeq⟩ :=
    IsIrreduciblyNPointConnected.eq_union_iUnion_arcs hK hP hQ h
  obtain ⟨Γ, hΓ, hΓV, -⟩ := exists_arcGraph_of_arcs hP hQ hA hdisj hends
  rw [← hKeq] at hΓ
  subst hΓ
  have hord : HasOrder (⟨x, hx⟩ : Γ.space) (Γ.degreeAt x) := Γ.hasOrder_degreeAt ⟨x, hx⟩
  rwa [ArcGraph.degreeAt, ite_eq_right fun h' => hxPQ ((hΓV x).1 h')] at hord

/-- The degree of an irreducibly `n`-point connected space of an arc graph is `n`: its point-like
pieces in it are the points of `P ∪ Q` (`IsIrreduciblyNPointConnected.hasOrder_two`), and its
connected pieces are the `n` arcs of `IsIrreduciblyNPointConnected.eq_union_iUnion_arcs` without
their ends, each preconnected and a neighbourhood in the space of each of its points. -/
theorem IsIrreduciblyNPointConnected.degree_eq {K P Q : Set X}
    (hK : ∃ Γ : ArcGraph X, Γ.space = K) (hP : P.Finite) (hQ : Q.Finite) {n : ℕ}
    (h : IsIrreduciblyNPointConnected K P Q n) : degree K P Q = n := by
  classical
  obtain ⟨A, a, b, hA, hdisj, hends, hKeq⟩ :=
    IsIrreduciblyNPointConnected.eq_union_iUnion_arcs hK hP hQ h
  obtain ⟨-, -, -, hloc⟩ := exists_arcGraph_of_arcs hP hQ hA hdisj hends
  rw [← hKeq] at hloc
  -- The complement of the point-like pieces is the complement of `P ∪ Q`.
  have hF : ∀ x, x ∈ K \ pointPieces K P Q ↔ x ∈ K ∧ x ∉ P ∪ Q := by
    intro x
    constructor
    · rintro ⟨hxK, hxW⟩
      exact ⟨hxK, fun h' => hxW (Or.inl h')⟩
    · rintro ⟨hxK, hxPQ⟩
      refine ⟨hxK, ?_⟩
      rintro (h' | ⟨hx', h'⟩)
      · exact hxPQ h'
      · have h2 := IsIrreduciblyNPointConnected.hasOrder_two hK hP hQ h hx' hxPQ
        rcases h' with h' | h'
        · exact absurd (eq_of_hasOrder h' h2) (by norm_num)
        · exact h' h2.1
  have hpiece : ∀ i, A i \ {a i, b i} ⊆ K \ pointPieces K P Q := by
    rintro i x ⟨hxA, hxab⟩
    refine (hF x).2 ⟨?_, fun hxPQ => hxab ?_⟩
    · rw [hKeq]
      exact Or.inr (mem_iUnion.2 ⟨i, hxA⟩)
    · rcases hends i x hxA hxPQ with rfl | rfl
      · exact Or.inl rfl
      · exact Or.inr rfl
  have hy : ∀ i, (A i \ {a i, b i}).Nonempty := by
    intro i
    have harc := (hA i).2.2
    exact closure_nonempty_iff.1 ⟨_, harc.isConnected.isPreconnected.subset_closure_sdiff
      ⟨_, harc.left_mem, _, harc.right_mem, harc.ne⟩ (toFinite _) harc.left_mem⟩
  let y : Fin n → ↥(K \ pointPieces K P Q) := fun i => ⟨(hy i).some, hpiece i (hy i).some_mem⟩
  have hyA : ∀ i, (y i : X) ∈ A i := fun i => (hy i).some_mem.1
  have hinj : Function.Injective fun i => ConnectedComponents.mk (y i) :=
    injective_connectedComponents_mk (fun i => (hA i).2.2.isClosed) hdisj
      (fun i x hx hxA => by
        filter_upwards [hloc i x hxA ((hF x).1 hx).2] with z hz hzF using hz hzF.1) hyA
  have hsurj : Function.Surjective fun i => ConnectedComponents.mk (y i) := by
    refine surjective_connectedComponents_mk (S := fun i => A i \ {a i, b i})
      (fun i => (hA i).2.2.isPreconnected_diff_pair) hpiece ?_ fun i => (hy i).some_mem
    intro x hx
    obtain ⟨hxK, hxPQ⟩ := (hF x).1 hx
    rw [hKeq] at hxK
    rcases hxK with h' | h'
    · exact absurd h' hxPQ
    · obtain ⟨i, hxi⟩ := mem_iUnion.1 h'
      refine mem_iUnion.2 ⟨i, hxi, ?_⟩
      rintro (rfl | rfl)
      · exact hxPQ (Or.inl (hA i).1)
      · exact hxPQ (Or.inr (hA i).2.1)
  unfold degree
  rw [← Nat.card_eq_of_bijective _ ⟨hinj, hsurj⟩, Nat.card_fin]

/-- (`delta:s`, p. 102) "Offenbar enthält dann `K'` ein punktförmiges Stück `s`, welches in der
Menge `P + Q` nicht enthalten ist": an irreducibly `n`-point connected space of degree greater
than `n`, the space of a graph realized by arcs as the irreducible part of `delta:irreducible` is,
has a point-like piece outside `P ∪ Q`. Once Satz δ is proved, an irreducible part has degree
`n` (`IsIrreduciblyNPointConnected.degree_eq`), so the claim speaks of a case that cannot occur; it
matters only inside Menger's induction, which the formalization runs on graphs
(`exists_vertex_not_mem` and `exists_separating` in `Menger1927.PartI.Delta.Graph`). -/
theorem exists_pointPiece_not_mem {K P Q : Set X} (hK : ∃ Γ : ArcGraph X, Γ.space = K)
    (hP : P.Finite)
    (hQ : Q.Finite) {n : ℕ} (h : IsIrreduciblyNPointConnected K P Q n) (hdeg : n < degree K P Q) :
    ∃ s ∈ pointPieces K P Q, s ∉ P ∪ Q := by
  have := IsIrreduciblyNPointConnected.degree_eq hK hP hQ h
  omega

set_option linter.unusedVariables false in
/-- (`delta:S`, p. 102) "In `K' - s` sind `n - 1` Punkte und daher auch `n - 1` punktförmige
Stücke `s₂, s₃, ..., sₙ` enthalten, so dass `P` und `Q` durch die Menge `S = {s, s₂, ..., sₙ}`
getrennt sind": for a point-like piece `s` outside `P ∪ Q` of an irreducibly `n`-point connected
space (`n ≥ 1`), the space of a graph realized by arcs, a set of `n` point-like pieces containing
`s` separates `P` and `Q`. Once Satz δ is proved, an irreducible part has degree `n` and no
point-like piece outside `P ∪ Q`, its points outside `P ∪ Q` having order `2`
(`IsIrreduciblyNPointConnected.hasOrder_two`), so the claim speaks of a case that cannot occur; it
matters only inside Menger's induction, which the formalization runs on graphs
(`exists_vertex_not_mem` and `exists_separating` in `Menger1927.PartI.Delta.Graph`). -/
theorem exists_separating_pointPieces {K P Q : Set X} (hK : ∃ Γ : ArcGraph X, Γ.space = K)
    (hP : P.Finite)
    (hQ : Q.Finite) {n : ℕ} (hn : 1 ≤ n) (h : IsIrreduciblyNPointConnected K P Q n) {s : X}
    (hs : s ∈ pointPieces K P Q) (hsPQ : s ∉ P ∪ Q) :
    ∃ S : Finset X, s ∈ S ∧ S.card = n ∧ ↑S ⊆ pointPieces K P Q ∧ SeparatesIn K S P Q := by
  exfalso
  rcases hs with h' | ⟨hsK, h'⟩
  · exact hsPQ h'
  · have h2 := IsIrreduciblyNPointConnected.hasOrder_two hK hP hQ h hsK hsPQ
    rcases h' with h' | h'
    · exact absurd (eq_of_hasOrder h' h2) (by norm_num)
    · exact h' h2.1

end Menger1927
