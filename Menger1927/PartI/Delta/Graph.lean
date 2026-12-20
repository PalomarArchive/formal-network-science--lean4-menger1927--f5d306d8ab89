module

public import Menger1927.Basic.Combinatorics.SimpleGraph.Konig

/-! # Satz δ on the graph of an ordinary space: Menger's induction on the degree

An ordinary one-dimensional space `K` with finite sets `P` and `Q` is represented by a finite simple
graph: its vertices are the end points of the arcs of `K` (after `K` is subdivided at the points
of `P ∪ Q`), and two vertices are adjacent when an arc of `K` joins them
(`ArcGraph.toSimpleGraph` in `ContinuumTheory`). A set `T` of vertices separates `P` and `Q`
(`GraphSeparates`) when no walk from `P \ T` to `Q \ T` avoids `T`, and the graph is `n`-connected
between `P` and `Q` (`IsNConnectedBetween`) when no set of fewer than `n` vertices separates them.

Menger's proof of Satz δ (pp. 101-102) is an induction on the degree, the number of connected
pieces of `K`; here it is the induction on the number of edges of the graph, whose edges subdivide
Menger's connected pieces. Its steps:

* `card_edgeFinset_ge` (`delta:base-ge`) and `exists_paths_of_card_edgeFinset_eq` (`delta:base-eq`):
  the graph has at least `n` edges, and with exactly `n` edges it consists of `n` disjoint edges
  joining `P` and `Q`;
* `exists_irreducible` (`delta:irreducible`): a subgraph that is `n`-connected between `P` and `Q`
  while no subgraph with an edge fewer is;
* `exists_vertex_not_mem` (`delta:s`): an irreducible graph with more than `n` edges has a vertex
  outside `P ∪ Q` with an edge. Menger writes "offenbar"; when every vertex with an edge lies in
  `P ∪ Q` the graph is bipartite between `P` and `Q`, and the claim is Kőnig's theorem
  (`SimpleGraph.exists_disjoint_edges_of_forall_card_lt`): see the report, E-item on `delta:s`;
* `exists_separating` (`delta:S`): a separating set of `n` vertices containing that vertex `s`;
* `sideGraph_isNConnectedBetween` (`delta:K1-conn`) and `sideGraph_lt` (`delta:K1-deg`): the
  split along the separating set `S` into the graph on the side of `P` (`sideGraph`, on the side
  `reachSide`), which reaches the vertices of `S \ P`, and the graph on the side of `Q` (on the
  side `otherSide`), which reaches the vertices of `S \ Q`; the first is `(n - |S ∩ P|)`-connected
  between `P \ S` and `S \ P`, the second `(n - |S ∩ Q|)`-connected between `Q \ S` and `S \ Q`,
  and each has fewer edges;
* `hasDisjointPaths_of_sides` (`delta:combine`): the combination of their paths, and
  `hasDisjointPaths_of_separating`, the inductive step that puts the split and the combination
  together.

`menger_graph`: a finite simple graph `n`-connected between disjoint `P` and `Q` has `n` vertex
disjoint paths joining `P` and `Q`.
-/

@[expose] public section

open Finset SimpleGraph

namespace Menger1927

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- The set `T` separates `P` and `Q` in the graph `G`: every walk from a vertex of `P \ T` to a
vertex of `Q \ T` passes through a vertex of `T`. -/
def GraphSeparates (G : SimpleGraph V) (T P Q : Finset V) : Prop :=
  ∀ p ∈ P, p ∉ T → ∀ q ∈ Q, q ∉ T → ∀ w : G.Walk p q, ∃ v ∈ w.support, v ∈ T

/-- The graph `G` is `n`-connected between `P` and `Q`: no set of fewer than `n` vertices separates
`P` and `Q`. -/
def IsNConnectedBetween (G : SimpleGraph V) (P Q : Finset V) (n : ℕ) : Prop :=
  ∀ T : Finset V, T.card < n → ¬ GraphSeparates G T P Q

/-- `n` vertex disjoint paths joining `P` and `Q` in `G`: paths `w i` from `u i ∈ P` to
`v i ∈ Q`, whose vertex sets are pairwise disjoint. -/
def HasDisjointPaths (G : SimpleGraph V) (P Q : Finset V) (n : ℕ) : Prop :=
  ∃ (u v : Fin n → V) (w : ∀ i, G.Walk (u i) (v i)), (∀ i, u i ∈ P ∧ v i ∈ Q ∧ (w i).IsPath) ∧
    ∀ i j, i ≠ j → Disjoint (w i).support.toFinset (w j).support.toFinset

/-! ### Walks that avoid a set of vertices -/

section Walks

variable {G H : SimpleGraph V}

omit [Fintype V] in
/-- A walk that meets a set `S` has a prefix that ends at a vertex of `S` and meets `S` nowhere
else: every dart of the prefix starts outside `S`. -/
theorem exists_prefix_first_mem (S : Finset V) {u v : V} (w : G.Walk u v) :
    (∃ y ∈ w.support, y ∈ S) →
      ∃ x ∈ S, ∃ w' : G.Walk u x, w'.support ⊆ w.support ∧ ∀ d ∈ w'.darts, d.fst ∉ S := by
  induction w with
  | nil =>
    rintro ⟨y, hy, hyS⟩
    rw [Walk.support_nil, List.mem_singleton] at hy
    subst hy
    exact ⟨y, hyS, .nil, List.Subset.refl _, by simp⟩
  | @cons u c v hadj w ih =>
    rintro ⟨y, hy, hyS⟩
    by_cases huS : u ∈ S
    · exact ⟨u, huS, .nil, by simp, by simp⟩
    rw [Walk.support_cons, List.mem_cons] at hy
    rcases hy with rfl | hy
    · exact absurd hyS huS
    obtain ⟨x, hxS, w', hsub, hd⟩ := ih ⟨y, hy, hyS⟩
    refine ⟨x, hxS, .cons hadj w', ?_, ?_⟩
    · rw [Walk.support_cons, Walk.support_cons]
      exact List.cons_subset_cons _ hsub
    · intro d hd'
      rw [Walk.darts_cons, List.mem_cons] at hd'
      rcases hd' with rfl | hd'
      · exact huS
      · exact hd d hd'

omit [Fintype V] [DecidableEq V] in
/-- Both ends of an edge of a walk lie on the walk. -/
theorem mem_support_of_mem_edges {u v : V} (w : G.Walk u v) {e : Sym2 V} (he : e ∈ w.edges)
    {y : V} (hy : y ∈ e) : y ∈ w.support := by
  obtain ⟨d, hd, rfl⟩ := List.mem_map.1 he
  rcases Sym2.mem_iff.1 hy with rfl | rfl
  · exact w.dart_fst_mem_support_of_mem_darts hd
  · exact w.dart_snd_mem_support_of_mem_darts hd

omit [Fintype V] [DecidableEq V] in
/-- A walk between distinct vertices begins with an edge. -/
theorem exists_adj_of_ne {u v : V} (w : G.Walk u v) (h : u ≠ v) :
    ∃ x, G.Adj u x ∧ x ∈ w.support ∧ s(u, x) ∈ w.edges := by
  cases w with
  | nil => exact absurd rfl h
  | cons hadj w' => exact ⟨_, hadj, by simp, by simp⟩

omit [Fintype V] [DecidableEq V] in
/-- If every vertex of a walk that follows an edge of `H` satisfies `R`, and the first one does,
then every vertex of the walk does. -/
theorem forall_mem_support_of_adj {R : V → Prop} (hR : ∀ x y, H.Adj x y → R y) {u v : V}
    (w : H.Walk u v) : R u → ∀ y ∈ w.support, R y := by
  induction w with
  | nil => intro hu y hy; rw [Walk.support_nil, List.mem_singleton] at hy; exact hy ▸ hu
  | @cons u c v hadj w ih =>
    intro hu y hy
    rw [Walk.support_cons, List.mem_cons] at hy
    rcases hy with rfl | hy
    · exact hu
    · exact ih (hR _ _ hadj) y hy

omit [Fintype V] [DecidableEq V] in
/-- Walking from a vertex of `K` along darts that start outside `S`, where `K` is closed under
the edges that lead out of `S`, every dart starts in `K`. -/
theorem darts_fst_mem_of_closed {K : Set V} {S : Finset V}
    (hK : ∀ a c, a ∈ K → G.Adj a c → c ∉ S → c ∈ K) {u v : V} (w : G.Walk u v) :
    u ∈ K → (∀ d ∈ w.darts, d.fst ∉ S) → ∀ d ∈ w.darts, d.fst ∈ K := by
  induction w with
  | nil => intro _ _ d hd; simp at hd
  | @cons u c v hadj w ih =>
    intro hu hd d hd'
    rw [Walk.darts_cons, List.mem_cons] at hd'
    rcases hd' with rfl | hd'
    · exact hu
    have hc : c ∈ K := by
      cases w with
      | nil => simp at hd'
      | cons hadj' w' =>
        exact hK u c hu hadj (hd ⟨(c, _), hadj'⟩ (by simp))
    exact ih hc (fun d' hd'' => hd d' (by rw [Walk.darts_cons]; exact List.mem_cons_of_mem _ hd''))
      d hd'

end Walks

/-! ### Separation and connectivity -/

section Separation

variable {G H : SimpleGraph V} {T P Q : Finset V} {n : ℕ}

omit [Fintype V] [DecidableEq V] in
/-- A set that does not separate `P` and `Q` is avoided by a walk from `P` to `Q`. -/
theorem exists_walk_of_not_graphSeparates (h : ¬ GraphSeparates G T P Q) :
    ∃ p ∈ P, p ∉ T ∧ ∃ q ∈ Q, q ∉ T ∧ ∃ w : G.Walk p q, ∀ y ∈ w.support, y ∉ T := by
  unfold GraphSeparates at h
  push Not at h
  exact h

omit [Fintype V] [DecidableEq V] in
/-- A walk from `P` to `Q` that avoids `T` shows that `T` does not separate `P` and `Q`. -/
theorem not_graphSeparates_of_walk {p q : V} (hp : p ∈ P) (hpT : p ∉ T) (hq : q ∈ Q)
    (hqT : q ∉ T) (w : G.Walk p q) (hw : ∀ y ∈ w.support, y ∉ T) : ¬ GraphSeparates G T P Q :=
  fun h => by
    obtain ⟨y, hy, hyT⟩ := h p hp hpT q hq hqT w
    exact hw y hy hyT

omit [Fintype V] [DecidableEq V] in
/-- Every set of fewer than `n` vertices is avoided by a walk from `P` to `Q` in a graph that is
`n`-connected between `P` and `Q`. -/
theorem IsNConnectedBetween.exists_walk (h : IsNConnectedBetween G P Q n) (hT : T.card < n) :
    ∃ p ∈ P, p ∉ T ∧ ∃ q ∈ Q, q ∉ T ∧ ∃ w : G.Walk p q, ∀ y ∈ w.support, y ∉ T :=
  exists_walk_of_not_graphSeparates (h T hT)

omit [Fintype V] [DecidableEq V] in
/-- Separation is symmetric in `P` and `Q`. -/
theorem GraphSeparates.symm (h : GraphSeparates G T P Q) : GraphSeparates G T Q P := by
  intro q hq hqT p hp hpT w
  obtain ⟨y, hy, hyT⟩ := h p hp hpT q hq hqT w.reverse
  exact ⟨y, by simpa using hy, hyT⟩

omit [Fintype V] [DecidableEq V] in
/-- `n`-connectivity is symmetric in `P` and `Q`. -/
theorem IsNConnectedBetween.symm (h : IsNConnectedBetween G P Q n) :
    IsNConnectedBetween G Q P n :=
  fun T hT hsep => h T hT hsep.symm

omit [Fintype V] [DecidableEq V] in
/-- A set that separates `P` and `Q` in a graph separates them in each of its subgraphs. -/
theorem GraphSeparates.anti (hGH : G ≤ H) (h : GraphSeparates H T P Q) :
    GraphSeparates G T P Q := by
  intro p hp hpT q hq hqT w
  obtain ⟨y, hy, hyT⟩ := h p hp hpT q hq hqT (w.mapLe hGH)
  exact ⟨y, by simpa using hy, hyT⟩

omit [Fintype V] [DecidableEq V] in
/-- `n`-connectivity passes from a graph to the graphs that contain it. -/
theorem IsNConnectedBetween.mono (hGH : G ≤ H) (h : IsNConnectedBetween G P Q n) :
    IsNConnectedBetween H P Q n :=
  fun T hT hsep => h T hT (hsep.anti hGH)

omit [Fintype V] in
/-- Disjoint paths of a graph are disjoint paths of each graph that contains it. -/
theorem HasDisjointPaths.mono (hGH : G ≤ H) (h : HasDisjointPaths G P Q n) :
    HasDisjointPaths H P Q n := by
  obtain ⟨u, v, w, hw, hdisj⟩ := h
  refine ⟨u, v, fun i => (w i).mapLe hGH, fun i => ⟨(hw i).1, (hw i).2.1, (hw i).2.2.mapLe hGH⟩,
    fun i j hij => ?_⟩
  simpa using hdisj i j hij

omit [Fintype V] in
/-- There are always `0` disjoint paths. -/
theorem hasDisjointPaths_zero (G : SimpleGraph V) (P Q : Finset V) : HasDisjointPaths G P Q 0 :=
  ⟨Fin.elim0, Fin.elim0, fun i => i.elim0, fun i => i.elim0, fun i => i.elim0⟩

omit [Fintype V] in
/-- A set of fewer than `n` vertices misses one of `n` disjoint paths, so a graph with `n`
disjoint paths joining `P` and `Q` is `n`-connected between `P` and `Q`. -/
theorem HasDisjointPaths.isNConnectedBetween (h : HasDisjointPaths G P Q n) :
    IsNConnectedBetween G P Q n := by
  obtain ⟨u, v, w, hw, hdisj⟩ := h
  intro T hT hsep
  have hmeet : ∀ i, ∃ y ∈ (w i).support, y ∈ T := by
    intro i
    by_cases hu : u i ∈ T
    · exact ⟨u i, (w i).start_mem_support, hu⟩
    by_cases hv : v i ∈ T
    · exact ⟨v i, (w i).end_mem_support, hv⟩
    exact hsep (u i) (hw i).1 hu (v i) (hw i).2.1 hv (w i)
  choose f hf hfT using hmeet
  have hcard : (univ : Finset (Fin n)).card ≤ T.card := by
    refine card_le_card_of_injOn f (fun i _ => mem_coe.2 (hfT i)) ?_
    intro i _ j _ hij
    by_contra hne
    exact Finset.disjoint_left.1 (hdisj i j hne) (List.mem_toFinset.2 (hf i))
      (List.mem_toFinset.2 (hij ▸ hf j))
  rw [card_univ, Fintype.card_fin] at hcard
  omega

omit [Fintype V] in
/-- `n` pairwise disjoint edges joining `P` and `Q` are `n` disjoint paths. -/
theorem hasDisjointPaths_of_edges (hPQ : Disjoint P Q) {u v : Fin n → V}
    (huv : ∀ i, u i ∈ P ∧ v i ∈ Q ∧ G.Adj (u i) (v i)) (hu : Function.Injective u)
    (hv : Function.Injective v) : HasDisjointPaths G P Q n := by
  refine ⟨u, v, fun i => (huv i).2.2.toWalk,
    fun i => ⟨(huv i).1, (huv i).2.1, (huv i).2.2.isPath_toWalk⟩, fun i j hij => ?_⟩
  rw [Finset.disjoint_left]
  intro y hyi hyj
  rw [List.mem_toFinset, Adj.support_toWalk, List.mem_pair] at hyi hyj
  rcases hyi with rfl | rfl <;> rcases hyj with h | h
  · exact hij (hu h)
  · exact Finset.disjoint_left.1 hPQ (huv i).1 (h ▸ (huv j).2.1)
  · exact Finset.disjoint_left.1 hPQ (h ▸ (huv j).1) (huv i).2.1
  · exact hij (hv h)

omit [Fintype V] in
/-- A set of at most `|E|` vertices that meets each edge of a finite set `E` of edges: one end
of each. -/
theorem exists_cover (E : Finset (Sym2 V)) :
    ∃ T : Finset V, T.card ≤ E.card ∧ ∀ e ∈ E, ∃ y ∈ e, y ∈ T := by
  have : ∀ e : Sym2 V, ∃ y, y ∈ e := Sym2.ind fun x y => ⟨x, Sym2.mem_mk_left x y⟩
  choose f hf using this
  exact ⟨E.image f, card_image_le, fun e he => ⟨f e, hf e, mem_image_of_mem f he⟩⟩

omit [Fintype V] [DecidableEq V] in
/-- A walk that avoids `T` uses no edge with an end in `T`. -/
theorem not_mem_of_mem_edges {u v : V} (w : G.Walk u v) (hw : ∀ y ∈ w.support, y ∉ T)
    {e : Sym2 V} (he : e ∈ w.edges) : ∀ y ∈ e, y ∉ T :=
  fun y hy => hw y (mem_support_of_mem_edges w he hy)

end Separation

/-! ### The base of the induction -/

/-- The first half of the base of Menger's induction (`delta:base-ge`): "der Grad jedes ...
`n`-punktig zusammenhängenden Raumes ist ≥ `n`". A graph that is `n`-connected between disjoint
`P` and `Q` has at least `n` edges: otherwise one end of each edge gives a set of fewer than `n`
vertices that separates `P` and `Q`. -/
theorem card_edgeFinset_ge (G : SimpleGraph V) [DecidableRel G.Adj] {P Q : Finset V}
    (hPQ : Disjoint P Q) {n : ℕ} (h : IsNConnectedBetween G P Q n) : n ≤ G.edgeFinset.card := by
  by_contra hlt
  push Not at hlt
  obtain ⟨T, hTc, hT⟩ := exists_cover G.edgeFinset
  obtain ⟨p, hp, hpT, q, hq, hqT, w, hw⟩ := h.exists_walk (hTc.trans_lt hlt)
  obtain ⟨x, hpx, -, hpxw⟩ := exists_adj_of_ne w fun hpq => Finset.disjoint_left.1 hPQ hp (hpq ▸ hq)
  obtain ⟨y, hy, hyT⟩ := hT _ (mem_edgeFinset.2 (G.mem_edgeSet.2 hpx))
  exact not_mem_of_mem_edges w hw hpxw y hy hyT

/-- The second half of the base of Menger's induction (`delta:base-eq`): "jeder ...
`n`-punktig zusammenhängende Raum vom Grad `n` besteht aus `n` paarweise fremden Bögen". A graph
with exactly `n` edges that is `n`-connected between disjoint `P` and `Q` consists of `n` pairwise
disjoint edges, each joining `P` and `Q`, and so has `n` disjoint paths. If an edge did not join
`P` and `Q`, one end of each other edge would separate them; if two edges shared a vertex `y`,
then `y` with one end of each other edge would separate them. -/
theorem exists_paths_of_card_edgeFinset_eq (G : SimpleGraph V) [DecidableRel G.Adj]
    {P Q : Finset V} (hPQ : Disjoint P Q) {n : ℕ} (h : IsNConnectedBetween G P Q n)
    (hcard : G.edgeFinset.card = n) : HasDisjointPaths G P Q n := by
  have hne : ∀ {p q}, p ∈ P → q ∈ Q → p ≠ q := fun hp hq hpq =>
    Finset.disjoint_left.1 hPQ hp (hpq ▸ hq)
  -- Each edge joins `P` and `Q`.
  have hjoin : ∀ e ∈ G.edgeFinset, ∃ p ∈ P, ∃ q ∈ Q, s(p, q) = e := by
    intro e he
    obtain ⟨T, hTc, hT⟩ := exists_cover (G.edgeFinset.erase e)
    have hTn : T.card < n := by
      have h1 := card_erase_of_mem he
      have h2 : 0 < G.edgeFinset.card := card_pos.2 ⟨e, he⟩
      omega
    obtain ⟨p, hp, hpT, q, hq, hqT, w, hw⟩ := h.exists_walk hTn
    have hwe : ∀ e' ∈ w.edges, e' = e := by
      intro e' he'
      by_contra hne'
      obtain ⟨y, hy, hyT⟩ :=
        hT e' (mem_erase.2 ⟨hne', mem_edgeFinset.2 (w.edges_subset_edgeSet he')⟩)
      exact not_mem_of_mem_edges w hw he' y hy hyT
    obtain ⟨x, -, -, hpx⟩ := exists_adj_of_ne w (hne hp hq)
    obtain ⟨x', -, -, hqx⟩ := exists_adj_of_ne w.reverse (hne hp hq).symm
    rw [Walk.edges_reverse, List.mem_reverse] at hqx
    have hpe : p ∈ e := hwe _ hpx ▸ Sym2.mem_mk_left p x
    have hqe : q ∈ e := hwe _ hqx ▸ Sym2.mem_mk_left q x'
    exact ⟨p, hp, q, hq, ((Sym2.mem_and_mem_iff (hne hp hq)).1 ⟨hpe, hqe⟩).symm⟩
  -- Two edges share no vertex.
  have hdisj : ∀ e₁ ∈ G.edgeFinset, ∀ e₂ ∈ G.edgeFinset, e₁ ≠ e₂ → ∀ y ∈ e₁, y ∉ e₂ := by
    intro e₁ he₁ e₂ he₂ h₁₂ y hy₁ hy₂
    obtain ⟨T, hTc, hT⟩ := exists_cover ((G.edgeFinset.erase e₁).erase e₂)
    have hTn : (insert y T).card < n := by
      have h1 := card_erase_of_mem he₁
      have h2 := card_erase_of_mem (mem_erase.2 ⟨h₁₂.symm, he₂⟩)
      have h3 := card_insert_le y T
      have h4 : 1 < G.edgeFinset.card := one_lt_card.2 ⟨e₁, he₁, e₂, he₂, h₁₂⟩
      omega
    obtain ⟨p, hp, hpT, q, hq, hqT, w, hw⟩ := h.exists_walk hTn
    obtain ⟨x, -, -, hpx⟩ := exists_adj_of_ne w (hne hp hq)
    by_cases h1 : s(p, x) = e₁
    · exact not_mem_of_mem_edges w hw hpx y (h1 ▸ hy₁) (mem_insert_self y T)
    by_cases h2 : s(p, x) = e₂
    · exact not_mem_of_mem_edges w hw hpx y (h2 ▸ hy₂) (mem_insert_self y T)
    obtain ⟨z, hz, hzT⟩ := hT _ (mem_erase.2 ⟨h2, mem_erase.2 ⟨h1,
      mem_edgeFinset.2 (w.edges_subset_edgeSet hpx)⟩⟩)
    exact not_mem_of_mem_edges w hw hpx z hz (mem_insert_of_mem hzT)
  -- The `n` edges, numbered.
  choose pe hpe qe hqe hpqe using hjoin
  have hends : ∀ (e : Sym2 V) (p q : V), s(p, q) = e → p ∈ e ∧ q ∈ e := by
    rintro e p q rfl
    exact ⟨Sym2.mem_mk_left _ _, Sym2.mem_mk_right _ _⟩
  let ε : Fin n ≃ G.edgeFinset := (G.edgeFinset.equivFinOfCardEq hcard).symm
  have hpε : ∀ i, pe (ε i) (ε i).2 ∈ (ε i : Sym2 V) := fun i =>
    (hends _ _ _ (hpqe _ (ε i).2)).1
  have hqε : ∀ i, qe (ε i) (ε i).2 ∈ (ε i : Sym2 V) := fun i =>
    (hends _ _ _ (hpqe _ (ε i).2)).2
  have hεne : ∀ i j, i ≠ j → (ε i : Sym2 V) ≠ ε j := fun i j hij heq =>
    hij (ε.injective (Subtype.ext heq))
  refine hasDisjointPaths_of_edges hPQ (u := fun i => pe (ε i) (ε i).2)
    (v := fun i => qe (ε i) (ε i).2) (fun i => ⟨hpe _ (ε i).2, hqe _ (ε i).2, ?_⟩) ?_ ?_
  · have := (ε i).2
    rw [← hpqe _ (ε i).2, mem_edgeFinset] at this
    exact this
  · intro i j hij
    by_contra hne'
    have hij' : pe (ε i) (ε i).2 = pe (ε j) (ε j).2 := hij
    refine hdisj _ (ε i).2 _ (ε j).2 (hεne i j hne') _ (hpε i) ?_
    rw [hij']
    exact hpε j
  · intro i j hij
    by_contra hne'
    have hij' : qe (ε i) (ε i).2 = qe (ε j) (ε j).2 := hij
    refine hdisj _ (ε i).2 _ (ε j).2 (hεne i j hne') _ (hqε i) ?_
    rw [hij']
    exact hqε j

/-! ### An irreducible subgraph and its vertex outside `P ∪ Q` -/

omit [DecidableEq V] in
/-- Menger's irreducible part (`delta:irreducible`): "Man kann aus `K` offenbar einen ...
irreduzibel `n`-punktig zusammenhängenden Teil herausgreifen". A graph that is `n`-connected
between `P` and `Q` has a subgraph `G'` that is `n`-connected between `P` and `Q` while the
deletion of any edge of `G'` leaves a graph that is not: a subgraph with the fewest edges among
those that are `n`-connected between `P` and `Q`. -/
theorem exists_irreducible (G : SimpleGraph V) {P Q : Finset V} {n : ℕ}
    (h : IsNConnectedBetween G P Q n) :
    ∃ G' : SimpleGraph V, G' ≤ G ∧ IsNConnectedBetween G' P Q n ∧
      ∀ e ∈ G'.edgeSet, ¬ IsNConnectedBetween (G'.deleteEdges {e}) P Q n := by
  obtain ⟨G', ⟨hG'G, hG'⟩, hmin⟩ :=
    (InvImage.wf (fun H : SimpleGraph V => H.edgeSet.ncard) wellFounded_lt).has_min
      {H | H ≤ G ∧ IsNConnectedBetween H P Q n} ⟨G, le_rfl, h⟩
  refine ⟨G', hG'G, hG', fun e he hdel => hmin _ ⟨(deleteEdges_le _).trans hG'G, hdel⟩ ?_⟩
  have hlt : G'.deleteEdges {e} < G' := by
    refine lt_of_le_of_ne (deleteEdges_le _) fun heq => ?_
    have : e ∈ (G'.deleteEdges {e}).edgeSet := by rw [heq]; exact he
    rw [edgeSet_deleteEdges] at this
    exact this.2 rfl
  exact Set.ncard_lt_ncard (edgeSet_ssubset_edgeSet.2 hlt)

omit [Fintype V] in
/-- An edge with both ends in `Q` can be deleted from a graph that is `n`-connected between `P`
and `Q`: a walk from `P` to `Q` can stop at its first vertex in `Q`, before it uses that edge.
Part of the proof of `exists_vertex_not_mem`. -/
theorem IsNConnectedBetween.deleteEdges_of_mem_right {G : SimpleGraph V} {P Q : Finset V}
    {n : ℕ} (h : IsNConnectedBetween G P Q n) {a b : V} (ha : a ∈ Q) (hb : b ∈ Q) :
    IsNConnectedBetween (G.deleteEdges {s(a, b)}) P Q n := by
  intro T hT
  obtain ⟨p, hp, hpT, q, hq, hqT, w, hw⟩ := h.exists_walk hT
  obtain ⟨x, hxQ, w', hsub, hd⟩ := exists_prefix_first_mem Q w ⟨q, w.end_mem_support, hq⟩
  have hnot : s(a, b) ∉ w'.edges := by
    intro he
    obtain ⟨d, hd', hde⟩ := List.mem_map.1 he
    have : d.fst ∈ s(a, b) := by rw [← hde]; exact Sym2.mem_mk_left _ _
    rcases Sym2.mem_iff.1 this with h' | h'
    · exact hd d hd' (h' ▸ ha)
    · exact hd d hd' (h' ▸ hb)
  refine not_graphSeparates_of_walk hp hpT hxQ (hw x (hsub w'.end_mem_support))
    (w'.transfer _ ?_) ?_
  · intro e he
    rw [edgeSet_deleteEdges]
    exact ⟨w'.edges_subset_edgeSet he, fun h' => hnot (Set.mem_singleton_iff.1 h' ▸ he)⟩
  · intro y hy
    rw [Walk.support_transfer] at hy
    exact hw y (hsub hy)

/-- Menger's vertex `s` (`delta:s`): "Offenbar enthält dann `K'` ein punktförmiges Stück `s`,
welches in der Menge `P + Q` nicht enthalten ist". An irreducible graph with more than `n` edges
has a vertex outside `P ∪ Q` with an edge. Menger writes "offenbar" and gives no argument; the
case he leaves unproved is the bipartite case, which Kőnig proved
(`SimpleGraph.exists_disjoint_edges_of_forall_card_lt`). If every edge had both ends in
`P ∪ Q`, an edge with both ends in `P` could be deleted, since a walk from `P` to `Q` can start
at its last vertex in `P` (`IsNConnectedBetween.deleteEdges_of_mem_right`, with `P` and `Q`
exchanged), so every edge at a vertex of `P` would end in `Q`. Every set of fewer than `n`
vertices would then miss an edge from `P` to `Q`, the first edge of a walk from `P` to `Q` that
avoids it, and Kőnig's theorem would give `n` disjoint edges joining `P` and `Q`. Another edge
exists, and its deletion leaves these `n` disjoint paths, so that the graph without it is still
`n`-connected, against irreducibility. -/
theorem exists_vertex_not_mem (G : SimpleGraph V) [DecidableRel G.Adj] {P Q : Finset V}
    (hPQ : Disjoint P Q) {n : ℕ} (h : IsNConnectedBetween G P Q n)
    (hirr : ∀ e ∈ G.edgeSet, ¬ IsNConnectedBetween (G.deleteEdges {e}) P Q n)
    (hcard : n < G.edgeFinset.card) : ∃ s t : V, s ∉ P ∧ s ∉ Q ∧ G.Adj s t := by
  by_contra hcon
  push Not at hcon
  have hne : ∀ {p q}, p ∈ P → q ∈ Q → p ≠ q := fun hp hq hpq =>
    Finset.disjoint_left.1 hPQ hp (hpq ▸ hq)
  -- No edge has both ends in `P`.
  have hPP : ∀ a b, a ∈ P → b ∈ P → ¬ G.Adj a b := fun a b ha hb hab =>
    hirr _ hab (h.symm.deleteEdges_of_mem_right ha hb).symm
  -- So every edge at a vertex of `P` goes to `Q`.
  have hPQedge : ∀ a b, a ∈ P → G.Adj a b → b ∈ Q := by
    intro a b ha hab
    by_contra hbQ
    by_cases hbP : b ∈ P
    · exact hPP a b ha hbP hab
    · exact hcon b a hbP hbQ hab.symm
  -- The hypothesis of Kőnig's theorem.
  have hK : ∀ T : Finset V, T.card < n → ∃ p ∈ P, ∃ q ∈ Q, p ∉ T ∧ q ∉ T ∧ G.Adj p q := by
    intro T hT
    obtain ⟨p, hp, hpT, q, hq, hqT, w, hw⟩ := h.exists_walk hT
    obtain ⟨x, hpx, hx, -⟩ := exists_adj_of_ne w (hne hp hq)
    exact ⟨p, hp, x, hPQedge p x hp hpx, hpT, hw x hx, hpx⟩
  obtain ⟨u, v, huv, hu, hv⟩ := G.exists_disjoint_edges_of_forall_card_lt hPQ hK
  -- An edge `e` that is not one of these `n` edges.
  obtain ⟨e, he, heM⟩ := exists_mem_notMem_of_card_lt_card
    (s := univ.image fun i => s(u i, v i)) (t := G.edgeFinset)
    ((card_image_le.trans_eq (card_fin n)).trans_lt hcard)
  apply hirr e (mem_edgeFinset.1 he)
  apply HasDisjointPaths.isNConnectedBetween
  refine hasDisjointPaths_of_edges hPQ (fun i => ⟨(huv i).1, (huv i).2.1, ?_⟩) hu hv
  rw [deleteEdges_adj]
  exact ⟨(huv i).2.2, fun h' => heM (mem_image.2 ⟨i, mem_univ _, (Set.mem_singleton_iff.1 h')⟩)⟩

omit [Fintype V] in
/-- Menger's separating set (`delta:S`): "In `K' - s` sind `n - 1` Punkte ... so dass `P` und `Q`
durch die Menge `S = {s, s_2, ..., s_n}` getrennt sind". In an irreducible graph, a vertex `s`
with an edge lies in a set of `n` vertices that separates `P` and `Q`. The graph without the
edges at `s` is contained in the graph without one edge at `s`, so it is not `n`-connected: a set
`T` of fewer than `n` vertices separates `P` and `Q` in it, and then `T ∪ {s}` separates them in
the whole graph, which is `n`-connected, so that `T ∪ {s}` has `n` vertices. -/
theorem exists_separating (G : SimpleGraph V) {P Q : Finset V} {n : ℕ}
    (h : IsNConnectedBetween G P Q n)
    (hirr : ∀ e ∈ G.edgeSet, ¬ IsNConnectedBetween (G.deleteEdges {e}) P Q n) {s t : V}
    (hst : G.Adj s t) : ∃ S : Finset V, s ∈ S ∧ S.card = n ∧ GraphSeparates G S P Q := by
  have hG₀ : ¬ IsNConnectedBetween (G.deleteEdges {e | s ∈ e}) P Q n := fun h₀ =>
    hirr _ hst (h₀.mono (deleteEdges_anti (Set.singleton_subset_iff.2 (Sym2.mem_mk_left s t))))
  unfold IsNConnectedBetween at hG₀
  push Not at hG₀
  obtain ⟨T, hTn, hT⟩ := hG₀
  have hsep : GraphSeparates G (insert s T) P Q := by
    intro p hp hpS q hq hqS w
    by_contra hall
    push Not at hall
    have hsw : s ∉ w.support := fun hs => hall s hs (mem_insert_self s T)
    refine not_graphSeparates_of_walk hp (fun h' => hpS (mem_insert_of_mem h')) hq
      (fun h' => hqS (mem_insert_of_mem h')) (w.transfer _ ?_) ?_ hT
    · intro e he
      rw [edgeSet_deleteEdges]
      exact ⟨w.edges_subset_edgeSet he, fun hse => hsw (mem_support_of_mem_edges w he hse)⟩
    · intro y hy hyT
      rw [Walk.support_transfer] at hy
      exact hall y hy (mem_insert_of_mem hyT)
  refine ⟨insert s T, mem_insert_self s T, ?_, hsep⟩
  have h1 := card_insert_le s T
  have h2 : n ≤ (insert s T).card := by
    by_contra hlt
    push Not at hlt
    exact h _ hlt hsep
  omega

/-! ### The two sides of the separating set -/

/-- Menger's `K_1`: the vertices reachable from `P` by a walk of `G` that avoids `S`. -/
def reachSide (G : SimpleGraph V) (S P : Finset V) : Set V :=
  {v | ∃ p ∈ P, ∃ w : G.Walk p v, ∀ y ∈ w.support, y ∉ S}

/-- Menger's `K_2`: the vertices outside `S` that are not reachable from `P` by a walk of `G`
that avoids `S`. -/
def otherSide (G : SimpleGraph V) (S P : Finset V) : Set V :=
  {v | v ∉ S ∧ v ∉ reachSide G S P}

/-- Menger's `K_1` as a graph, with its edges to `S`: the edges of `G` with an end in `K` and no
end in `R`. For the side `K₁` of `P`, `R` is `S ∩ P`, and for the side `K₂` of `Q`, `R` is
`S ∩ Q`. Menger applies the induction to "`K_1` between `P - S.P` and `S - S.P`". The edges from
`K₁` to `S - S.P` belong to this graph, and the edges at the vertices of `S ∩ P` are left out of
it: with them, a path of the side of `P` could pass through a vertex of `S ∩ P` that a path of
the side of `Q` ends at, and the paths of the two sides would not meet only in `S` (the report's
E-item on `delta:K1-conn`). -/
def sideGraph (G : SimpleGraph V) (K : Set V) (R : Finset V) : SimpleGraph V where
  Adj a b := G.Adj a b ∧ (a ∈ K ∨ b ∈ K) ∧ a ∉ R ∧ b ∉ R
  symm := ⟨fun _ _ h => ⟨h.1.symm, h.2.1.symm, h.2.2.2, h.2.2.1⟩⟩
  loopless := ⟨fun _ h => h.1.ne rfl⟩

omit [Fintype V] [DecidableEq V] in
/-- The graph on a side is a subgraph of `G`. -/
theorem sideGraph_le (G : SimpleGraph V) (K : Set V) (R : Finset V) : sideGraph G K R ≤ G :=
  fun _ _ h => h.1

section Sides

variable {G : SimpleGraph V} {S P Q : Finset V}

omit [Fintype V] [DecidableEq V] in
/-- `K_1` lies outside `S`. -/
theorem not_mem_of_mem_reachSide {a : V} (ha : a ∈ reachSide G S P) : a ∉ S := by
  obtain ⟨p, -, w, hw⟩ := ha
  exact hw a w.end_mem_support

omit [Fintype V] [DecidableEq V] in
/-- `K_1` contains `P \ S`. -/
theorem mem_reachSide_of_mem {a : V} (ha : a ∈ P) (haS : a ∉ S) : a ∈ reachSide G S P :=
  ⟨a, ha, .nil, by simpa using haS⟩

omit [Fintype V] [DecidableEq V] in
/-- An edge from `K_1` to a vertex outside `S` ends in `K_1`. -/
theorem reachSide_closed {a c : V} (ha : a ∈ reachSide G S P) (hac : G.Adj a c) (hcS : c ∉ S) :
    c ∈ reachSide G S P := by
  obtain ⟨p, hp, w, hw⟩ := ha
  refine ⟨p, hp, w.concat hac, fun y hy => ?_⟩
  rw [Walk.support_concat, List.mem_append, List.mem_singleton] at hy
  rcases hy with hy | rfl
  · exact hw y hy
  · exact hcS

omit [Fintype V] [DecidableEq V] in
/-- An edge from `K_2` to a vertex outside `S` ends in `K_2`. -/
theorem otherSide_closed {a c : V} (ha : a ∈ otherSide G S P) (hac : G.Adj a c) (hcS : c ∉ S) :
    c ∈ otherSide G S P :=
  ⟨hcS, fun hc => ha.2 (reachSide_closed hc hac.symm ha.1)⟩

omit [Fintype V] [DecidableEq V] in
/-- `K_2` contains `Q \ S` when `S` separates `P` and `Q`. -/
theorem mem_otherSide_of_mem (hS : GraphSeparates G S P Q) {a : V} (ha : a ∈ Q) (haS : a ∉ S) :
    a ∈ otherSide G S P := by
  refine ⟨haS, ?_⟩
  rintro ⟨p, hp, w, hw⟩
  obtain ⟨y, hy, hyS⟩ := hS p hp (hw p w.start_mem_support) a ha haS w
  exact hw y hy hyS

end Sides

omit [Fintype V] [DecidableEq V] in
/-- The two sides have no edge in common: an edge with an end in `K₁` has its other end in `K₁`
or in `S`, and so no end in `K₂`. -/
theorem sideGraph_adj_disjoint {G : SimpleGraph V} {K₁ K₂ : Set V} {S R₁ R₂ : Finset V}
    (hK₁ : ∀ a c, a ∈ K₁ → G.Adj a c → c ∉ S → c ∈ K₁) (hK₂ : ∀ a ∈ K₂, a ∉ S ∧ a ∉ K₁)
    {a b : V} (h₁ : (sideGraph G K₁ R₁).Adj a b) (h₂ : (sideGraph G K₂ R₂).Adj a b) : False := by
  rcases h₂.2.1 with ha | hb
  · obtain ⟨haS, haK⟩ := hK₂ a ha
    rcases h₁.2.1 with ha' | hb'
    · exact haK ha'
    · exact haK (hK₁ b a hb' h₁.1.symm haS)
  · obtain ⟨hbS, hbK⟩ := hK₂ b hb
    rcases h₁.2.1 with ha' | hb'
    · exact hbK (hK₁ a b ha' h₁.1 hbS)
    · exact hbK hb'

omit [Fintype V] in
/-- Menger's connectivity of a side (`delta:K1-conn`): the graph on the side of `P` is
`(n - |S ∩ P|)`-connected between `P \ S` and `S \ P`. If a set `T₁` of fewer vertices separated
them there, then `T₁ ∪ (S ∩ P)` would separate `P` and `Q` in `G`: the walk of `G` from `P` to `Q`
that avoids it has a prefix up to its first vertex in `S`, which is a walk of the side graph from
`P \ S` to `S \ P` that avoids `T₁`. Stated for a side `K` of `S` that contains `A \ S` and is
closed under the edges that lead out of `S`, so that it applies to both sides. Menger applies the
induction to "`K_1` between `P - S.P` and `S - S.P`"; the graph here leaves out the edges at the
vertices of `S ∩ P`, which is needed so that the paths of the two sides meet only in `S` (the
report's E-item on `delta:K1-conn`, and `sideGraph`). -/
theorem sideGraph_isNConnectedBetween {G : SimpleGraph V} {A B S : Finset V} {K : Set V} {n : ℕ}
    (h : IsNConnectedBetween G A B n) (hS : GraphSeparates G S A B)
    (hKcl : ∀ a c, a ∈ K → G.Adj a c → c ∉ S → c ∈ K) (hAK : ∀ a ∈ A, a ∉ S → a ∈ K) :
    IsNConnectedBetween (sideGraph G K (S ∩ A)) (A \ S) (S \ A) (n - (S ∩ A).card) := by
  intro T₁ hT₁ hsep
  have hT : (T₁ ∪ S ∩ A).card < n := by
    have := card_union_le T₁ (S ∩ A)
    omega
  obtain ⟨a, ha, haT, b, hb, hbT, w, hw⟩ := h.exists_walk hT
  have haS : a ∉ S := fun h' => haT (mem_union_right _ (mem_inter.2 ⟨h', ha⟩))
  have hmeet : ∃ y ∈ w.support, y ∈ S := by
    by_cases hbS : b ∈ S
    · exact ⟨b, w.end_mem_support, hbS⟩
    · exact hS a ha haS b hb hbS w
  obtain ⟨x, hxS, w', hsub, hd⟩ := exists_prefix_first_mem S w hmeet
  have hw' : ∀ y ∈ w'.support, y ∉ T₁ ∪ S ∩ A := fun y hy => hw y (hsub hy)
  have hK := darts_fst_mem_of_closed hKcl w' (hAK a ha haS) hd
  have hxA : x ∉ A := fun hxA =>
    hw' x w'.end_mem_support (mem_union_right _ (mem_inter.2 ⟨hxS, hxA⟩))
  refine not_graphSeparates_of_walk (mem_sdiff.2 ⟨ha, haS⟩) (fun h' => haT (mem_union_left _ h'))
    (mem_sdiff.2 ⟨hxS, hxA⟩) (fun h' => hw' x w'.end_mem_support (mem_union_left _ h'))
    (w'.transfer _ ?_) ?_ hsep
  · intro e he
    obtain ⟨d, hd', rfl⟩ := List.mem_map.1 he
    exact ⟨d.adj, Or.inl (hK d hd'),
      fun h' => hw' _ (w'.dart_fst_mem_support_of_mem_darts hd') (mem_union_right _ h'),
      fun h' => hw' _ (w'.dart_snd_mem_support_of_mem_darts hd') (mem_union_right _ h')⟩
  · intro y hy hyT
    rw [Walk.support_transfer] at hy
    exact hw' y hy (mem_union_left _ hyT)

omit [Fintype V] in
/-- Part of Menger's degree count for a side (`delta:K1-deg`): the graph on the side of `A` has an
edge. Otherwise `S \ {s}`, a set of `n - 1` vertices, would separate `A` and `B`: the first edge of
a walk from `A` to `B` that avoids `S \ {s}` is an edge of the side graph. -/
theorem exists_sideGraph_adj {G : SimpleGraph V} {A B S : Finset V} {K : Set V} {n : ℕ}
    (h : IsNConnectedBetween G A B n) (hSn : S.card = n) {s : V} (hsS : s ∈ S) (hsA : s ∉ A)
    (hAB : Disjoint A B) (hAK : ∀ a ∈ A, a ∉ S → a ∈ K) :
    ∃ a b, (sideGraph G K (S ∩ A)).Adj a b := by
  have hn : (S.erase s).card < n := by
    have h1 := card_erase_of_mem hsS
    have h2 : 0 < S.card := card_pos.2 ⟨s, hsS⟩
    omega
  obtain ⟨a, ha, haT, b, hb, -, w, hw⟩ := h.exists_walk hn
  have haS : a ∉ S := fun h' => haT (mem_erase.2 ⟨fun h'' => hsA (h'' ▸ ha), h'⟩)
  obtain ⟨c, hac, hc, -⟩ :=
    exists_adj_of_ne w fun hab => Finset.disjoint_left.1 hAB ha (hab ▸ hb)
  refine ⟨a, c, hac, Or.inl (hAK a ha haS), fun h' => haS (mem_inter.1 h').1, fun h' => ?_⟩
  obtain ⟨hcS, hcA⟩ := mem_inter.1 h'
  have hcs : c = s := by
    by_contra hcs
    exact hw c hc (mem_erase.2 ⟨hcs, hcS⟩)
  exact hsA (hcs ▸ hcA)

omit [Fintype V] [DecidableEq V] in
/-- Menger's degree count for a side (`delta:K1-deg`): "Anderseits ist `K_1` ein Raum von einem
Grad < `g`". The graph on the side `K₁` has fewer edges than `G`: the graph on the other side `K₂`
has an edge (`exists_sideGraph_adj`), and the two sides have no edge in common
(`sideGraph_adj_disjoint`). -/
theorem sideGraph_lt {G : SimpleGraph V} {K₁ K₂ : Set V} {S R₁ R₂ : Finset V}
    (hK₁ : ∀ a c, a ∈ K₁ → G.Adj a c → c ∉ S → c ∈ K₁) (hK₂ : ∀ a ∈ K₂, a ∉ S ∧ a ∉ K₁)
    {a b : V} (h₂ : (sideGraph G K₂ R₂).Adj a b) : sideGraph G K₁ R₁ < G := by
  refine lt_of_le_of_ne (sideGraph_le G K₁ R₁) fun heq => ?_
  have h₁ : (sideGraph G K₁ R₁).Adj a b := by rw [heq]; exact h₂.1
  exact sideGraph_adj_disjoint hK₁ hK₂ h₁ h₂

omit [Fintype V] in
/-- The paths that the induction gives on one side (`delta:combine`): `|S \ A|` disjoint paths of
the side graph from `A \ S` to `S \ A` end at every vertex of `S \ A`, and each of them lies in
`K` but for its last vertex, which is its only vertex in `S`. -/
theorem sidePaths {G : SimpleGraph V} {A S : Finset V} {K : Set V}
    (hKcl : ∀ a c, a ∈ K → G.Adj a c → c ∉ S → c ∈ K) (hAK : ∀ a ∈ A, a ∉ S → a ∈ K) {m : ℕ}
    (hm : m = S.card - (S ∩ A).card) {u v : Fin m → V}
    {w : ∀ i, (sideGraph G K (S ∩ A)).Walk (u i) (v i)}
    (hw : ∀ i, u i ∈ A \ S ∧ v i ∈ S \ A ∧ (w i).IsPath)
    (hdisj : ∀ i j, i ≠ j → Disjoint (w i).support.toFinset (w j).support.toFinset) :
    (∀ y ∈ S, y ∉ A → ∃ i, v i = y) ∧ ∀ i, ∀ z ∈ (w i).support, z ∈ K ∨ z = v i := by
  have hvinj : Function.Injective v := by
    intro i j hij
    by_contra hne
    refine Finset.disjoint_left.1 (hdisj i j hne) (List.mem_toFinset.2 (w i).end_mem_support)
      (List.mem_toFinset.2 ?_)
    rw [hij]
    exact (w j).end_mem_support
  have himage : univ.image v = S \ A := by
    refine eq_of_subset_of_card_le (fun y hy => ?_) ?_
    · obtain ⟨i, -, rfl⟩ := mem_image.1 hy
      exact (hw i).2.1
    · rw [card_image_of_injective _ hvinj, card_univ, Fintype.card_fin, card_sdiff, inter_comm,
        hm]
  have hsurj : ∀ y ∈ S, y ∉ A → ∃ i, v i = y := by
    intro y hyS hyA
    have : y ∈ univ.image v := himage ▸ mem_sdiff.2 ⟨hyS, hyA⟩
    obtain ⟨i, -, hi⟩ := mem_image.1 this
    exact ⟨i, hi⟩
  refine ⟨hsurj, fun i z hz => ?_⟩
  have hR : ∀ y ∈ (w i).support, y ∈ K ∨ (y ∈ S ∧ y ∉ A) := by
    refine forall_mem_support_of_adj (R := fun y => y ∈ K ∨ (y ∈ S ∧ y ∉ A)) ?_ (w i)
      (Or.inl (hAK _ (mem_sdiff.1 (hw i).1).1 (mem_sdiff.1 (hw i).1).2))
    rintro x y ⟨hxy, hK, -, hyR⟩
    by_cases hy : y ∈ K
    · exact Or.inl hy
    have hx : x ∈ K := hK.resolve_right hy
    have hyS : y ∈ S := by
      by_contra hyS
      exact hy (hKcl x y hx hxy hyS)
    exact Or.inr ⟨hyS, fun hyA => hyR (mem_inter.2 ⟨hyS, hyA⟩)⟩
  rcases hR z hz with hzK | ⟨hzS, hzA⟩
  · exact Or.inl hzK
  obtain ⟨j, rfl⟩ := hsurj z hzS hzA
  by_cases hij : i = j
  · exact Or.inr (hij ▸ rfl)
  · exact absurd (List.mem_toFinset.2 (w j).end_mem_support)
      (Finset.disjoint_left.1 (hdisj i j hij) (List.mem_toFinset.2 hz))

omit [Fintype V] in
/-- Menger's combination of the paths of the two sides (`delta:combine`): "Diese `n - p` und
`n - q` Bögen zusammen ergeben `n` paarweise fremde Teilbögen von `K` zwischen `P` und `Q`". Each
vertex `y` of `S` is the end of a path of the side of `P` (when `y ∉ P`) and of a path of the side
of `Q` (when `y ∉ Q`); the path through `y` is the first, the reversed second, or the first
followed by the reversed second. The side of `P` lies in `K₁ ∪ S`, the side of `Q` in `K₂ ∪ S`,
and each path meets `S` only at its end, so the `n` paths are pairwise disjoint. -/
theorem hasDisjointPaths_of_sides {G : SimpleGraph V} {P Q S : Finset V} {K₁ K₂ : Set V} {n : ℕ}
    (hPQ : Disjoint P Q) (hSn : S.card = n) (hK₁S : ∀ a ∈ K₁, a ∉ S) (hK₂S : ∀ a ∈ K₂, a ∉ S)
    (hK₁₂ : ∀ a ∈ K₁, a ∉ K₂) (hK₁cl : ∀ a c, a ∈ K₁ → G.Adj a c → c ∉ S → c ∈ K₁)
    (hK₂cl : ∀ a c, a ∈ K₂ → G.Adj a c → c ∉ S → c ∈ K₂) (hPK : ∀ a ∈ P, a ∉ S → a ∈ K₁)
    (hQK : ∀ a ∈ Q, a ∉ S → a ∈ K₂)
    (h₁ : HasDisjointPaths (sideGraph G K₁ (S ∩ P)) (P \ S) (S \ P) (n - (S ∩ P).card))
    (h₂ : HasDisjointPaths (sideGraph G K₂ (S ∩ Q)) (Q \ S) (S \ Q) (n - (S ∩ Q).card)) :
    HasDisjointPaths G P Q n := by
  obtain ⟨u₁, v₁, w₁, hw₁, hd₁⟩ := h₁
  obtain ⟨u₂, v₂, w₂, hw₂, hd₂⟩ := h₂
  obtain ⟨hsurj₁, hsupp₁⟩ := sidePaths hK₁cl hPK (hSn ▸ rfl) hw₁ hd₁
  obtain ⟨hsurj₂, hsupp₂⟩ := sidePaths hK₂cl hQK (hSn ▸ rfl) hw₂ hd₂
  have hle₁ := sideGraph_le G K₁ (S ∩ P)
  have hle₂ := sideGraph_le G K₂ (S ∩ Q)
  -- The vertices that the path through `y` may use.
  let D : V → V → Prop := fun y z => (z ∈ S ∧ z = y) ∨
    (z ∈ K₁ ∧ ∃ i, v₁ i = y ∧ z ∈ (w₁ i).support) ∨ (z ∈ K₂ ∧ ∃ j, v₂ j = y ∧ z ∈ (w₂ j).support)
  have hD₁ : ∀ i, ∀ z ∈ (w₁ i).support, D (v₁ i) z := by
    intro i z hz
    rcases hsupp₁ i z hz with hzK | rfl
    · exact Or.inr (Or.inl ⟨hzK, i, rfl, hz⟩)
    · exact Or.inl ⟨(mem_sdiff.1 (hw₁ i).2.1).1, rfl⟩
  have hD₂ : ∀ j, ∀ z ∈ (w₂ j).support, D (v₂ j) z := by
    intro j z hz
    rcases hsupp₂ j z hz with hzK | rfl
    · exact Or.inr (Or.inr ⟨hzK, j, rfl, hz⟩)
    · exact Or.inl ⟨(mem_sdiff.1 (hw₂ j).2.1).1, rfl⟩
  have hDuniq : ∀ y y' z, D y z → D y' z → y = y' := by
    rintro y y' z (⟨hzS, rfl⟩ | ⟨hzK, i, rfl, hzi⟩ | ⟨hzK, j, rfl, hzj⟩)
      (⟨hzS', rfl⟩ | ⟨hzK', i', rfl, hzi'⟩ | ⟨hzK', j', rfl, hzj'⟩)
    · rfl
    · exact absurd hzS (hK₁S _ hzK')
    · exact absurd hzS (hK₂S _ hzK')
    · exact absurd hzS' (hK₁S _ hzK)
    · by_cases hii : i = i'
      · rw [hii]
      · exact absurd (List.mem_toFinset.2 hzi')
          (Finset.disjoint_left.1 (hd₁ i i' hii) (List.mem_toFinset.2 hzi))
    · exact absurd hzK' (hK₁₂ _ hzK)
    · exact absurd hzS' (hK₂S _ hzK)
    · exact absurd hzK (hK₁₂ _ hzK')
    · by_cases hjj : j = j'
      · rw [hjj]
      · exact absurd (List.mem_toFinset.2 hzj')
          (Finset.disjoint_left.1 (hd₂ j j' hjj) (List.mem_toFinset.2 hzj))
  -- The path through each vertex of `S`.
  have hpath : ∀ y ∈ S, ∃ a ∈ P, ∃ b ∈ Q, ∃ W : G.Walk a b, W.IsPath ∧ ∀ z ∈ W.support, D y z := by
    intro y hyS
    by_cases hyP : y ∈ P
    · have hyQ : y ∉ Q := Finset.disjoint_left.1 hPQ hyP
      obtain ⟨j, rfl⟩ := hsurj₂ _ hyS hyQ
      refine ⟨v₂ j, hyP, u₂ j, (mem_sdiff.1 (hw₂ j).1).1, (w₂ j).reverse.mapLe hle₂,
        (hw₂ j).2.2.reverse.mapLe hle₂, fun z hz => hD₂ j z ?_⟩
      simpa using hz
    by_cases hyQ : y ∈ Q
    · obtain ⟨i, rfl⟩ := hsurj₁ _ hyS hyP
      exact ⟨u₁ i, (mem_sdiff.1 (hw₁ i).1).1, v₁ i, hyQ, (w₁ i).mapLe hle₁,
        (hw₁ i).2.2.mapLe hle₁, fun z hz => hD₁ i z (by simpa using hz)⟩
    obtain ⟨i, hi⟩ := hsurj₁ _ hyS hyP
    obtain ⟨j, hj⟩ := hsurj₂ _ hyS hyQ
    have hji : v₂ j = v₁ i := hj.trans hi.symm
    refine ⟨u₁ i, (mem_sdiff.1 (hw₁ i).1).1, u₂ j, (mem_sdiff.1 (hw₂ j).1).1,
      ((w₁ i).mapLe hle₁).append (((w₂ j).reverse.mapLe hle₂).copy hji rfl), ?_, ?_⟩
    · have hp₁ : (w₁ i).support.Nodup := (Walk.isPath_def _).1 (hw₁ i).2.2
      have hp₂ : (w₂ j).reverse.support.Nodup := (Walk.isPath_def _).1 (hw₂ j).2.2.reverse
      rw [Walk.isPath_def, Walk.support_append, Walk.support_copy, Walk.support_mapLe_eq_support,
        Walk.support_mapLe_eq_support]
      rw [← Walk.cons_tail_support, List.nodup_cons] at hp₂
      refine List.nodup_append.2 ⟨hp₁, hp₂.2, fun a ha b hb hab => ?_⟩
      subst hab
      have hb' : a ∈ (w₂ j).support := by
        have := List.mem_of_mem_tail hb
        simpa using this
      rcases hsupp₁ i a ha with haK | rfl
      · rcases hsupp₂ j a hb' with haK' | rfl
        · exact hK₁₂ _ haK haK'
        · exact hp₂.1 hb
      · rw [← hji] at hb
        exact hp₂.1 hb
    · intro z hz
      rw [Walk.support_append, Walk.support_copy, Walk.support_mapLe_eq_support,
        Walk.support_mapLe_eq_support, List.mem_append] at hz
      rcases hz with hz | hz
      · exact hi ▸ hD₁ i z hz
      · have : z ∈ (w₂ j).support := by
          have := List.mem_of_mem_tail hz
          simpa using this
        exact hj ▸ hD₂ j z this
  choose a ha b hb W hW hWD using hpath
  let ε : Fin n ≃ S := (S.equivFinOfCardEq hSn).symm
  refine ⟨fun k => a (ε k) (ε k).2, fun k => b (ε k) (ε k).2, fun k => W (ε k) (ε k).2,
    fun k => ⟨ha _ _, hb _ _, hW _ _⟩, fun k l hkl => ?_⟩
  rw [Finset.disjoint_left]
  intro z hzk hzl
  apply hkl
  apply ε.injective
  apply Subtype.ext
  exact hDuniq _ _ z (hWD _ _ z (List.mem_toFinset.1 hzk)) (hWD _ _ z (List.mem_toFinset.1 hzl))

omit [Fintype V] in
/-- Menger's inductive step (`delta:K1-conn`, `delta:K1-deg`, `delta:combine`): a graph that is
`n`-connected between disjoint `P` and `Q`, with a set `S` of `n` vertices that separates `P` and
`Q` and contains a vertex `s` outside `P ∪ Q`, has `n` disjoint paths joining `P` and `Q` when
every graph with fewer edges satisfies Satz δ. The sides `K₁` (`reachSide`) and `K₂`
(`otherSide`) of `S` give the side graphs, each with fewer edges (`sideGraph_lt`) and
connectivity (`sideGraph_isNConnectedBetween`); the induction gives their paths, which combine
(`hasDisjointPaths_of_sides`). -/
theorem hasDisjointPaths_of_separating {G : SimpleGraph V} {P Q S : Finset V}
    (hPQ : Disjoint P Q) {n : ℕ} (h : IsNConnectedBetween G P Q n)
    (hS : GraphSeparates G S P Q) (hSn : S.card = n) {s : V} (hsS : s ∈ S) (hsP : s ∉ P)
    (hsQ : s ∉ Q)
    (ih : ∀ H : SimpleGraph V, H < G → ∀ {A B : Finset V}, Disjoint A B → ∀ {m : ℕ},
      IsNConnectedBetween H A B m → HasDisjointPaths H A B m) :
    HasDisjointPaths G P Q n := by
  have hK₁S : ∀ a ∈ reachSide G S P, a ∉ S := fun a ha => not_mem_of_mem_reachSide ha
  have hK₂S : ∀ a ∈ otherSide G S P, a ∉ S := fun a ha => ha.1
  have hK₁₂ : ∀ a ∈ reachSide G S P, a ∉ otherSide G S P := fun a ha ha' => ha'.2 ha
  have hK₁cl : ∀ a c, a ∈ reachSide G S P → G.Adj a c → c ∉ S → c ∈ reachSide G S P :=
    fun a c ha hac hcS => reachSide_closed ha hac hcS
  have hK₂cl : ∀ a c, a ∈ otherSide G S P → G.Adj a c → c ∉ S → c ∈ otherSide G S P :=
    fun a c ha hac hcS => otherSide_closed ha hac hcS
  have hPK : ∀ a ∈ P, a ∉ S → a ∈ reachSide G S P := fun a ha haS => mem_reachSide_of_mem ha haS
  have hQK : ∀ a ∈ Q, a ∉ S → a ∈ otherSide G S P := fun a ha haS =>
    mem_otherSide_of_mem hS ha haS
  obtain ⟨a₁, b₁, hab₁⟩ := exists_sideGraph_adj h hSn hsS hsP hPQ hPK
  obtain ⟨a₂, b₂, hab₂⟩ := exists_sideGraph_adj h.symm hSn hsS hsQ hPQ.symm hQK
  have hlt₁ : sideGraph G (reachSide G S P) (S ∩ P) < G :=
    sideGraph_lt hK₁cl (fun a ha => ha) hab₂
  have hlt₂ : sideGraph G (otherSide G S P) (S ∩ Q) < G :=
    sideGraph_lt hK₂cl (fun a ha => ⟨hK₁S a ha, hK₁₂ a ha⟩) hab₁
  exact hasDisjointPaths_of_sides hPQ hSn hK₁S hK₂S hK₁₂ hK₁cl hK₂cl hPK hQK
    (ih _ hlt₁ disjoint_sdiff_sdiff (sideGraph_isNConnectedBetween h hS hK₁cl hPK))
    (ih _ hlt₂ disjoint_sdiff_sdiff (sideGraph_isNConnectedBetween h.symm hS.symm hK₂cl hQK))

/-! ### Satz δ -/

/-- **Satz δ** on the graph of an ordinary space (`menger_graph`): a finite simple graph that is
`n`-connected between the disjoint vertex sets `P` and `Q` has `n` vertex disjoint paths joining
`P` and `Q`. Proved by Menger's induction on the number of edges. -/
theorem menger_graph (G : SimpleGraph V) [DecidableRel G.Adj] {P Q : Finset V}
    (hPQ : Disjoint P Q) {n : ℕ} (h : IsNConnectedBetween G P Q n) : HasDisjointPaths G P Q n := by
  suffices H : ∀ (m : ℕ) (G : SimpleGraph V) [DecidableRel G.Adj], G.edgeFinset.card = m →
      ∀ {P Q : Finset V}, Disjoint P Q → ∀ {n : ℕ}, IsNConnectedBetween G P Q n →
        HasDisjointPaths G P Q n from H _ G rfl hPQ h
  intro m
  induction m using Nat.strong_induction_on with
  | _ m ih =>
  intro G _ hm P Q hPQ n h
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · exact hasDisjointPaths_zero G P Q
  -- The base: `n` edges at least, and exactly `n` edges.
  rcases (card_edgeFinset_ge G hPQ h).eq_or_lt with hn' | hlt
  · exact exists_paths_of_card_edgeFinset_eq G hPQ h hn'.symm
  -- An irreducible subgraph `G'`; with fewer edges than `G`, the induction applies to it.
  classical
  obtain ⟨G', hG'G, hG', hirr⟩ := exists_irreducible G h
  have hle : G'.edgeFinset.card ≤ G.edgeFinset.card :=
    card_le_card (edgeFinset_subset_edgeFinset.2 hG'G)
  rcases hle.lt_or_eq with hfew | heq
  · exact (ih _ (hm ▸ hfew) G' rfl hPQ hG').mono hG'G
  -- Otherwise `G'` has more than `n` edges: its vertex `s`, its separating set `S`, its sides.
  obtain ⟨s, t, hsP, hsQ, hst⟩ := exists_vertex_not_mem G' hPQ hG' hirr (by omega)
  obtain ⟨S, hsS, hSn, hS⟩ := exists_separating G' hG' hirr hst
  refine (hasDisjointPaths_of_separating hPQ hG' hS hSn hsS hsP hsQ
    fun H hH A B hAB m' hH' => ?_).mono hG'G
  exact ih H.edgeFinset.card
    (by rw [← hm, ← heq]; exact card_lt_card (edgeFinset_ssubset_edgeFinset.2 hH)) H rfl hAB hH'

end Menger1927
