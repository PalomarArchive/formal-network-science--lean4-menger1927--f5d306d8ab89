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
* the split along the separating set `S` into the graph on the side of `P`, with the vertices of
  `S \ P`, and the graph on the side of `Q`, with the vertices of `S \ Q`, each `n - |S ∩ P|`-
  (resp. `n - |S ∩ Q|`-) connected and with fewer edges (`delta:K1-conn`, `delta:K1-deg`), and the
  combination of their paths (`delta:combine`).

`menger_graph`: a finite simple graph `n`-connected between disjoint `P` and `Q` has `n` vertex
disjoint paths joining `P` and `Q`.
-/

@[expose] public section

open Finset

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

/-- **Satz δ** on the graph of an ordinary space (`menger_graph`): a finite simple graph that is
`n`-connected between the disjoint vertex sets `P` and `Q` has `n` vertex disjoint paths joining
`P` and `Q`. Proved by Menger's induction on the number of edges. -/
theorem menger_graph (G : SimpleGraph V) [DecidableRel G.Adj] {P Q : Finset V}
    (hPQ : Disjoint P Q) {n : ℕ} (h : IsNConnectedBetween G P Q n) : HasDisjointPaths G P Q n := by
  sorry

end Menger1927
