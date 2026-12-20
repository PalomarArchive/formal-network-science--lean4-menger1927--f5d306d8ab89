module

public import Mathlib.Combinatorics.SimpleGraph.Hall
public import Mathlib.Combinatorics.Hall.Basic

/-! # Kőnig's theorem

D. Kőnig, *Graphok és matrixok*, Mat. Fiz. Lapok 38 (1931), 116-119: in a finite bipartite graph
the largest number of pairwise disjoint edges equals the smallest number of vertices meeting every
edge. The form here: if every set of fewer than `n` vertices misses some edge joining the disjoint
vertex sets `P` and `Q`, then `n` pairwise disjoint edges join `P` and `Q`. It is derived from
Hall's theorem (`Finset.all_card_le_biUnion_card_iff_exists_injective`) by Ore's deficiency
argument: adjoin `d` new vertices adjacent to all of `P`, `d` the largest deficiency
`|S| - |N(S)|` over `S ⊆ P`, apply Hall, and note that `(P \ S) ∪ N(S)` meets every edge for a set
`S` of largest deficiency.
-/

@[expose] public section

namespace SimpleGraph

variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

/-- **Kőnig's theorem** (1931). If every set of fewer than `n` vertices misses some edge joining
the disjoint vertex sets `P` and `Q`, then `n` pairwise disjoint edges join `P` and `Q`: vertices
`u i ∈ P` and `v i ∈ Q`, pairwise distinct, with `u i` adjacent to `v i`. -/
theorem exists_disjoint_edges_of_forall_card_lt {P Q : Finset V} (hPQ : Disjoint P Q) {n : ℕ}
    (h : ∀ T : Finset V, T.card < n → ∃ p ∈ P, ∃ q ∈ Q, p ∉ T ∧ q ∉ T ∧ G.Adj p q) :
    ∃ u v : Fin n → V, (∀ i, u i ∈ P ∧ v i ∈ Q ∧ G.Adj (u i) (v i)) ∧
      Function.Injective u ∧ Function.Injective v := by
  sorry

end SimpleGraph
