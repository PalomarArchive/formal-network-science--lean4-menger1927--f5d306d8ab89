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

open Finset

namespace SimpleGraph

variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

omit [Fintype V] in
/-- **Kőnig's theorem** (1931). If every set of fewer than `n` vertices misses some edge joining
the vertex sets `P` and `Q`, then there are pairwise distinct vertices `u i ∈ P` and pairwise
distinct vertices `v i ∈ Q`, `i < n`, with `u i` adjacent to `v i`. When `P` and `Q` are disjoint,
these are `n` pairwise disjoint edges between `P` and `Q`. -/
theorem exists_disjoint_edges_of_forall_card_lt {P Q : Finset V} {n : ℕ}
    (h : ∀ T : Finset V, T.card < n → ∃ p ∈ P, ∃ q ∈ Q, p ∉ T ∧ q ∉ T ∧ G.Adj p q) :
    ∃ u v : Fin n → V, (∀ i, u i ∈ P ∧ v i ∈ Q ∧ G.Adj (u i) (v i)) ∧
      Function.Injective u ∧ Function.Injective v := by
  classical
  -- `N S`: the vertices of `Q` adjacent to a vertex of `S`.
  set N : Finset V → Finset V := fun S => Q.filter fun q => ∃ p ∈ S, G.Adj p q with hN
  -- `d`: the largest deficiency `|S| - |N S|` over `S ⊆ P`, attained at `S`.
  set d := P.powerset.sup fun S => S.card - (N S).card with hd
  obtain ⟨S, hSP, hSd⟩ := P.powerset.exists_mem_eq_sup ⟨∅, empty_mem_powerset _⟩
    (fun S => S.card - (N S).card)
  rw [← hd] at hSd
  rw [mem_powerset] at hSP
  -- The hypothesis applied to `P` and to `(P \ S) ∪ N S`, which meet every edge from `P` to `Q`.
  have hnP : n ≤ P.card := by
    by_contra hlt
    obtain ⟨p, hp, -, -, hpT, -, -⟩ := h P (by omega)
    exact hpT hp
  have hnS : n ≤ (P \ S).card + (N S).card := by
    by_contra hlt
    obtain ⟨p, hp, q, hq, hpT, hqT, hpq⟩ := h ((P \ S) ∪ N S)
      ((card_union_le _ _).trans_lt (by omega))
    by_cases hpS : p ∈ S
    · exact hqT (mem_union_right _ (mem_filter.2 ⟨hq, p, hpS, hpq⟩))
    · exact hpT (mem_union_left _ (mem_sdiff.2 ⟨hp, hpS⟩))
  have hcardS : (P \ S).card = P.card - S.card := card_sdiff_of_subset hSP
  have hSPc := card_le_card hSP
  have hnd : n + d ≤ P.card := by omega
  -- Hall's theorem for the neighbourhoods of the vertices of `P`, each enlarged by `d` new
  -- elements.
  let t : P → Finset (V ⊕ Fin d) := fun p => (N {p.1}).disjSum univ
  have hall : ∀ s : Finset P, s.card ≤ (s.biUnion t).card := by
    intro s
    rcases s.eq_empty_or_nonempty with rfl | ⟨p0, hp0⟩
    · simp
    have hsub : (N (s.image Subtype.val)).disjSum (univ : Finset (Fin d)) ⊆ s.biUnion t := by
      intro x hx
      rcases x with q | i
      · rw [inl_mem_disjSum] at hx
        obtain ⟨hq, p, hp, hpq⟩ := mem_filter.1 hx
        obtain ⟨p', hp', rfl⟩ := mem_image.1 hp
        exact mem_biUnion.2 ⟨p', hp', inl_mem_disjSum.2
          (mem_filter.2 ⟨hq, p', mem_singleton_self _, hpq⟩)⟩
      · exact mem_biUnion.2 ⟨p0, hp0, inr_mem_disjSum.2 (mem_univ _)⟩
    have hle : (s.image Subtype.val).card - (N (s.image Subtype.val)).card ≤ d :=
      le_sup (f := fun S => S.card - (N S).card) (mem_powerset.2 (by
        intro x hx
        obtain ⟨p, -, rfl⟩ := mem_image.1 hx
        exact p.2))
    rw [card_image_of_injective _ Subtype.val_injective] at hle
    have := card_le_card hsub
    rw [card_disjSum, card_univ, Fintype.card_fin] at this
    omega
  obtain ⟨f, hfinj, hft⟩ := (all_card_le_biUnion_card_iff_exists_injective t).1 hall
  -- At most `d` vertices of `P` choose a new element: the others, `A`, choose a vertex of `Q`.
  set A := univ.filter fun p : P => (f p).isLeft = true with hA
  have hB : (univ.filter fun p : P => ¬ (f p).isLeft = true).card ≤ d := by
    have := card_le_card_of_injOn (s := univ.filter fun p : P => ¬ (f p).isLeft = true)
      (t := (univ : Finset (Fin d)).map Function.Embedding.inr) f ?_ hfinj.injOn
    · simpa using this
    · intro p hp
      have hp' : ¬ (f p).isLeft = true := (mem_filter.1 hp).2
      rcases hfp : f p with q | i
      · rw [hfp] at hp'
        exact absurd rfl hp'
      · exact mem_map_of_mem _ (mem_univ i)
  have hAB : A.card + (univ.filter fun p : P => ¬ (f p).isLeft = true).card = P.card := by
    rw [hA, card_filter_add_card_filter_not, card_univ, Fintype.card_coe]
  have hnA : n ≤ A.card := by omega
  -- The vertex of `Q` chosen by a vertex of `A`.
  let v' : P → V := fun p => Sum.elim id (fun _ => p.1) (f p)
  have hv' : ∀ p ∈ A, f p = Sum.inl (v' p) ∧ v' p ∈ Q ∧ G.Adj p.1 (v' p) := by
    intro p hp
    have hl : (f p).isLeft = true := (mem_filter.1 hp).2
    have hfp := hft p
    rcases hf : f p with q | i
    · simp only [v', hf, Sum.elim_inl, id_eq, true_and]
      rw [hf] at hfp
      obtain ⟨hq, p', hp', hpq⟩ := mem_filter.1 (inl_mem_disjSum.1 hfp)
      rw [mem_singleton.1 hp'] at hpq
      exact ⟨hq, hpq⟩
    · rw [hf] at hl
      exact absurd hl (by simp)
  let e : Fin n ↪ A := (Fin.castLEEmb hnA).trans A.equivFin.symm.toEmbedding
  refine ⟨fun i => (e i).1.1, fun i => v' (e i).1, fun i => ?_, ?_, ?_⟩
  · obtain ⟨-, hq, hpq⟩ := hv' (e i).1 (e i).2
    exact ⟨(e i).1.2, hq, hpq⟩
  · intro i j hij
    exact e.injective (Subtype.val_injective (Subtype.val_injective hij))
  · intro i j hij
    apply e.injective
    apply Subtype.val_injective
    apply hfinj
    rw [(hv' _ (e i).2).1, (hv' _ (e j).2).1]
    exact congrArg Sum.inl hij

end SimpleGraph
