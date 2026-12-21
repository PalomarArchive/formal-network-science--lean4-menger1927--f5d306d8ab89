module

public import ContinuumTheory.Continuum.Defs
public import ContinuumTheory.Dendrite.LimitOrder
public import DimensionTheory.ZeroDimensional.Basic
public import Menger1927.PartII.Trees.UniversalNoOmega
public import Mathlib.Topology.InductiveDimension.Functions

/-! # Part II (p. 111): a tree curve as a semicontinuum of arcs and a zero-dimensional set

After the trees the paper speaks of "die oben implizit verwendete Darstellung der Baumkurven als
Summe eines Semikontinuums, das sich aus abzählbar vielen Bögen zusammensetzt, und einer
nulldimensionalen Menge" (p. 111). The arcs are the arcs `s_{i₁ … i_k}` of the embedding of p. 110.

* `isTreeCurve_eq_semicontinuum_union` (`II:trees-sum`): every tree curve with more than one point
  is the union of a semicontinuum made of countably many arcs and of a zero-dimensional set of end
  points.
-/

@[expose] public section

open Set Topology

namespace Menger1927

/-- (`II:trees-sum`, p. 111) "die oben implizit verwendete Darstellung der Baumkurven als Summe
eines Semikontinuums, das sich aus abzählbar vielen Bögen zusammensetzt, und einer nulldimensionalen
Menge": every tree curve with more than one point is the union of countably many arcs, whose union
is a semicontinuum, and of a set `E` of dimension `0`, all of whose points are end points of the
tree curve.

The paper gives no argument. The arcs are the arcs `s`, `s_{i₁}`, `s_{i₁ i₂}`, … of the embedding
of p. 110 (`exists_isArcSystem`). Each of them starts at a point of the arc of the step before,
so that finitely many of them join it to `s`, and the union is a semicontinuum. A point outside
the arcs lies in the trees `b_{i₁}`, `b_{i₁ i₂}`, … of a branch, which shrink to it; each of
these trees without the point at which it is attached is open and has only this point, a point of
an arc, on its frontier. The set `E` is the complement of the union of the arcs, or one end point
of the tree curve if the arcs fill it. -/
theorem isTreeCurve_eq_semicontinuum_union {Y : Type*} [MetricSpace Y] (hY : IsTreeCurve Y)
    [Nontrivial Y] :
    ∃ (𝒜 : Set (Set Y)) (E : Set Y), 𝒜.Countable ∧ (∀ A ∈ 𝒜, ∃ a b, IsArc A a b) ∧
      IsSemicontinuum (⋃₀ 𝒜) ∧ ⋃₀ 𝒜 ∪ E = univ ∧ smallInductiveDimension E = 0 ∧
      ∀ z ∈ E, IsEndPoint z := by
  have := hY.isDendrite
  obtain ⟨b, s, p, e, hsys, hb, hcov, -, h⟩ := exists_isArcSystem hY (Q := fun _ => True) trivial
    (P := fun _ _ p s e C r => IsArc s p e ∧ ∀ k, (C k).Nonempty → r k ∈ s)
    fun _ _ _ _ _ _ _ _ hs =>
      let ⟨C, r, hC, h, _⟩ := hs.exists_isNumbering
      ⟨C, r, hC, ⟨hs.isArc, fun k hk => (h k hk).1⟩, fun _ _ => trivial⟩
  have h0 : (b []).Nonempty := hb ▸ univ_nonempty
  have hne : ∀ k w, (b (k :: w)).Nonempty → (b w).Nonempty := fun k w hk =>
    hk.mono (hsys.cons_subset k w)
  have harc : ∀ w, (b w).Nonempty → IsArc (s w) (p w) (e w) := fun w hw => (h w hw).2.2.1
  set 𝒜 : Set (Set Y) := s '' {w | (b w).Nonempty} with h𝒜
  have hsub : ∀ w, (b w).Nonempty → s w ⊆ ⋃₀ 𝒜 := fun w hw =>
    subset_sUnion_of_mem (mem_image_of_mem s hw)
  -- An arc is joined to the first one by the arcs of the steps between them.
  have hchain : ∀ w, (b w).Nonempty →
      ∃ K ⊆ ⋃₀ 𝒜, IsCompact K ∧ IsConnected K ∧ p [] ∈ K ∧ s w ⊆ K := by
    intro w
    induction w with
    | nil => exact fun hw => ⟨s [], hsub [] hw, (harc _ hw).isCompact, (harc _ hw).isConnected,
        (harc _ hw).left_mem, Subset.rfl⟩
    | cons k w ih =>
      intro hk
      have hw := hne k w hk
      obtain ⟨K, hK, hKc, hKconn, hpK, hwK⟩ := ih hw
      exact ⟨K ∪ s (k :: w), union_subset hK (hsub _ hk), hKc.union (harc _ hk).isCompact,
        hKconn.union ⟨p (k :: w), hwK ((h w hw).2.2.2 k hk), (harc _ hk).left_mem⟩
          (harc _ hk).isConnected, Or.inl hpK, subset_union_right⟩
  -- Small neighbourhoods of the points outside the arcs, with one frontier point.
  have hsmall : ∀ x ∉ ⋃₀ 𝒜, ∀ U ∈ 𝓝 x, ∃ V, IsOpen V ∧ x ∈ V ∧ V ⊆ U ∧
      ∃ q ∈ ⋃₀ 𝒜, frontier V ⊆ {q} := by
    intro x hx U hU
    obtain ⟨u, hu⟩ := exists_forall_branchAddress_mem (F := {w | x ∈ b w})
      (show x ∈ b [] from hb ▸ mem_univ x)
      fun w hw => by
        obtain ⟨k, hk⟩ := mem_iUnion.1 ((hcov w hw).resolve_left fun h' => hx (hsub w ⟨x, hw⟩ h'))
        exact ⟨k, hk⟩
    obtain ⟨k, hk⟩ : ∃ k, b (branchAddress u k) ⊆ interior U := by
      by_contra! hcon
      obtain ⟨z, hz⟩ := IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed
        (fun k => b (branchAddress u k) \ interior U)
        (fun k => sdiff_subset_sdiff_left (hsys.cons_subset _ _))
        (fun k => sdiff_nonempty.2 (hcon k)) ((hsys.isCompact _).diff isOpen_interior)
        fun k => ((hsys.isCompact _).diff isOpen_interior).isClosed
      rw [mem_iInter] at hz
      have hzx : z = x := hsys.subsingleton_iInter u (mem_iInter.2 fun k => (hz k).1)
        (mem_iInter.2 hu)
      exact (hz 0).2 (hzx ▸ mem_interior_iff_mem_nhds.2 hU)
    have hw : (b (branchAddress u k)).Nonempty := ⟨x, hu k⟩
    have hpA : p (branchAddress u k) ∈ ⋃₀ 𝒜 := hsub _ hw (harc _ hw).left_mem
    have hO := (h _ hw).2.1.isOpen_diff
    refine ⟨_, hO, ⟨hu k, fun hxp => hx (mem_singleton_iff.1 hxp ▸ hpA)⟩,
      (sdiff_subset.trans hk).trans interior_subset, _, hpA, fun z hz => ?_⟩
    rw [hO.frontier_eq] at hz
    by_contra hzp
    exact hz.2 ⟨closure_minimal sdiff_subset (hsys.isCompact _).isClosed hz.1, hzp⟩
  have hzero : ∀ E : Set Y, E.Nonempty → ZeroDimensionalSpace E → smallInductiveDimension E = 0 :=
    fun E hE hE0 => by
      refine (smallInductiveDimension_le_iff.2 hE0).antisymm (not_lt.1 fun hlt => ?_)
      exact not_isEmpty_iff.2 hE.to_subtype
        (smallInductiveDimension_eq_bot.1 (WithBot.lt_coe_bot.1 hlt))
  have hend : ∀ z ∈ (⋃₀ 𝒜)ᶜ, IsEndPoint z := fun z hz =>
    OrderLE.isEndPoint fun U hU => by
      obtain ⟨V, hV, hzV, hVU, q, -, hq⟩ := hsmall z hz U hU
      exact ⟨V, hV, hzV, hVU, (encard_le_encard hq).trans (by simp)⟩
  have hsemi : IsSemicontinuum (⋃₀ 𝒜) := by
    rintro x ⟨_, ⟨w, hw, rfl⟩, hx⟩ y ⟨_, ⟨v, hv, rfl⟩, hy⟩
    obtain ⟨K, hK, hKc, hKconn, hpK, hwK⟩ := hchain w hw
    obtain ⟨L, hL, hLc, hLconn, hpL, hvL⟩ := hchain v hv
    exact ⟨K ∪ L, union_subset hK hL, hKc.union hLc, hKconn.union ⟨p [], hpK, hpL⟩ hLconn,
      Or.inl (hwK hx), Or.inr (hvL hy)⟩
  have hcount : 𝒜.Countable := (to_countable _).image s
  have hA : ∀ A ∈ 𝒜, ∃ a b, IsArc A a b := by
    rintro _ ⟨w, hw, rfl⟩
    exact ⟨_, _, harc w hw⟩
  rcases (⋃₀ 𝒜)ᶜ.eq_empty_or_nonempty with hE | hE
  · -- The arcs fill the tree curve.
    obtain ⟨-, a, -, -, ha, -⟩ := exists_isArc_isEndPoint hY
    refine ⟨𝒜, {a}, hcount, hA, hsemi, ?_, hzero _ (singleton_nonempty a) inferInstance, ?_⟩
    · rw [compl_empty_iff.1 hE, univ_union]
    · rintro z rfl
      exact ha
  · refine ⟨𝒜, _, hcount, hA, hsemi, union_compl_self _, hzero _ hE ?_, hend⟩
    refine zeroDimensionalSpace_of_forall_exists_frontier_disjoint fun x hx U hU => ?_
    obtain ⟨V, hV, hxV, hVU, q, hqA, hq⟩ := hsmall x hx U hU
    exact ⟨V, hV, hxV, hVU, disjoint_left.2 fun z hz hzA =>
      hzA (mem_singleton_iff.1 (hq hz) ▸ hqA)⟩

end Menger1927
