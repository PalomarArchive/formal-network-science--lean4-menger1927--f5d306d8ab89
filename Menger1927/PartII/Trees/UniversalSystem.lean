module

public import ContinuumTheory.Dendrite.ArcSystem
public import Menger1927.PartII.Trees.UniversalDecomposition

/-! # Part II (p. 110): the decomposition of a tree curve into arcs

"In dieser Weise wird das Abbildungsverfahren fortgesetzt: Ist `b_{i₁ i₂ … i_{k-1}}` ein bereits
definierter Baum …, so ordnen wir den abgeschlossenen Hüllen der Komponenten von
`b_{i₁ … i_{k-1}} - s_{i₁ … i_{k-1}}` Dreiecke des `n`-ten Schrittes von `B_ω` zu" (the `k`-th step
is meant).

* `IsNumbering 𝒞 s C r`: the closures `𝒞` of the components of the complement of an arc `s`,
  numbered as `C k`, with `C k = ∅` for the numbers that are not used, and their points `r k` on
  `s`.
* `exists_isArcSystem`: a rule that numbers the trees of the next step at each step of the
  decomposition yields a system of arcs (`IsArcSystem`) that exhausts the tree curve.

The paper lets `s_{i₁ … i_k}` be any arc from the point at which `b_{i₁ … i_k}` is attached to an
end point of that tree. Then the trees `b_{i₁}, b_{i₁ i₂}, …` of a branch need not shrink to a
point: if the arcs leave a given arc `[x, y]` of `b` at points `p₁, p₂, …` that converge to an
inner point of it, all these trees contain the rest of `[x, y]`, and the map of p. 110, which
assigns to a point outside the arcs the intersection of the corresponding triangles, is not
injective. Here each arc is led through the first point, in a sequence with points inside every arc
of `b`, that the tree contains besides the point at which it is attached; then the trees of a
branch have at most one common point. -/

@[expose] public section

open Set Topology

namespace Menger1927

variable {Y : Type*} [MetricSpace Y]

/-- The closures `𝒞` of the components of the complement of the arc `s`, numbered as `C k`, where
`C k = ∅` for the numbers that are not used, and their points `r k` on `s`. -/
structure IsNumbering (𝒞 : Set (Set Y)) (s : Set Y) (C : ℕ → Set Y) (r : ℕ → Y) : Prop where
  /-- The sets `C k` that are not empty belong to `𝒞`. -/
  mem : ∀ k, (C k).Nonempty → C k ∈ 𝒞
  /-- The point `r k` is the point of `C k` on `s`. -/
  inter_eq : ∀ k, (C k).Nonempty → C k ∩ s = {r k}
  /-- Every member of `𝒞` is numbered. -/
  exists_eq : ∀ B ∈ 𝒞, ∃ k, C k = B
  /-- No member of `𝒞` is numbered twice. -/
  ne : ∀ k l, k ≠ l → (C k).Nonempty → C k ≠ C l

/-- The attaching point of a twig is not between two other points of the twig. -/
theorem IsTwig.eq_or_eq (hY : IsTreeCurve Y) {b : Set Y} {p x y : Y} (hb : IsTwig b p) (hx : x ∈ b)
    (hy : y ∈ b) (hp : p ∈ cutInterval x y) : x = p ∨ y = p := by
  have := hY.isDendrite
  have := (hb.isTreeCurve hY).isDendrite
  obtain ⟨hpb, hpe⟩ := hb.isEndPoint
  by_cases hxp : x = p
  · exact Or.inl hxp
  have hne : (⟨x, hx⟩ : b) ≠ ⟨p, hpb⟩ := fun h => hxp (Subtype.mk.inj h)
  rcases (cutNumber_eq_one_iff hne).1 (isEndPoint_iff_cutNumber_eq_one.1 hpe) ⟨x, hx⟩ ⟨y, hy⟩
    (IsEmbedding.subtypeVal.mem_cutInterval_iff.1 hp) with h | h
  · exact Or.inl (Subtype.mk.inj h)
  · exact Or.inr (Subtype.mk.inj h)

/-- A twig has a decomposition whose arc contains the first point of the sequence `d` that the twig
contains besides its attaching point. -/
theorem IsTwig.exists_isDecomposition_seq (hY : IsTreeCurve Y) {b : Set Y} {p : Y}
    (hb : IsTwig b p) (d : ℕ → Y) : ∃ s e 𝒞, IsDecomposition b p s e 𝒞 ∧
      ∀ n, d n ∈ b → d n ≠ p → (∀ m < n, d m ∈ b → d m = p) → d n ∈ s := by
  classical
  by_cases h : ∃ n, d n ∈ b ∧ d n ≠ p
  · obtain ⟨hn, hnp⟩ := Nat.find_spec h
    obtain ⟨s, e, 𝒞, hs, hds⟩ := hb.exists_isDecomposition hY hn hnp
    refine ⟨s, e, 𝒞, hs, fun n hnb hnp hmin => ?_⟩
    have : Nat.find h = n := by
      refine le_antisymm (Nat.find_min' h ⟨hnb, hnp⟩) (not_lt.1 fun hlt => ?_)
      exact (Nat.find_spec h).2 (hmin _ hlt (Nat.find_spec h).1)
    exact this ▸ hds
  · push Not at h
    obtain ⟨y, hy, hyp⟩ := hb.nontrivial.exists_ne p
    obtain ⟨s, e, 𝒞, hs, -⟩ := hb.exists_isDecomposition hY hy hyp
    exact ⟨s, e, 𝒞, hs, fun n hnb hnp => absurd (h n hnb) hnp⟩

/-- The construction of p. 110: if, at each step, the trees of the next step can be numbered so that
the condition `P` holds, a tree curve of more than one point is exhausted by a system of arcs that
satisfies `P` at each address. The condition `Q` on the addresses is one that holds at `[]`, and at
the addresses of the trees of the next step when it holds at an address. -/
theorem exists_isArcSystem (hY : IsTreeCurve Y) [Nontrivial Y] {Q : List ℕ → Prop} (hQ : Q [])
    {P : List ℕ → Set Y → Y → Set Y → Y → (ℕ → Set Y) → (ℕ → Y) → Prop}
    (hstep : ∀ w b p s e 𝒞, Q w → IsTwig b p → IsDecomposition b p s e 𝒞 →
      ∃ C r, IsNumbering 𝒞 s C r ∧ P w b p s e C r ∧ ∀ k, (C k).Nonempty → Q (k :: w)) :
    ∃ (b s : List ℕ → Set Y) (p e : List ℕ → Y), IsArcSystem b s p ∧ b [] = univ ∧
      (∀ w, b w ⊆ s w ∪ ⋃ k, b (k :: w)) ∧ (∀ w, ¬ (b w).Nonempty → s w = ∅) ∧
      ∀ w, (b w).Nonempty → Q w ∧ IsTwig (b w) (p w) ∧
        P w (b w) (p w) (s w) (e w) (fun k => b (k :: w)) fun k => p (k :: w) := by
  classical
  have := hY.isDendrite
  obtain ⟨-, p₀, -, -, hp₀, -⟩ := exists_isArc_isEndPoint hY
  obtain ⟨d, hd⟩ := exists_seq_mem_cutInterval_ne (X := Y)
  -- One step, at every address and for every pair of a set and a point.
  have hstep' : ∀ (w : List ℕ) (b : Set Y) (p : Y), ∃ (s : Set Y) (e : Y) (C : ℕ → Set Y)
    (r : ℕ → Y),
      (Q w ∧ IsTwig b p → (∃ 𝒞, IsDecomposition b p s e 𝒞 ∧ IsNumbering 𝒞 s C r) ∧
        (∀ n, d n ∈ b → d n ≠ p → (∀ m < n, d m ∈ b → d m = p) → d n ∈ s) ∧
        P w b p s e C r ∧ ∀ k, (C k).Nonempty → Q (k :: w)) ∧
      (¬ (Q w ∧ IsTwig b p) → s = ∅ ∧ ∀ k, C k = ∅) := by
    intro w b p
    by_cases h : Q w ∧ IsTwig b p
    · obtain ⟨s, e, 𝒞, hs, hds⟩ := h.2.exists_isDecomposition_seq hY d
      obtain ⟨C, r, hC, hP, hQ'⟩ := hstep w b p s e 𝒞 h.1 h.2 hs
      exact ⟨s, e, C, r, fun _ => ⟨⟨𝒞, hs, hC⟩, hds, hP, hQ'⟩, fun h' => absurd h h'⟩
    · exact ⟨∅, p, fun _ => ∅, fun _ => p, fun h' => absurd h' h, fun _ => ⟨rfl, fun _ => rfl⟩⟩
  choose S E C R hgood hbad using hstep'
  let σ : List ℕ → Set Y × Y := fun w => List.rec (univ, p₀)
    (fun k w x => (C w x.1 x.2 k, R w x.1 x.2 k)) w
  let b : List ℕ → Set Y := fun w => (σ w).1
  let p : List ℕ → Y := fun w => (σ w).2
  have hbcons : ∀ k w, b (k :: w) = C w (b w) (p w) k := fun k w => rfl
  have hpcons : ∀ k w, p (k :: w) = R w (b w) (p w) k := fun k w => rfl
  -- The sets that are not empty are twigs.
  have hne : ∀ w, (b w).Nonempty → Q w ∧ IsTwig (b w) (p w) := by
    intro w
    induction w with
    | nil => exact fun _ => ⟨hQ, isTwig_univ hY hp₀⟩
    | cons k w ih =>
      intro hk
      rw [hbcons] at hk
      by_cases h : Q w ∧ IsTwig (b w) (p w)
      · obtain ⟨⟨𝒞, hs, hC⟩, -, -, hQ'⟩ := hgood w (b w) (p w) h
        refine ⟨hQ' k hk, ?_⟩
        obtain ⟨r, -, -, -, -, hr, htw⟩ := hs.isTwig _ (hC.mem k hk)
        rw [hC.inter_eq k hk] at hr
        rw [hbcons, hpcons, singleton_injective hr]
        exact htw
      · rw [(hbad w (b w) (p w) h).2 k] at hk
        exact absurd hk not_nonempty_empty
  have hstepw : ∀ w, (b w).Nonempty → _ := fun w hw => hgood w (b w) (p w) (hne w hw)
  have hempty : ∀ w, ¬ (b w).Nonempty → S w (b w) (p w) = ∅ ∧ ∀ k, b (k :: w) = ∅ := fun w hw =>
    hbad w (b w) (p w) fun h => hw h.2.nontrivial.nonempty
  have hnew : ∀ {w x}, x ∈ b w → (b w).Nonempty := fun hx => ⟨_, hx⟩
  have hcons : ∀ k w, b (k :: w) ⊆ b w := by
    intro k w x hx
    by_cases hw : (b w).Nonempty
    · obtain ⟨⟨𝒞, hs, hC⟩, -⟩ := hstepw w hw
      exact hs.subset _ (hC.mem k ⟨x, hx⟩) hx
    · rw [(hempty w hw).2 k] at hx
      exact absurd hx (notMem_empty x)
  have hinter : ∀ k w, b (k :: w) ∩ S w (b w) (p w) ⊆ {p (k :: w)} := by
    rintro k w x ⟨hx, hxs⟩
    obtain ⟨⟨𝒞, hs, hC⟩, -⟩ := hstepw w ⟨x, hcons k w hx⟩
    rw [hpcons, ← hC.inter_eq k ⟨x, hx⟩]
    exact ⟨hx, hxs⟩
  have hnot : ∀ k w, p w ∉ b (k :: w) := by
    intro k w hx
    obtain ⟨⟨𝒞, hs, hC⟩, -⟩ := hstepw w ⟨_, hcons k w hx⟩
    obtain ⟨r, -, hrp, -, -, hr, -⟩ := hs.isTwig _ (hC.mem k ⟨_, hx⟩)
    have : p w ∈ C w (b w) (p w) k ∩ S w (b w) (p w) := ⟨hx, hs.isArc.left_mem⟩
    rw [hr] at this
    exact hrp (mem_singleton_iff.1 this).symm
  refine ⟨b, fun w => S w (b w) (p w), p, fun w => E w (b w) (p w),
    ⟨fun w => ?_, fun w => ?_, hcons,
    hinter, ?_, hnot, fun w ε hε => ?_, fun u x hx y hy => ?_⟩, rfl, fun w x hx => ?_,
    fun w hw => (hempty w hw).1, fun w hw => ⟨(hne w hw).1, (hne w hw).2, (hstepw w hw).2.2.1⟩⟩
  · by_cases hw : (b w).Nonempty
    · exact (hne w hw).2.isCompact
    · rw [not_nonempty_iff_eq_empty.1 hw]
      exact isCompact_empty
  · by_cases hw : (b w).Nonempty
    · obtain ⟨⟨𝒞, hs, hC⟩, -⟩ := hstepw w hw
      exact hs.arc_subset
    · rw [(hempty w hw).1]
      exact empty_subset _
  · rintro k l w hkl x ⟨hx, hx'⟩
    obtain ⟨⟨𝒞, hs, hC⟩, -⟩ := hstepw w ⟨x, hcons k w hx⟩
    exact hinter k w ⟨hx, hs.inter_subset _ (hC.mem k ⟨x, hx⟩) _ (hC.mem l ⟨x, hx'⟩)
      (hC.ne k l hkl ⟨x, hx⟩) ⟨hx, hx'⟩⟩
  · have hdne : ∀ k, ε ≤ Metric.diam (b (k :: w)) → (b (k :: w)).Nonempty := fun k hk => by
      by_contra h
      rw [not_nonempty_iff_eq_empty.1 h, Metric.diam_empty] at hk
      exact absurd hk (not_le.2 hε)
    by_cases hw : (b w).Nonempty
    · obtain ⟨⟨𝒞, hs, hC⟩, -⟩ := hstepw w hw
      refine Set.Finite.of_finite_image (f := fun k => b (k :: w))
        ((hs.finite_le_diam ε hε).subset ?_) ?_
      · rintro _ ⟨k, hk, rfl⟩
        exact ⟨hC.mem k (hdne k hk), hk⟩
      · intro k hk l _ hkl
        by_contra h
        exact hC.ne k l h (hdne k hk) hkl
    · refine finite_empty.subset fun k hk => ?_
      exact hw ((hdne k hk).mono (hcons k w))
  · -- The trees of a branch have at most one common point.
    rw [mem_iInter] at hx hy
    by_contra hxy
    obtain ⟨n, hn, hnx, hny⟩ := hd x y hxy
    have hnb : ∀ k, d n ∈ b (branchAddress u k) := fun k =>
      (hne _ ⟨x, hx k⟩).2.isConnected.isPreconnected.cutInterval_subset (hx k) (hy k) hn
    have hnp : ∀ k, d n ≠ p (branchAddress u k) := fun k h => by
      rcases (hne _ ⟨x, hx k⟩).2.eq_or_eq hY (hx k) (hy k) (h ▸ hn) with h' | h'
      · exact hnx (h.trans h'.symm)
      · exact hny (h.trans h'.symm)
    have key : ∀ k, ∀ m < k, d m ∈ b (branchAddress u k) → d m = p (branchAddress u k) := by
      intro k
      induction k with
      | zero => exact fun m hm => absurd hm (Nat.not_lt_zero m)
      | succ k ih =>
        intro m hm hmb
        by_contra hmp
        have hmb' := hcons _ _ hmb
        have hmp' : d m ≠ p (branchAddress u k) := fun h => hnot _ _ (h ▸ hmb)
        obtain rfl : m = k := le_antisymm (Nat.lt_succ_iff.1 hm)
          (not_lt.1 fun hlt => hmp' (ih m hlt hmb'))
        exact hmp (hinter _ _ ⟨hmb, (hstepw _ ⟨_, hmb'⟩).2.1 m hmb' hmp' ih⟩)
    exact hnp (n + 1) (key (n + 1) n (Nat.lt_succ_self n) (hnb (n + 1)))
  · obtain ⟨⟨𝒞, hs, hC⟩, -⟩ := hstepw w ⟨x, hx⟩
    refine (hs.cover hx).imp id ?_
    rintro ⟨B, hB, hxB⟩
    obtain ⟨k, rfl⟩ := hC.exists_eq B hB
    exact mem_iUnion.2 ⟨k, hxB⟩

end Menger1927
