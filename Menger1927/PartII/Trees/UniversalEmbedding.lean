module

public import Menger1927.PartII.Trees.UniversalMatching

/-! # Part II (pp. 109-111): the embedding of a tree curve into a system of arcs

The paper embeds a tree curve `b` into its tree `B_ω`, made of the segments `S_{i₁ … i_k}` and the
triangles `D_{i₁ … i_k}`. The argument uses of the segments and the triangles only that they form a
system of arcs (`IsArcSystem`) in which enough sets of the next step are attached at the points of
each arc:

* `IsTarget c S q e`: the arcs `S w` from `q w` to `e w` in the sets `c w`, and the sets
  `c (k :: w)` attached at inner points `q (k :: w)` of `S w`.
* `IsTarget.exists_isEmbedding`: a tree curve `Y` with more than one point embeds in such a system, if
  for every branch point `y` of `Y` the points of each arc `S w` at which at least as many sets of the
  next step are attached as `y` needs, two fewer than its order, are dense in `S w`. If the branch
  points of `Y` are dense, and exactly as many sets are attached at each point `q (k :: w)` as each
  branch point of `Y` needs, the image contains all the arcs.

The proof is that of pp. 109-110. The tree curve is decomposed into arcs `s w` and trees `b w`
(`exists_isArcSystem`); each arc `s w` is mapped onto the arc `S w`, and the trees `b (k :: w)` are
assigned to sets `c (k :: w)` attached at the images of their points on `s w`
(`IsDecomposition.exists_matching`); a point outside the arcs lies in the trees of a branch, and is
mapped to the common point of the corresponding sets `c w` (`IsArcSystem.exists_isEmbedding`, which
also proves the step "man überzeugt sich leicht davon, dass diese Abbildung topologisch ist").
-/

@[expose] public section

open Set Topology

namespace Menger1927

variable {Y Z : Type*} [MetricSpace Y] [MetricSpace Z]

/-- A system of arcs `S w` from `q w` to `e w`, in sets `c w`, the sets of the next step being
attached at inner points of the arcs: the segments and triangles of the trees `B_n`, for example. -/
structure IsTarget (c S : List ℕ → Set Z) (q e : List ℕ → Z) : Prop where
  /-- The arcs and the sets form a system of arcs. -/
  isArcSystem : IsArcSystem c S q
  /-- `S w` is an arc from `q w` to `e w`. -/
  isArc : ∀ w, (c w).Nonempty → IsArc (S w) (q w) (e w)
  /-- The sets of the next step are attached at inner points of the arc. -/
  mem_arc : ∀ k w, (c (k :: w)).Nonempty → q (k :: w) ∈ S w ∧ q (k :: w) ≠ q w ∧ q (k :: w) ≠ e w

/-- The numbers `k` for which the set `c (k :: w)` of the next step is not empty. -/
def usedNumbers (c : List ℕ → Set Z) (w : List ℕ) : Set ℕ :=
  {k | (c (k :: w)).Nonempty}

/-- The number of the sets of the next step attached at the point `z` of the arc `S w`. -/
noncomputable def targetNumber (c : List ℕ → Set Z) (q : List ℕ → Z) (w : List ℕ) (z : Z) : ℕ∞ :=
  attachedNumber (usedNumbers c w) (fun k => q (k :: w)) z

/-- (`II:trees-embed`, pp. 109-110, in general form.) A tree curve with more than one point embeds in
a system of arcs with enough sets of the next step attached at the points of its arcs; the image
contains the arcs when exactly as many are attached as needed (`full`). -/
theorem IsTarget.exists_isEmbedding (hY : IsTreeCurve Y) [Nontrivial Y] {c S : List ℕ → Set Z}
    {q e : List ℕ → Z} (hZ : IsTarget c S q e) (h0 : (c []).Nonempty)
    (hlabel : ∀ w, (c w).Nonempty → ∀ y : Y, 3 ≤ cutNumber y →
      S w ⊆ closure {z ∈ S w | cutNumber y ≤ targetNumber c q w z + 2})
    {full : Prop} (hfull : full → Dense {y : Y | 3 ≤ cutNumber y} ∧
      ∀ w, (c w).Nonempty → ∀ y : Y, 3 ≤ cutNumber y → ∀ k, (c (k :: w)).Nonempty →
        targetNumber c q w (q (k :: w)) + 2 = cutNumber y) :
    ∃ f : Y → Z, IsEmbedding f ∧ (∀ y, f y ∈ closure (⋃ w ∈ {w | (c w).Nonempty}, S w)) ∧
      (full → ∀ w, (c w).Nonempty → S w ⊆ range f) := by
  have := hY.isDendrite
  obtain ⟨b, s, p, e', hsys, hb, hcov, hs0, hstep⟩ := exists_isArcSystem hY
    (Q := fun w => (c w).Nonempty) h0
    (P := fun w _ p s _ C r => ∃ Φ : Set (Y × Z),
      (∀ k, (C k).Nonempty → (r k, q (k :: w)) ∈ Φ) ∧
      (full → ∀ k, (c (k :: w)).Nonempty → (C k).Nonempty) ∧ IsCompact Φ ∧ Prod.fst '' Φ = s ∧
      Prod.snd '' Φ = S w ∧ InjOn Prod.fst Φ ∧ InjOn Prod.snd Φ ∧ (p, q w) ∈ Φ)
    (fun w b p s e' 𝒞 hw hb hs => by
      obtain ⟨C, r, Φ, hC, hCk, hCf, hΦ⟩ := hs.exists_matching hY (hZ.isArc w hw)
        (K := usedNumbers c w) (t := fun k => q (k :: w)) (fun k hk => hZ.mem_arc k w hk)
        (hlabel w hw) (full := full) fun hf => ⟨(hfull hf).1, (hfull hf).2 w hw⟩
      exact ⟨C, r, hC, ⟨Φ, fun k hk => (hCk k hk).2, hCf, hΦ⟩, fun k hk => (hCk k hk).1⟩)
  -- The bijections of the arcs, empty at the addresses that are not used.
  have hΦ : ∀ w, ∃ Φ : Set (Y × Z), ((b w).Nonempty →
      (∀ k, (b (k :: w)).Nonempty → (p (k :: w), q (k :: w)) ∈ Φ) ∧
      (full → ∀ k, (c (k :: w)).Nonempty → (b (k :: w)).Nonempty) ∧ IsCompact Φ ∧
      Prod.fst '' Φ = s w ∧ Prod.snd '' Φ = S w ∧ InjOn Prod.fst Φ ∧ InjOn Prod.snd Φ ∧
      (p w, q w) ∈ Φ) ∧ (¬ (b w).Nonempty → Φ = ∅) := by
    intro w
    by_cases hw : (b w).Nonempty
    · obtain ⟨Φ, h⟩ := (hstep w hw).2.2
      exact ⟨Φ, fun _ => h, fun h' => absurd hw h'⟩
    · exact ⟨∅, fun h => absurd h hw, fun _ => rfl⟩
  choose Φ hΦ hΦ0 using hΦ
  have hmatch : IsArcSystem.IsMatching b s p S q Φ := by
    refine ⟨fun w => ?_, fun w => ?_, fun w => ?_, fun w => ?_, fun w => ?_, fun k w hk => ?_⟩
    all_goals by_cases hw : (b w).Nonempty
    · exact (hΦ w hw).2.2.1
    · rw [hΦ0 w hw]
      exact isCompact_empty
    · exact (hΦ w hw).2.2.2.1
    · rw [hΦ0 w hw, hs0 w hw, image_empty]
    · exact (hΦ w hw).2.2.2.2.1.subset
    · rw [hΦ0 w hw, image_empty]
      exact empty_subset _
    · exact (hΦ w hw).2.2.2.2.2.1
    · rw [hΦ0 w hw]
      exact injOn_empty _
    · exact (hΦ w hw).2.2.2.2.2.2.1
    · rw [hΦ0 w hw]
      exact injOn_empty _
    · exact ⟨(hΦ w hw).1 k hk, (hΦ _ hk).2.2.2.2.2.2.2⟩
    · exact absurd (hk.mono (hsys.cons_subset k w)) hw
  obtain ⟨f, hf, hfΦ, hfs⟩ := hsys.exists_isEmbedding hZ.isArcSystem hmatch hb hcov
  refine ⟨f, hf, fun y => ?_, fun hfu w hw => ?_⟩
  · rcases hfs y with ⟨w, hw⟩ | ⟨u, hu⟩
    · refine subset_closure (mem_iUnion₂.2 ⟨w, (hstep w ⟨y, hsys.arc_subset w hw⟩).1, ?_⟩)
      obtain ⟨a, ha, rfl⟩ := hmatch.image_fst w ▸ hw
      rw [hfΦ w a ha]
      exact hmatch.image_snd_subset w (mem_image_of_mem _ ha)
    · -- The point `f y` is the only common point of the sets of a branch, whose arcs come close.
      rw [mem_closure_iff]
      intro O hO hyO
      by_contra hne
      have hcO : ∀ k, (c (branchAddress u k) \ O).Nonempty := fun k =>
        ⟨q (branchAddress u k), hZ.isArcSystem.arc_subset _ (hZ.isArc _ ⟨_, (hu k).2⟩).left_mem,
          fun hqO => hne ⟨_, hqO, mem_iUnion₂.2 ⟨_, ⟨_, (hu k).2⟩,
            (hZ.isArc _ ⟨_, (hu k).2⟩).left_mem⟩⟩⟩
      obtain ⟨z, hz⟩ := IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed
        (fun k => c (branchAddress u k) \ O)
        (fun k => sdiff_subset_sdiff_left (hZ.isArcSystem.cons_subset _ _)) hcO
        ((hZ.isArcSystem.isCompact _).diff hO)
        fun k => ((hZ.isArcSystem.isCompact _).diff hO).isClosed
      rw [mem_iInter] at hz
      have := hZ.isArcSystem.subsingleton_iInter u (mem_iInter.2 fun k => (hz k).1)
        (mem_iInter.2 fun k => (hu k).2)
      exact (hz 0).2 (this ▸ hyO)
  · have hbw : ∀ w, (c w).Nonempty → (b w).Nonempty := by
      intro w
      induction w with
      | nil =>
        rw [hb]
        exact fun _ => univ_nonempty
      | cons k w ih =>
        intro hk
        exact (hΦ w (ih (hk.mono (hZ.isArcSystem.cons_subset k w)))).2.1 hfu k hk
    intro z hz
    rw [← (hΦ w (hbw w hw)).2.2.2.2.1] at hz
    obtain ⟨a, ha, rfl⟩ := hz
    exact ⟨a.1, hfΦ w a ha⟩

end Menger1927
