module

public import ContinuumTheory.Arc.Matching
public import Menger1927.Basic.Data.Set.Encard
public import Menger1927.PartII.Trees.UniversalSystem

/-! # Part II (p. 110): one step of the embedding of a tree curve

"Die abzählbare Menge `t` der auf `s` gelegenen Verzweigungspunkte von `b` möge dabei in die Menge
`T ⊂ S` übergehen. … Dabei ordnen wir jedem Baum `b_{i₁}`, welcher mit `s` einen Punkt `a` gemein
hat, ein Dreieck zu, welches mit `S` jenen Punkt gemein hat, in welchen `a` bei der topologischen
Abbildung von `s` auf `S` übergeführt wurde. … Diesen Bogen nennen wir `s_{i₁}` und bilden ihn
topologisch ab auf die in `D_{i₁}` gelegene Strecke `S_{i₁}`."

`IsDecomposition.exists_matching` carries this out for one arc `s` of a decomposition and an arc
`S` in any metric space, with points `t k ∈ S`, `k ∈ K`, at which the triangles (or other sets) of
the next step are attached: `S` need not be a segment. The condition is that for each branch point
`y` of the tree curve the points `z` of `S` at which at least as many sets are attached as `y`
needs, two fewer than its order, are dense in `S`. If the branch points are dense, and as many sets
are attached at each point `t k` as each branch point needs, every `k ∈ K` is used (`full`); this
is the case of the uniqueness of pp. 110-111.

The map of the arc is found by Cantor's back and forth argument (`IsArc.exists_matching`), which the
paper leaves to the reader.
-/

@[expose] public section

open Set Topology unitInterval

namespace Menger1927

variable {Y Z : Type*} [MetricSpace Y] [MetricSpace Z]

/-- The number of the sets of the next step that are attached at the point `z`: the number of the
`k ∈ K` with `t k = z`. -/
noncomputable def attachedNumber (K : Set ℕ) (t : ℕ → Z) (z : Z) : ℕ∞ :=
  {k ∈ K | t k = z}.encard

omit [MetricSpace Z] in
theorem exists_mem_of_three_le {K : Set ℕ} {t : ℕ → Z} {z : Z} {m : ℕ∞} (hm : 3 ≤ m)
    (h : m ≤ attachedNumber K t z + 2) : ∃ k ∈ K, t k = z := by
  by_contra hne
  have : {k ∈ K | t k = z} = ∅ := by
    ext k
    exact ⟨fun hk => hne ⟨k, hk⟩, fun hk => absurd hk (notMem_empty k)⟩
  rw [attachedNumber, this, encard_empty, zero_add] at h
  exact absurd (hm.trans h) (by norm_num)

/-- The points of `s` and `S` that the map of the arcs has to match. -/
theorem IsDecomposition.exists_sets (hY : IsTreeCurve Y) {b : Set Y} {p : Y} {s : Set Y} {e : Y}
    {𝒞 : Set (Set Y)} (hs : IsDecomposition b p s e 𝒞) {S : Set Z} {q e' : Z} (hS : IsArc S q e')
    {K : Set ℕ} {t : ℕ → Z} (ht : ∀ k ∈ K, t k ∈ S ∧ t k ≠ q ∧ t k ≠ e')
    (hlabel : ∀ y : Y, 3 ≤ cutNumber y →
      S ⊆ closure {z ∈ S | cutNumber y ≤ attachedNumber K t z + 2})
    {full : Prop} (hfull : full → Dense {y : Y | 3 ≤ cutNumber y} ∧
      ∀ y : Y, 3 ≤ cutNumber y → ∀ k ∈ K, attachedNumber K t (t k) + 2 = cutNumber y) :
    ∃ (A : Set Y) (B : Set Z), A.Countable ∧ B.Countable ∧ A ⊆ s \ {p, e} ∧ B ⊆ S \ {q, e'} ∧
      (∀ y ∈ s, y ≠ p → y ≠ e → 3 ≤ cutNumber y → y ∈ A) ∧ s ⊆ closure A ∧
      (∀ a ∈ A, S ⊆ closure {z ∈ B | cutNumber a ≤ attachedNumber K t z + 2}) ∧
      (∀ z ∈ B, s ⊆ closure {a ∈ A | cutNumber a ≤ attachedNumber K t z + 2}) ∧
      (full → (∀ a ∈ A, 3 ≤ cutNumber a) ∧ ∀ k ∈ K, t k ∈ B) := by
  have := hY.isDendrite
  have hbr := countable_setOf_three_le_cutNumber (X := Y)
  by_cases hf : full
  · obtain ⟨hd, heq⟩ := hfull hf
    refine ⟨{y ∈ s | y ≠ p ∧ y ≠ e ∧ 3 ≤ cutNumber y}, t '' K, hbr.mono fun y hy => hy.2.2.2,
      K.to_countable.image t, fun y hy => ⟨hy.1, fun h => h.elim hy.2.1 hy.2.2.1⟩, ?_,
      fun y hy hp he h3 => ⟨hy, hp, he, h3⟩, hs.isArc.subset_closure_three_le_cutNumber hd,
      fun a ha => (hlabel a ha.2.2.2).trans (closure_mono ?_), ?_,
      fun _ => ⟨fun a ha => ha.2.2.2, fun k hk => mem_image_of_mem t hk⟩⟩
    · rintro _ ⟨k, hk, rfl⟩
      exact ⟨(ht k hk).1, fun h => h.elim (ht k hk).2.1 (ht k hk).2.2⟩
    · rintro z ⟨-, hz⟩
      obtain ⟨k, hk, rfl⟩ := exists_mem_of_three_le ha.2.2.2 hz
      exact ⟨mem_image_of_mem t hk, hz⟩
    · rintro _ ⟨k, hk, rfl⟩
      refine (hs.isArc.subset_closure_three_le_cutNumber hd).trans (closure_mono fun a ha => ?_)
      exact ⟨ha, (heq a ha.2.2.2 k hk).ge⟩
  · -- The branch points on `s`, and a countable dense set of other inner points of `s`.
    have hD : ({p, e} ∪ {y : Y | 3 ≤ cutNumber y}).Countable :=
      ((countable_singleton e).insert p).union hbr
    obtain ⟨A₂, hA₂s, hA₂c, hA₂d⟩ := (TopologicalSpace.IsSeparable.of_separableSpace
      (s \ ({p, e} ∪ {y : Y | 3 ≤ cutNumber y}))).exists_countable_dense_subset
    have hA₂ : s ⊆ closure A₂ := (hs.isArc.subset_closure_sdiff_of_countable hD).trans
      (closure_minimal hA₂d isClosed_closure)
    have hA₂2 : ∀ a ∈ A₂, ∀ n : ℕ∞, cutNumber a ≤ n + 2 := fun a ha n => by
      have h : ¬ 3 ≤ cutNumber a := fun h => (hA₂s ha).2 (Or.inr h)
      rw [not_le] at h
      exact (Order.le_of_lt_add_one (h.trans_eq (by norm_num))).trans le_add_self
    -- For each `m`, a countable dense set of points of `S` at which enough sets are attached.
    have hsepS : TopologicalSpace.IsSeparable S := hS.isCompact.isSeparable
    have hB : ∀ m : ℕ∞, ∃ B ⊆ {z ∈ S | z ≠ q ∧ z ≠ e' ∧ m ≤ attachedNumber K t z + 2},
        B.Countable ∧ {z ∈ S | z ≠ q ∧ z ≠ e' ∧ m ≤ attachedNumber K t z + 2} ⊆ closure B :=
      fun m => (hsepS.mono (sep_subset _ _)).exists_countable_dense_subset
    choose B hBS hBc hBd using hB
    have hB2 : S ⊆ closure (B 2) := by
      refine (hS.subset_closure_sdiff_of_countable ((countable_singleton e').insert q)).trans
        (closure_minimal (fun z hz => hBd 2 ⟨hz.1, fun h => hz.2 (Or.inl h),
          fun h => hz.2 (Or.inr h), le_add_self⟩) isClosed_closure)
    refine ⟨{y ∈ s | y ≠ p ∧ y ≠ e ∧ 3 ≤ cutNumber y} ∪ A₂, ⋃ m, B m,
      (hbr.mono fun y (hy : y ∈ {y ∈ s | y ≠ p ∧ y ≠ e ∧ 3 ≤ cutNumber y}) => hy.2.2.2).union hA₂c,
        countable_iUnion hBc, ?_, ?_,
      fun y hy hp he h3 => Or.inl ⟨hy, hp, he, h3⟩, hA₂.trans (closure_mono subset_union_right), ?_,
      fun z _ => hA₂.trans (closure_mono fun a ha => ⟨Or.inr ha, hA₂2 a ha _⟩),
      fun h => absurd h hf⟩
    · rintro y (hy | hy)
      · exact ⟨hy.1, fun h => h.elim hy.2.1 hy.2.2.1⟩
      · exact ⟨(hA₂s hy).1, fun h => (hA₂s hy).2 (Or.inl h)⟩
    · refine iUnion_subset fun m z hz => ?_
      have := hBS m hz
      exact ⟨this.1, fun h => h.elim this.2.1 this.2.2.1⟩
    · rintro a (ha | ha)
      · refine (hlabel a ha.2.2.2).trans (closure_minimal (fun z hz => ?_) isClosed_closure)
        obtain ⟨k, hk, hkz⟩ := exists_mem_of_three_le ha.2.2.2 hz.2
        have hz' := ht k hk
        rw [hkz] at hz'
        refine closure_mono (fun w hw => ?_) (hBd (cutNumber a) ⟨hz.1, hz'.2.1, hz'.2.2, hz.2⟩)
        exact ⟨mem_iUnion.2 ⟨_, hw⟩, (hBS _ hw).2.2.2⟩
      · exact hB2.trans (closure_mono fun z hz => ⟨mem_iUnion.2 ⟨2, hz⟩, hA₂2 a ha _⟩)

/-- One step of the embedding of p. 110: a bijection of the arc `s` of a decomposition onto an arc
`S`, given by the set `Φ` of its pairs, and an injective assignment of numbers `k ∈ K` to the trees
of the next step, such that the point at which the `k`-th tree is attached is mapped to `t k`. -/
theorem IsDecomposition.exists_matching (hY : IsTreeCurve Y) {b : Set Y} {p : Y} {s : Set Y} {e : Y}
    {𝒞 : Set (Set Y)} (hs : IsDecomposition b p s e 𝒞) {S : Set Z} {q e' : Z} (hS : IsArc S q e')
    {K : Set ℕ} {t : ℕ → Z} (ht : ∀ k ∈ K, t k ∈ S ∧ t k ≠ q ∧ t k ≠ e')
    (hlabel : ∀ y : Y, 3 ≤ cutNumber y →
      S ⊆ closure {z ∈ S | cutNumber y ≤ attachedNumber K t z + 2})
    {full : Prop} (hfull : full → Dense {y : Y | 3 ≤ cutNumber y} ∧
      ∀ y : Y, 3 ≤ cutNumber y → ∀ k ∈ K, attachedNumber K t (t k) + 2 = cutNumber y) :
    ∃ (C : ℕ → Set Y) (r : ℕ → Y) (Φ : Set (Y × Z)), IsNumbering 𝒞 s C r ∧
      (∀ k, (C k).Nonempty → k ∈ K ∧ (r k, t k) ∈ Φ) ∧ (full → ∀ k ∈ K, (C k).Nonempty) ∧
      IsCompact Φ ∧ Prod.fst '' Φ = s ∧ Prod.snd '' Φ = S ∧ InjOn Prod.fst Φ ∧ InjOn Prod.snd Φ ∧
      (p, q) ∈ Φ := by
  obtain ⟨A, B, hAc, hBc, hAs, hBS, hbrA, hAd, hAB, hBA, hfullA⟩ :=
    hs.exists_sets hY hS ht hlabel hfull
  obtain ⟨γ, δ, hγ, hδ, hγs, hδS, hmem, hrel⟩ :=
    hs.isArc.exists_matching hS hAc hBc hAs hBS hAd hAB hBA
  -- The trees attached at the point `γ u` get numbers of sets attached at `δ u`.
  have hcount : ∀ u : I, γ u ∈ A → {D ∈ 𝒞 | γ u ∈ D}.encard ≤ {k ∈ K | t k = δ u}.encard ∧
      (full → ∀ k ∈ K, t k = δ u → {k ∈ K | t k = δ u}.encard ≤ {D ∈ 𝒞 | γ u ∈ D}.encard) := by
    intro u hu
    obtain ⟨hus, hu'⟩ := hAs hu
    have h := hs.encard (γ u) hus (fun h => hu' (Or.inl h)) fun h => hu' (Or.inr h)
    have h2 : (2 : ℕ∞) ≠ ⊤ := by norm_num
    refine ⟨?_, fun hf k hk hku => ?_⟩
    · have := hrel u hu
      rw [← h] at this
      exact (ENat.add_le_add_iff_right h2).1 this
    · have := (hfull hf).2 (γ u) ((hfullA hf).1 _ hu) k hk
      rw [← h, hku] at this
      exact ((ENat.add_le_add_iff_right h2).1 this.le)
  have hex : ∀ u : I, ∃ f : Set Y → ℕ, γ u ∈ A → MapsTo f {D ∈ 𝒞 | γ u ∈ D} {k ∈ K | t k = δ u} ∧
      InjOn f {D ∈ 𝒞 | γ u ∈ D} ∧
      (full → SurjOn f {D ∈ 𝒞 | γ u ∈ D} {k ∈ K | t k = δ u}) := by
    intro u
    by_cases hu : γ u ∈ A
    · obtain ⟨f, hf₁, hf₂, hf₃⟩ := Set.exists_injOn_of_encard_le
        (hs.countable.mono (sep_subset _ _)) (hcount u hu).1
      refine ⟨f, fun _ => ⟨hf₁, hf₂, fun hf k hk => ?_⟩⟩
      exact hf₃ (Set.to_countable _) ((hcount u hu).2 hf k hk.1 hk.2) hk
    · exact ⟨fun _ => 0, fun h => absurd h hu⟩
  choose f hf using hex
  -- The parameter of the point at which a tree is attached.
  have hpar : ∀ D ∈ 𝒞, ∃ u : I, D ∩ s = {γ u} ∧ γ u ∈ A ∧ γ u ∈ D := by
    intro D hD
    obtain ⟨x, hx, hxp, hxe, h3, hDx, -⟩ := hs.isTwig D hD
    obtain ⟨u, rfl⟩ := hγs ▸ hx
    have : γ u ∈ D ∩ s := hDx ▸ mem_singleton _
    exact ⟨u, hDx, hbrA _ hx hxp hxe h3, this.1⟩
  choose! u hu huA huD using hpar
  have hinj : InjOn (fun D => f (u D) D) 𝒞 := by
    intro D hD D' hD' h
    have h₁ := (hf (u D) (huA D hD)).1 ⟨hD, huD D hD⟩
    have h₂ := (hf (u D') (huA D' hD')).1 ⟨hD', huD D' hD'⟩
    have hk : f (u D) D = f (u D') D' := h
    have huu : u D = u D' := hδ.injective (h₁.2.symm.trans ((congrArg t hk).trans h₂.2))
    rw [← huu] at hk
    exact (hf (u D) (huA D hD)).2.1 ⟨hD, huD D hD⟩ ⟨hD', huu ▸ huD D' hD'⟩ hk
  have hsU : ∀ D ∈ 𝒞, ⋃₀ {D' ∈ 𝒞 | f (u D') D' = f (u D) D} = D := by
    intro D hD
    have : {D' ∈ 𝒞 | f (u D') D' = f (u D) D} = {D} := by
      ext D'
      refine ⟨fun h => hinj h.1 hD h.2, ?_⟩
      rintro rfl
      exact ⟨hD, rfl⟩
    rw [this, sUnion_singleton]
  have hused : ∀ k, (⋃₀ {D ∈ 𝒞 | f (u D) D = k}).Nonempty → ∃ D ∈ 𝒞, f (u D) D = k ∧
      ⋃₀ {D ∈ 𝒞 | f (u D) D = k} = D := by
    rintro _ ⟨x, D, ⟨hD, rfl⟩, -⟩
    exact ⟨D, hD, rfl, hsU D hD⟩
  have hr : ∀ k, ∃ r : Y, ∀ D ∈ 𝒞, f (u D) D = k → r = γ (u D) := by
    intro k
    by_cases h : ∃ D ∈ 𝒞, f (u D) D = k
    · obtain ⟨D, hD, rfl⟩ := h
      exact ⟨γ (u D), fun D' hD' h => by rw [hinj hD' hD h]⟩
    · exact ⟨p, fun D hD h' => absurd ⟨D, hD, h'⟩ h⟩
  choose r hr using hr
  refine ⟨fun k => ⋃₀ {D ∈ 𝒞 | f (u D) D = k}, r, range fun v => (γ v, δ v),
    ⟨fun k hk => ?_, fun k hk => ?_, fun D hD => ⟨_, hsU D hD⟩, fun k l hkl hk h => ?_⟩,
    fun k hk => ?_, fun hfu k hk => ?_, ?_, ?_, ?_, ?_, ?_, 0, ?_⟩
  · obtain ⟨D, hD, -, hDk⟩ := hused k hk
    exact hDk.symm ▸ hD
  · obtain ⟨D, hD, hfD, hDk⟩ := hused k hk
    rw [hDk, hr k D hD hfD, hu D hD]
  · obtain ⟨D, hD, hfD, hDk⟩ := hused k hk
    obtain ⟨D', hD', hfD', hDl⟩ := hused l (h ▸ hk)
    have : D = D' := hDk.symm.trans (h.trans hDl)
    exact hkl (hfD.symm.trans (this ▸ hfD'))
  · obtain ⟨D, hD, hfD, -⟩ := hused k hk
    have h := (hf (u D) (huA D hD)).1 ⟨hD, huD D hD⟩
    rw [hfD] at h
    exact ⟨h.1, u D, Prod.ext (hr k D hD hfD).symm h.2.symm⟩
  · have hkB := (hfullA hfu).2 k hk
    obtain ⟨v, hv⟩ : t k ∈ range δ := hδS ▸ (hBS hkB).1
    have hvA : γ v ∈ A := (hmem v).2 (hv ▸ hkB)
    obtain ⟨D, ⟨hD, hvD⟩, hfD⟩ := (hf v hvA).2.2 hfu ⟨hk, hv.symm⟩
    have huv : u D = v := by
      have : γ v ∈ D ∩ s := ⟨hvD, (hAs hvA).1⟩
      rw [hu D hD] at this
      exact (hγ.injective (mem_singleton_iff.1 this)).symm
    exact ⟨γ v, D, ⟨hD, by rw [huv]; exact hfD⟩, hvD⟩
  · exact isCompact_range (γ.continuous.prodMk δ.continuous)
  · rw [← range_comp]
    exact hγs
  · rw [← range_comp]
    exact hδS
  · rintro _ ⟨v, rfl⟩ _ ⟨w, rfl⟩ h
    rw [hγ.injective h]
  · rintro _ ⟨v, rfl⟩ _ ⟨w, rfl⟩ h
    rw [hδ.injective h]
  · exact Prod.ext γ.source δ.source

end Menger1927
