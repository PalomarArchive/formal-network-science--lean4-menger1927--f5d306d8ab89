module

public import ContinuumTheory.Arc.Subtype
public import Menger1927.PartII.Trees.UniversalComponents

/-! # Part II (p. 110): one step of the decomposition of a tree curve into arcs

The embedding of p. 110 decomposes a tree curve `b` step by step: it chooses an arc `s` of `b`,
then in each closure `b_i` of a component of `b - s` an arc `s_i` from the point at which `b_i`
meets `s` to an end point of `b_i`, and so on.

* `IsTwig b p`: the trees that occur: `b` is a subtree of the tree curve `Y`, with more than one
  point, `p` is an end point of `b`, and `b - {p}` is open in `Y`.
* `IsDecomposition b p s e 𝒞`: `s` is an arc of `b` from `p` to `e`, and `𝒞` is the set of the
  closures of the components of `b - s`, with the properties that the embedding uses.
* `IsTwig.exists_isDecomposition`: a twig `b` has such a decomposition, whose arc contains a given
  point of `b`. It is `isTreeCurve_closure_components` (`II:trees-components`), applied to `b`.
-/

@[expose] public section

open Set Topology

namespace Menger1927

variable {Y : Type*} [MetricSpace Y]

/-- A subtree `b` of more than one point, with an end point `p` such that `b - {p}` is open in the
whole curve: the trees `b_{i₁ i₂ … i_k}` of p. 110, with the points at which they are attached. -/
structure IsTwig (b : Set Y) (p : Y) : Prop where
  /-- `b` is compact. -/
  isCompact : IsCompact b
  /-- `b` is connected. -/
  isConnected : IsConnected b
  /-- `b` has more than one point. -/
  nontrivial : b.Nontrivial
  /-- `b - {p}` is open in the whole space. -/
  isOpen_diff : IsOpen (b \ {p})
  /-- `p` is an end point of `b`. -/
  isEndPoint : ∃ h : p ∈ b, IsEndPoint (⟨p, h⟩ : b)

/-- One step of the decomposition of p. 110: an arc `s` of `b` from `p` to `e`, and the set `𝒞` of
the closures of the components of `b - s`. -/
structure IsDecomposition (b : Set Y) (p : Y) (s : Set Y) (e : Y) (𝒞 : Set (Set Y)) : Prop where
  /-- `s` is an arc from `p` to `e`. -/
  isArc : IsArc s p e
  /-- `s` lies in `b`. -/
  arc_subset : s ⊆ b
  /-- There are countably many closures of components. -/
  countable : 𝒞.Countable
  /-- Their diameters tend to `0`. -/
  finite_le_diam : ∀ ε > 0, {B ∈ 𝒞 | ε ≤ Metric.diam B}.Finite
  /-- Each of them is a twig, attached at the one point it has in common with `s`, a branch point.
  -/
  isTwig : ∀ B ∈ 𝒞, ∃ r ∈ s, r ≠ p ∧ r ≠ e ∧ 3 ≤ cutNumber r ∧ B ∩ s = {r} ∧ IsTwig B r
  /-- They lie in `b`. -/
  subset : ∀ B ∈ 𝒞, B ⊆ b
  /-- Two of them meet only in points of `s`. -/
  inter_subset : ∀ B ∈ 𝒞, ∀ B' ∈ 𝒞, B ≠ B' → B ∩ B' ⊆ s
  /-- With `s`, they fill `b`. -/
  cover : b ⊆ s ∪ ⋃₀ 𝒞
  /-- At an inner point `r` of `s` there are two fewer of them than the order of `r`. -/
  encard : ∀ r ∈ s, r ≠ p → r ≠ e → {B ∈ 𝒞 | r ∈ B}.encard + 2 = cutNumber r

theorem IsTwig.isTreeCurve {b : Set Y} {p : Y} (h : IsTwig b p) (hY : IsTreeCurve Y) :
    IsTreeCurve b :=
  hY.subtype h.isCompact h.isConnected

/-- A tree curve with an end point `p` is a twig. -/
theorem isTwig_univ (hY : IsTreeCurve Y) [Nontrivial Y] {p : Y} (hp : IsEndPoint p) :
    IsTwig (univ : Set Y) p := by
  have := hY.isDendrite
  refine ⟨isCompact_univ, isConnected_univ, nontrivial_univ, ?_, mem_univ p, ?_⟩
  · rw [← compl_eq_univ_sdiff]
    exact isOpen_compl_singleton
  · have := (hY.subtype isCompact_univ isConnected_univ).isDendrite
    rw [isEndPoint_iff_cutNumber_eq_one] at hp ⊢
    exact (cutNumber_subtype_eq_of_mem_nhds Filter.univ_mem).trans hp

/-- A twig `b` with the attaching point `p` is decomposed by an arc from `p` to an end point of `b`
that contains a given point `y` of `b`. -/
theorem IsTwig.exists_isDecomposition (hY : IsTreeCurve Y) {b : Set Y} {p y : Y} (hb : IsTwig b p)
    (hy : y ∈ b) (hyp : y ≠ p) : ∃ s e 𝒞, IsDecomposition b p s e 𝒞 ∧ y ∈ s := by
  have hYd := hY.isDendrite
  have hbt := hb.isTreeCurve hY
  have hbd := hbt.isDendrite
  obtain ⟨hpb, hpe⟩ := hb.isEndPoint
  set p' : b := ⟨p, hpb⟩ with hp'
  have hne : p' ≠ ⟨y, hy⟩ := fun h => hyp (congrArg Subtype.val h).symm
  obtain ⟨e', he', hye'⟩ := exists_cutNumber_eq_one_mem_cutInterval hne
  have hpe1 := isEndPoint_iff_cutNumber_eq_one.1 hpe
  have hpe' : p' ≠ e' := by
    intro h
    rw [← h, cutInterval_self] at hye'
    exact hne hye'.symm
  set s' : Set b := cutInterval p' e' with hs'
  have hs'arc : IsArc s' p' e' := isArc_cutInterval hpe'
  -- The components of `b - s`.
  obtain ⟨-, hcount, hfin, hcomp⟩ := isTreeCurve_closure_components hbt hs'arc hpe
    (isEndPoint_iff_cutNumber_eq_one.2 he')
  set 𝒟 : Set (Set b) := {C | ∃ z ∈ s'ᶜ, C = connectedComponentIn s'ᶜ z} with h𝒟
  have hdata : ∀ C ∈ 𝒟, ∃ r ∈ s', closure C = insert r C ∧ closure C ∩ s' = {r} ∧ r ∉ C ∧
      3 ≤ cutNumber r ∧ IsConnected C ∧ IsOpen C ∧ Disjoint C s' := by
    rintro _ ⟨z, hz, rfl⟩
    obtain ⟨r, hr, -, -, hcl, hinter⟩ :=
      exists_closure_connectedComponentIn_compl_inter hs'arc.isClosed hs'arc.isConnected hz
    obtain ⟨-, q, hq, hqb⟩ := hcomp z hz
    obtain rfl : r = q := singleton_injective (hinter.symm.trans hq)
    exact ⟨r, hr, hcl, hinter, fun h => connectedComponentIn_subset _ _ h hr,
      isBranchPoint_iff_three_le_cutNumber.1 hqb, isConnected_connectedComponentIn_iff.2 hz,
      hs'arc.isClosed.isOpen_compl.connectedComponentIn,
      disjoint_left.2 fun w hw => connectedComponentIn_subset _ _ hw⟩
  have hdisj : ∀ C ∈ 𝒟, ∀ C' ∈ 𝒟, ∀ z, z ∈ C → z ∈ C' → C = C' := by
    rintro _ ⟨u, -, rfl⟩ _ ⟨v, -, rfl⟩ z hz hz'
    rw [connectedComponentIn_eq hz, connectedComponentIn_eq hz']
  let ι : Set b → Set Y := fun C => ((↑) : b → Y) '' closure C
  have hinj : InjOn ι 𝒟 := by
    intro C hC C' hC' h
    have hcl : closure C = closure C' := Subtype.val_injective.image_injective h
    obtain ⟨r, -, -, -, -, -, hCc, -, hCs⟩ := hdata C hC
    obtain ⟨r', hr', hcl', -⟩ := hdata C' hC'
    obtain ⟨z, hz⟩ := hCc.nonempty
    have hz' : z ∈ closure C' := hcl ▸ subset_closure hz
    rw [hcl'] at hz'
    rcases hz' with rfl | hz'
    · exact absurd hr' (disjoint_left.1 hCs hz)
    · exact hdisj C hC C' hC' z hz hz'
  have hdiam : ∀ C, Metric.diam (ι C) = Metric.diam C := fun C =>
    (isometry_subtypeVal.diam_image _).trans (Metric.diam_closure C)
  -- The points of `b` other than `p` have the same order in `b` and in the whole curve.
  have hnhds : ∀ r : b, r ≠ p' → cutNumber r = cutNumber (r : Y) := fun r hr =>
    cutNumber_subtype_eq_of_mem_nhds (Filter.mem_of_superset
      (hb.isOpen_diff.mem_nhds ⟨r.2, fun h => hr (Subtype.ext h)⟩) sdiff_subset)
  have hne3 : ∀ {r q : b}, 3 ≤ cutNumber r → cutNumber q = 1 → r ≠ q := by
    rintro r _ h3 h1 rfl
    rw [h1] at h3
    exact absurd h3 (by norm_num)
  refine ⟨(↑) '' s', e', ι '' 𝒟, ⟨hs'arc.image_val, ?_, hcount.image _, fun ε hε => ?_, ?_, ?_, ?_,
    ?_, ?_⟩, ⟨_, hye', rfl⟩⟩
  · rintro _ ⟨z, -, rfl⟩
    exact z.2
  · refine ((hfin ε hε).image ι).subset ?_
    rintro _ ⟨⟨C, hC, rfl⟩, hε'⟩
    rw [hdiam] at hε'
    exact ⟨C, ⟨hC, hε'⟩, rfl⟩
  · rintro _ ⟨C, hC, rfl⟩
    obtain ⟨r, hr, hcl, hinter, hrC, h3, hCc, hCo, hCs⟩ := hdata C hC
    have hrp : r ≠ p' := hne3 h3 hpe1
    have hBr : ι C \ {(r : Y)} = (↑) '' C := by
      rw [← image_singleton, ← image_sdiff Subtype.val_injective, hcl,
        insert_sdiff_self_of_notMem hrC]
    have hrB : (r : Y) ∈ ι C := ⟨r, hcl ▸ mem_insert _ _, rfl⟩
    refine ⟨r, mem_image_of_mem _ hr, fun h => hrp (Subtype.ext h),
      fun h => hne3 h3 he' (Subtype.ext h), hnhds r hrp ▸ h3, ?_, ?_⟩
    · rw [← image_inter Subtype.val_injective, hinter, image_singleton]
    have hBc : IsCompact (ι C) := isClosed_closure.isCompact.image continuous_subtypeVal
    have hBconn : IsConnected (ι C) := hCc.closure.image _ continuous_subtypeVal.continuousOn
    have hCY : IsPreconnected ((↑) '' C : Set Y) :=
      hCc.isPreconnected.image _ continuous_subtypeVal.continuousOn
    obtain ⟨z, hz⟩ := hCc.nonempty
    have hzB : (z : Y) ∈ ι C := ⟨z, subset_closure hz, rfl⟩
    have hzr : (z : Y) ≠ r := fun h => hrC (Subtype.ext h ▸ hz)
    refine ⟨hBc, hBconn, ⟨z, hzB, r, hrB, hzr⟩, ?_, hrB, ?_⟩
    · rw [hBr]
      obtain ⟨O, hO, hOC⟩ := isOpen_induced_iff.1 hCo
      have : ((↑) '' C : Set Y) = O ∩ (b \ {p}) := by
        ext w
        constructor
        · rintro ⟨w, hw, rfl⟩
          refine ⟨(hOC ▸ hw : w ∈ Subtype.val ⁻¹' O), w.2, fun hwp => ?_⟩
          have : w = p' := Subtype.ext hwp
          exact disjoint_left.1 hCs hw (this ▸ hs'arc.left_mem)
        · rintro ⟨hwO, hwb, -⟩
          exact ⟨⟨w, hwb⟩, (hOC ▸ hwO : (⟨w, hwb⟩ : b) ∈ C), rfl⟩
      rw [this]
      exact hO.inter hb.isOpen_diff
    · have := (hY.subtype hBc hBconn).isDendrite
      rw [isEndPoint_iff_cutNumber_eq_one]
      have hzr' : (⟨z, hzB⟩ : ι C) ≠ ⟨r, hrB⟩ := fun h => hzr (Subtype.mk.inj h)
      refine (cutNumber_eq_one_iff hzr').2 fun u v huv => ?_
      by_contra hcon
      rw [not_or] at hcon
      have hmem : ∀ u : ι C, u ≠ ⟨r, hrB⟩ → (u : Y) ∈ ((↑) '' C : Set Y) := fun u hu =>
        hBr ▸ ⟨u.2, fun h => hu (Subtype.ext h)⟩
      have := hCY.cutInterval_subset (hmem u hcon.1) (hmem v hcon.2)
        (IsEmbedding.subtypeVal.mem_cutInterval_iff.2 huv)
      rw [← hBr] at this
      exact this.2 rfl
  · rintro _ ⟨C, -, rfl⟩ _ ⟨z, -, rfl⟩
    exact z.2
  · rintro _ ⟨C, hC, rfl⟩ _ ⟨C', hC', rfl⟩ hne _ ⟨⟨z, hz, rfl⟩, ⟨z', hz', hzz'⟩⟩
    obtain rfl := Subtype.val_injective hzz'
    obtain ⟨r, hr, hcl, -⟩ := hdata C hC
    obtain ⟨r', hr', hcl', -⟩ := hdata C' hC'
    rw [hcl] at hz
    rw [hcl'] at hz'
    rcases hz with rfl | hz
    · exact mem_image_of_mem _ hr
    · rcases hz' with rfl | hz'
      · exact mem_image_of_mem _ hr'
      · exact absurd (congrArg ι (hdisj C hC C' hC' _ hz hz')) hne
  · intro z hz
    by_cases hzs : (⟨z, hz⟩ : b) ∈ s'
    · exact Or.inl ⟨_, hzs, rfl⟩
    · exact Or.inr ⟨_, ⟨_, ⟨_, hzs, rfl⟩, rfl⟩, _,
        subset_closure (mem_connectedComponentIn hzs), rfl⟩
  · rintro _ ⟨r, hr, rfl⟩ hrp hre
    have hrp' : p' ≠ r := fun h => hrp (congrArg Subtype.val h).symm
    have hre' : e' ≠ r := fun h => hre (congrArg Subtype.val h).symm
    rw [← hnhds r hrp'.symm, ← encard_attachedComponents_add_two hr hrp' hre',
      ← (hinj.mono fun C hC => hC.1 : InjOn ι (attachedComponents s' r)).encard_image]
    congr 2
    ext B
    constructor
    · rintro ⟨⟨C, hC, rfl⟩, z, hz, hzr⟩
      exact ⟨C, ⟨hC, Subtype.val_injective hzr ▸ hz⟩, rfl⟩
    · rintro ⟨C, hC, rfl⟩
      exact ⟨⟨C, hC.1, rfl⟩, r, hC.2, rfl⟩

end Menger1927
