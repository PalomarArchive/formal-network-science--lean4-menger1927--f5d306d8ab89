module

public import Menger1927.PartIII.Defs
public import Menger1927.PartIII.TypeExample.Function
public import ContinuumTheory.Continuum.CompactQuotient
public import ContinuumTheory.Order.DerivedSet
public import Mathlib.Topology.UnitInterval
public import Mathlib.Topology.Instances.ENat
public import Mathlib.Topology.Order.Compact
public import Mathlib.Data.ENat.Lattice
public import Mathlib.Data.Nat.Prime.Int
public import Mathlib.Topology.Metrizable.Urysohn
public import Mathlib.Topology.Separation.CompletelyRegular

/-! # The counterexample to the remark of p. 115 (`III:remark-type2-literal`)

A curve `K` with a point `p` of type `(2, 1)` that has arbitrarily small neighbourhoods whose
boundaries contain no point of type `≧ (2, 2)`. According to the remark of p. 115, applied with
`(α, n) = (2, 1)`, each small neighbourhood of `p` has at least one such point on its boundary.

`K` is the quotient of `[0, 1] × (ω + 1)` that identifies

* the two points `(s, ω)` and `(t, ω)` for every pair `s, t` of `CrossingPair`, and
* all points `(1, n)`, `n ≤ ω`.

So `K` consists of a sequence of arcs `Jₙ` (the images of `[0, 1] × {n}`), with one end in common,
that converge to a curve `C` (the image of `[0, 1] × {ω}`); this limit is a path that touches itself
in the points `x = {s, t}` that come from the pairs. The point `p` is the image of `(0, ω)`.

* A small neighbourhood of `p` contains the ends `(0, n)` of almost all arcs `Jₙ` and not their
  common end, so almost all `Jₙ` have a point on its boundary, which is infinite. So `p` is not of
  genus `1`.
* The boundary of the image of `[0, a) × [N, ω]` accumulates only at the image of `(a, ω)`: it
  consists of the points `(a, n)` and of the self-touchings of the path around `a`. So `p` is of
  genus `2` and of type `(2, 1)`.
* If `(s, t)` is a pair, the points `(s, ω)` and `(t, ω)` are one point `x` of `K`, and the boundary
  of the image of `(s, t) × [N, ω]` accumulates only at `x`. So a point `(u, ω)` that lies between
  the points of arbitrarily close pairs is of type `(2, 1)` or of genus `1`.
* For the function `g` of `exists_crossing_function`, `g s = g t` for all pairs, so `{g < c}`
  defines an open set of `K`, whose boundary lies in `{g = c}`. For `c = 2/5 (2/3)^k` the points `u`
  with `g u = c` lie between the points of arbitrarily close pairs. These open sets, cut off at
  `n ≥ N`, are arbitrarily small neighbourhoods of `p`, and no point of their boundaries is of type
  `≧ (2, 2)`.

The boundary of these neighbourhoods is uncountable; `theorem_III_remark_type2` proves the remark
for neighbourhoods with countable boundaries, and for `α = 1`.
-/

@[expose] public section

open Set Topology Filter

namespace Menger1927.TypeExample

/-! ### The space -/

/-- `s` and `t` form a pair, in one order or the other. -/
def Partner (s t : ℝ) : Prop := ∃ n, CrossingPair n s t ∨ CrossingPair n t s

namespace Partner

variable {s t u : ℝ}

theorem symm (h : Partner s t) : Partner t s := let ⟨n, h⟩ := h; ⟨n, h.symm⟩

theorem mem_Ioo (h : Partner s t) : s ∈ Ioo (0 : ℝ) 1 := by
  obtain ⟨n, h | h⟩ := h
  · exact h.mem_Ioo.1
  · exact h.mem_Ioo.2

theorem eq_of_partner (h : Partner s t) (h' : Partner t u) : s = u := by
  obtain ⟨n, h | h⟩ := h <;> obtain ⟨m, h' | h'⟩ := h'
  · exact absurd rfl (h.unique h').2.2.2
  · exact (h.unique h').2.1 rfl
  · exact (h.unique h').1 rfl
  · exact absurd rfl (h.unique h').2.2.1

theorem abs_sub_eq (h : Partner s t) :
    ∃ n, |s - t| = 1 / 2 * (1 / 3) ^ n ∧ (CrossingPair n s t ∨ CrossingPair n t s) := by
  obtain ⟨n, h⟩ := h
  refine ⟨n, ?_, h⟩
  rcases h with h | h
  · rw [abs_sub_comm, abs_of_pos (by linarith [h.lt]), h.sub_eq]
  · rw [abs_of_pos (by linarith [h.lt]), h.sub_eq]

theorem abs_sub_le (h : Partner s t) : |s - t| ≤ 1 / 2 := by
  obtain ⟨n, h, -⟩ := h.abs_sub_eq
  rw [h]
  have : (1 / 3 : ℝ) ^ n ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
  linarith

/-- Only finitely many pairs have a length at least `δ > 0`. -/
theorem finite_setOf_le {δ : ℝ} (hδ : 0 < δ) :
    {q : ℝ × ℝ | Partner q.1 q.2 ∧ δ ≤ |q.1 - q.2|}.Finite := by
  obtain ⟨N, hN⟩ := exists_pow_lt_of_lt_one hδ (by norm_num : (1 / 3 : ℝ) < 1)
  refine ((finite_lt_nat N).biUnion fun n _ => (CrossingPair.finite_level n).union
    ((CrossingPair.finite_level n).preimage Prod.swap_injective.injOn)).subset ?_
  rintro ⟨s, t⟩ ⟨h, hst⟩
  obtain ⟨n, hn, h⟩ := h.abs_sub_eq
  refine mem_biUnion (x := n) ?_ h
  by_contra hnN
  have h₁ : (1 / 3 : ℝ) ^ n ≤ (1 / 3) ^ N :=
    pow_le_pow_of_le_one (by norm_num) (by norm_num) (not_lt.1 hnN)
  have h₂ : (0 : ℝ) < (1 / 3) ^ n := by positivity
  rw [hn] at hst
  linarith

theorem countable_setOf : {s : ℝ | ∃ t, Partner s t}.Countable := by
  have : {s : ℝ | ∃ t, Partner s t} ⊆ ⋃ n : ℕ, (Prod.fst '' {p : ℝ × ℝ | CrossingPair n p.1 p.2}) ∪
      (Prod.snd '' {p : ℝ × ℝ | CrossingPair n p.1 p.2}) := by
    rintro s ⟨t, n, h | h⟩
    · exact mem_iUnion.2 ⟨n, Or.inl ⟨(s, t), h, rfl⟩⟩
    · exact mem_iUnion.2 ⟨n, Or.inr ⟨(t, s), h, rfl⟩⟩
  exact (countable_iUnion fun n => (((CrossingPair.finite_level n).image _).union
    ((CrossingPair.finite_level n).image _)).countable).mono this

/-- The pairs, with the diagonal, form a closed set: their lengths tend to `0`. -/
theorem isClosed_eq_or : IsClosed {q : ℝ × ℝ | q.1 = q.2 ∨ Partner q.1 q.2} := by
  have : {q : ℝ × ℝ | q.1 = q.2 ∨ Partner q.1 q.2} = ⋂ n : ℕ,
      ({q : ℝ × ℝ | Partner q.1 q.2 ∧ (1 / 3) ^ n ≤ |q.1 - q.2|} ∪
        {q : ℝ × ℝ | |q.1 - q.2| ≤ (1 / 3) ^ n}) := by
    ext ⟨s, t⟩
    simp only [mem_iInter, mem_union, mem_ofPred_eq]
    constructor
    · rintro (h | h) n
      · right
        rw [h, sub_self, abs_zero]
        positivity
      · exact (le_total _ _).imp (fun h' => ⟨h, h'⟩) id
    · intro h
      by_cases hp : Partner s t
      · exact Or.inr hp
      refine Or.inl (sub_eq_zero.1 (abs_eq_zero.1 (le_antisymm ?_ (abs_nonneg _))))
      refine ge_of_tendsto' (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 3)
        (by norm_num)) fun n => (h n).resolve_left fun h' => hp h'.1
  rw [this]
  exact isClosed_iInter fun n => (finite_setOf_le (by positivity)).isClosed.union
    (isClosed_le (by fun_prop) continuous_const)

end Partner

/-- The union of the strands: `[0, 1] × (ω + 1)`. -/
abbrev Strands : Type := unitInterval × ℕ∞

/-- The identifications: `(s, ω)` and `(t, ω)` for the pairs `s, t`, and all points `(1, n)`. -/
def strandSetoid : Setoid Strands where
  r y y' := y = y' ∨ (y.2 = ⊤ ∧ y'.2 = ⊤ ∧ Partner y.1 y'.1) ∨ ((y.1 : ℝ) = 1 ∧ (y'.1 : ℝ) = 1)
  iseqv := by
    refine ⟨fun y => Or.inl rfl, fun {y y'} h => ?_, fun {y y' y''} h h' => ?_⟩
    · rcases h with rfl | ⟨h₁, h₂, h⟩ | ⟨h₁, h₂⟩
      · exact Or.inl rfl
      · exact Or.inr (Or.inl ⟨h₂, h₁, h.symm⟩)
      · exact Or.inr (Or.inr ⟨h₂, h₁⟩)
    · rcases h with rfl | ⟨h₁, h₂, h⟩ | ⟨h₁, h₂⟩
      · exact h'
      · rcases h' with rfl | ⟨h₁', h₂', h'⟩ | ⟨h₁', h₂'⟩
        · exact Or.inr (Or.inl ⟨h₁, h₂, h⟩)
        · exact Or.inl (Prod.ext (Subtype.ext (h.eq_of_partner h')) (h₁.trans h₂'.symm))
        · exact absurd h₁' h.symm.mem_Ioo.2.ne
      · rcases h' with rfl | ⟨h₁', h₂', h'⟩ | ⟨h₁', h₂'⟩
        · exact Or.inr (Or.inr ⟨h₁, h₂⟩)
        · exact absurd h₂ h'.mem_Ioo.2.ne
        · exact Or.inr (Or.inr ⟨h₁, h₂'⟩)

theorem isClosed_strandSetoid : IsClosed {p : Strands × Strands | strandSetoid p.1 p.2} := by
  have : {p : Strands × Strands | strandSetoid p.1 p.2} =
      {p | p.1 = p.2} ∪ (({p | p.1.2 = ⊤} ∩ {p | p.2.2 = ⊤}) ∩
        (fun p : Strands × Strands => ((p.1.1 : ℝ), (p.2.1 : ℝ))) ⁻¹'
          {q : ℝ × ℝ | q.1 = q.2 ∨ Partner q.1 q.2}) ∪
        ({p | (p.1.1 : ℝ) = 1} ∩ {p | (p.2.1 : ℝ) = 1}) := by
    ext ⟨y, y'⟩
    constructor
    · rintro (h | ⟨h₁, h₂, h⟩ | h)
      · exact Or.inl (Or.inl h)
      · exact Or.inl (Or.inr ⟨⟨h₁, h₂⟩, Or.inr h⟩)
      · exact Or.inr h
    · rintro ((h | ⟨⟨h₁, h₂⟩, h | h⟩) | h)
      · exact Or.inl h
      · exact Or.inl (Prod.ext (Subtype.ext h) (h₁.trans h₂.symm))
      · exact Or.inr (Or.inl ⟨h₁, h₂, h⟩)
      · exact Or.inr (Or.inr h)
  rw [this]
  refine ((isClosed_eq (by fun_prop) (by fun_prop)).union (((isClosed_eq (by fun_prop)
    (by fun_prop)).inter (isClosed_eq (by fun_prop) (by fun_prop))).inter
    (Partner.isClosed_eq_or.preimage (by fun_prop)))).union
    ((isClosed_eq (by fun_prop) (by fun_prop)).inter (isClosed_eq (by fun_prop) (by fun_prop)))

/-- The space of the counterexample. -/
def TypeSpace : Type := Quotient strandSetoid

instance : TopologicalSpace TypeSpace := inferInstanceAs (TopologicalSpace (Quotient strandSetoid))

/-- The projection of the strands onto the space. -/
def proj : Strands → TypeSpace := Quotient.mk strandSetoid

theorem proj_eq_iff {y y' : Strands} : proj y = proj y' ↔ y = y' ∨
    (y.2 = ⊤ ∧ y'.2 = ⊤ ∧ Partner y.1 y'.1) ∨ ((y.1 : ℝ) = 1 ∧ (y'.1 : ℝ) = 1) :=
  Quotient.eq (r := strandSetoid)

theorem proj_surjective : Function.Surjective proj := Quotient.mk_surjective

theorem continuous_proj : Continuous proj := continuous_quotient_mk'

theorem isClosedMap_proj : IsClosedMap proj :=
  Setoid.isClosedMap_mk_of_isClosed isClosed_strandSetoid

instance : CompactSpace TypeSpace := inferInstanceAs (CompactSpace (Quotient strandSetoid))

instance : T2Space TypeSpace := Setoid.t2Space_quotient_of_isClosed isClosed_strandSetoid

instance : SecondCountableTopology TypeSpace :=
  Setoid.secondCountableTopology_quotient_of_isClosed isClosed_strandSetoid

/-! ### Neighbourhoods -/

/-- An open set of the strands that contains `(x, ω)` contains the points `(t, n)` with `t` close to
`x` and `n` large. -/
theorem exists_box {O : Set Strands} (hO : IsOpen O) {x : unitInterval} (hx : (x, ⊤) ∈ O) :
    ∃ δ > 0, ∃ M : ℕ, ∀ y : Strands, |(y.1 : ℝ) - x| < δ → (M : ℕ∞) ≤ y.2 → y ∈ O := by
  have h := hO.mem_nhds hx
  rw [nhds_prod_eq, Filter.mem_prod_iff] at h
  obtain ⟨u, hu, v, hv, huv⟩ := h
  obtain ⟨δ, hδ, hδu⟩ := Metric.mem_nhds_iff.1 hu
  obtain ⟨a, ha, hav⟩ := nhds_top_basis.mem_iff.1 hv
  obtain ⟨m, rfl⟩ := ENat.ne_top_iff_exists.1 ha.ne
  refine ⟨δ, hδ, m + 1, fun y hy hm => huv ⟨hδu ?_, hav ?_⟩⟩
  · rw [Metric.mem_ball, Subtype.dist_eq, Real.dist_eq]
    exact hy
  · exact lt_of_lt_of_le (by exact_mod_cast Nat.lt_succ_self m) hm

theorem isOpen_setOf_natCast_le (M : ℕ) : IsOpen {n : ℕ∞ | (M : ℕ∞) ≤ n} := by
  rcases M with _ | M
  · simp
  · have : {n : ℕ∞ | ((M + 1 : ℕ) : ℕ∞) ≤ n} = Ioi (M : ℕ∞) := by
      ext n
      simp only [mem_ofPred_eq, mem_Ioi, Nat.cast_add, Nat.cast_one]
      exact ENat.add_one_le_iff (ENat.natCast_ne_top M)
    rw [this]
    exact isOpen_Ioi

/-- The points of the space whose fibres lie in the set `A` of strands. -/
def inner (A : Set Strands) : Set TypeSpace := (proj '' Aᶜ)ᶜ

theorem mem_inner_iff {A : Set Strands} {z : TypeSpace} : z ∈ inner A ↔ ∀ y, proj y = z → y ∈ A :=
  mem_compl_image_compl_iff

theorem isOpen_inner {A : Set Strands} (hA : IsOpen A) : IsOpen (inner A) :=
  isClosedMap_proj.isOpen_compl_image_compl hA

theorem inner_subset {A : Set Strands} {U : Set TypeSpace} (h : A ⊆ proj ⁻¹' U) : inner A ⊆ U :=
  fun z hz => by
    obtain ⟨y, rfl⟩ := proj_surjective z
    exact h (mem_inner_iff.1 hz y rfl)

theorem frontier_inner_subset {A : Set Strands} (hA : IsOpen A) :
    frontier (inner A) ⊆ proj '' {y ∈ closure A | ∃ y', proj y' = proj y ∧ y' ∉ A} :=
  isClosedMap_proj.frontier_compl_image_compl_subset proj_surjective hA

/-- A point `(t, ω)` is alone in its fibre if `t` is not a point of a pair and `t ≠ 1`. -/
theorem proj_mem_inner {A : Set Strands} {y : Strands} (hy : y ∈ A) (h1 : (y.1 : ℝ) ≠ 1)
    (hp : y.2 = ⊤ → ∀ t, ¬ Partner y.1 t) : proj y ∈ inner A := by
  refine mem_inner_iff.2 fun y' hy' => ?_
  rcases proj_eq_iff.1 hy' with rfl | ⟨-, h₂, h⟩ | ⟨-, h₂⟩
  · exact hy
  · exact absurd h.symm (hp h₂ _)
  · exact absurd h₂ h1

/-! ### The curve -/

/-- Every point has arbitrarily small open neighbourhoods with countable frontiers. -/
theorem exists_countable_frontier (z : TypeSpace) {U : Set TypeSpace} (hU : U ∈ 𝓝 z) :
    ∃ V, IsOpen V ∧ z ∈ V ∧ V ⊆ U ∧ (frontier V).Countable := by
  obtain ⟨O, hOU, hO, hzO⟩ := mem_nhds_iff.1 hU
  have hO' : IsOpen (proj ⁻¹' O) := hO.preimage continuous_proj
  have hK : IsCompact (proj ⁻¹' {z}) := (isClosed_singleton.preimage continuous_proj).isCompact
  have hbox : ∀ y ∈ proj ⁻¹' {z}, ∃ B : Set Strands, IsOpen B ∧ y ∈ B ∧ B ⊆ proj ⁻¹' O ∧
      (frontier B).Countable := by
    rintro ⟨x, n⟩ hy
    have hmem : proj ⁻¹' O ∈ 𝓝 (x, n) :=
      hO'.mem_nhds (show proj (x, n) ∈ O from (show proj (x, n) = z from hy) ▸ hzO)
    rw [nhds_prod_eq, Filter.mem_prod_iff] at hmem
    obtain ⟨u, hu, v, hv, huv⟩ := hmem
    obtain ⟨δ, hδ, hδu⟩ := Metric.mem_nhds_iff.1 hu
    obtain ⟨E, hE, hE', hnE, hEv⟩ : ∃ E : Set ℕ∞, IsOpen E ∧ IsClosed E ∧ n ∈ E ∧ E ⊆ v := by
      rcases eq_or_ne n ⊤ with rfl | hn
      · obtain ⟨a, ha, hav⟩ := nhds_top_basis.mem_iff.1 hv
        obtain ⟨m, rfl⟩ := ENat.ne_top_iff_exists.1 ha.ne
        have hm : (m : ℕ∞) < ((m + 1 : ℕ) : ℕ∞) := by exact_mod_cast Nat.lt_succ_self m
        exact ⟨{n | ((m + 1 : ℕ) : ℕ∞) ≤ n}, isOpen_setOf_natCast_le _, isClosed_Ici,
          (le_top : ((m + 1 : ℕ) : ℕ∞) ≤ ⊤), fun k hk => hav (mem_Ioi.2 (hm.trans_le hk))⟩
      · exact ⟨{n}, ENat.isOpen_singleton hn, isClosed_singleton, rfl,
          singleton_subset_iff.2 (mem_of_mem_nhds hv)⟩
    refine ⟨Metric.ball x δ ×ˢ E, Metric.isOpen_ball.prod hE, ⟨Metric.mem_ball_self hδ, hnE⟩,
      (prod_mono hδu hEv).trans huv, ?_⟩
    rw [frontier_prod_eq, (show IsClopen E from ⟨hE', hE⟩).frontier_eq, prod_empty, empty_union]
    refine Set.Countable.prod ?_ (to_countable _)
    refine (Set.Finite.subset (s := {t : unitInterval | (t : ℝ) ∈ ({x - δ, x + δ} : Set ℝ)})
      ((toFinite _).preimage Subtype.val_injective.injOn) fun t ht => ?_).countable
    have h' := frontier_lt_subset_eq (continuous_id.dist continuous_const) continuous_const ht
    have h'' : |(t : ℝ) - x| = δ := h'
    rcases (abs_eq hδ.le).1 h'' with h | h
    · exact Or.inr (by linarith : (t : ℝ) = x + δ)
    · exact Or.inl (by linarith)
  choose! B hB hyB hBO hBc using hbox
  obtain ⟨t, ht, htc⟩ := hK.elim_nhds_subcover B fun y hy => (hB y hy).mem_nhds (hyB y hy)
  have hA : IsOpen (⋃ y ∈ t, B y) := isOpen_biUnion fun y hy => hB y (ht y hy)
  refine ⟨inner (⋃ y ∈ t, B y), isOpen_inner hA, mem_inner_iff.2 fun y hy => htc hy,
    (inner_subset (iUnion₂_subset fun y hy => hBO y (ht y hy))).trans hOU, ?_⟩
  have hsub : frontier (inner (⋃ y ∈ t, B y)) ⊆ proj '' (frontier (⋃ y ∈ t, B y)) ∪
      (proj '' {y | ∃ t, Partner y.1 t} ∪ {proj (1, ⊤)}) := by
    refine (frontier_inner_subset hA).trans ?_
    rintro _ ⟨y, ⟨hy, y', hyy', hy'⟩, rfl⟩
    rcases proj_eq_iff.1 hyy' with rfl | ⟨-, -, h⟩ | ⟨-, h⟩
    · exact Or.inl ⟨y', by rw [hA.frontier_eq]; exact ⟨hy, hy'⟩, rfl⟩
    · exact Or.inr (Or.inl ⟨y, ⟨_, h.symm⟩, rfl⟩)
    · exact Or.inr (Or.inr (proj_eq_iff.2 (Or.inr (Or.inr ⟨h, rfl⟩))))
  refine Countable.mono hsub (((Countable.mono (Finset.frontier_biUnion_subset t B)
    (t.countable_toSet.biUnion fun y hy => hBc y (ht y hy))).image _).union
    ((Countable.image ?_ _).union (countable_singleton _)))
  have hpc : {s : unitInterval | ∃ t, Partner s t}.Countable :=
    Partner.countable_setOf.preimage_of_injOn Subtype.val_injective.injOn
  have hps : {y : Strands | ∃ t, Partner y.1 t} ⊆ {s : unitInterval | ∃ t, Partner s t} ×ˢ univ :=
    fun y hy => ⟨hy, mem_univ _⟩
  exact (hpc.prod (to_countable univ)).mono hps

theorem proj_one (n : ℕ∞) : proj (1, n) = proj (1, ⊤) :=
  proj_eq_iff.2 (Or.inr (Or.inr ⟨rfl, rfl⟩))

theorem isPreconnected_strand (n : ℕ∞) :
    IsPreconnected (proj '' (univ ×ˢ {n} : Set Strands)) :=
  (isPreconnected_univ.prod isPreconnected_singleton).image _ continuous_proj.continuousOn

theorem isCurve_typeSpace : IsCurve TypeSpace := by
  have hun : (⋃ n : ℕ∞, proj '' (univ ×ˢ {n} : Set Strands)) = univ := by
    refine eq_univ_of_forall fun z => ?_
    obtain ⟨y, rfl⟩ := proj_surjective z
    exact mem_iUnion.2 ⟨y.2, y, ⟨mem_univ _, rfl⟩, rfl⟩
  refine ⟨inferInstance, { isPreconnected_univ := ?_, toNonempty := ⟨proj (0, ⊤)⟩ },
    fun z U hU => ?_⟩
  · rw [← hun]
    exact isPreconnected_iUnion ⟨proj (1, ⊤), mem_iInter.2 fun n =>
      ⟨(1, n), ⟨mem_univ _, rfl⟩, proj_one n⟩⟩ isPreconnected_strand
  · obtain ⟨V, hV, hzV, hVU, hc⟩ := exists_countable_frontier z hU
    exact ⟨V, hV, hzV, hVU, hc.isTotallyDisconnected⟩

/-! ### The boundaries of the images of `(a, b) × [M, ω]` -/

/-- The points `(x, n)`, and the points `(s, ω)` of the pairs that are longer than the distance from
`s` to `x`. They contain the part near `x` of the boundary of the image of a set `(x, b) × [M, ω]`
or `(a, x) × [M, ω]`. -/
def ends (x : ℝ) : Set TypeSpace :=
  proj '' {y | (y.1 : ℝ) = x ∨ (y.2 = ⊤ ∧ ∃ t, Partner y.1 t ∧ |(y.1 : ℝ) - x| ≤ |(y.1 : ℝ) - t|)}

/-- A set that has only finitely many points outside each neighbourhood of `x` accumulates at most
at `x`. -/
theorem derivedSet_subset_singleton_of_finite {Y : Type*} [TopologicalSpace Y] [T2Space Y]
    {S : Set Y} {x : Y} (h : ∀ W ∈ 𝓝 x, (S \ W).Finite) : derivedSet S ⊆ {x} := by
  intro k hk
  by_contra hkx
  obtain ⟨U, W, hU, hW, hkU, hxW, hUW⟩ := t2_separation hkx
  have hfin : (S ∩ U).Finite := (h W (hW.mem_nhds hxW)).subset fun y hy =>
    ⟨hy.1, fun hyW => disjoint_left.1 hUW hy.2 hyW⟩
  have := (mem_derivedSet_inter_isOpen_iff hU hkU).2 hk
  rw [hfin.derivedSet_eq_empty] at this
  exact this

theorem derivedSet_ends_subset (x : unitInterval) : derivedSet (ends x) ⊆ {proj (x, ⊤)} := by
  refine derivedSet_subset_singleton_of_finite fun W hW => ?_
  obtain ⟨O, hOW, hO, hxO⟩ := mem_nhds_iff.1 hW
  obtain ⟨δ, hδ, M, hbox⟩ := exists_box (hO.preimage continuous_proj) hxO
  have hpairs : {s : unitInterval | ∃ t, Partner s t ∧ δ ≤ |(s : ℝ) - t|}.Finite := by
    refine (((Partner.finite_setOf_le hδ).image Prod.fst).preimage
      Subtype.val_injective.injOn).subset ?_
    rintro s ⟨t, ht⟩
    exact ⟨(s, t), ht, rfl⟩
  refine ((((finite_singleton x).prod ((finite_lt_nat M).image ((↑) : ℕ → ℕ∞))).union
    (hpairs.prod (finite_singleton (⊤ : ℕ∞)))).image proj).subset ?_
  rintro _ ⟨⟨y, hy, rfl⟩, hyW⟩
  refine ⟨y, ?_, rfl⟩
  rcases hy with hy | ⟨hy, t, ht, hle⟩
  · refine Or.inl ⟨Subtype.ext hy, ?_⟩
    have hlt : ¬ (M : ℕ∞) ≤ y.2 := fun h => hyW (hOW (hbox y (by rw [hy]; simpa using hδ) h))
    obtain ⟨m, hm⟩ := ENat.ne_top_iff_exists.1 (not_le.1 hlt).ne_top
    refine ⟨m, ?_, hm⟩
    rw [← hm] at hlt
    exact_mod_cast not_le.1 hlt
  · refine Or.inr ⟨⟨t, ht, ?_⟩, hy⟩
    refine (not_lt.1 fun h => hyW (hOW (hbox y h ?_))).trans hle
    rw [hy]
    exact le_top

theorem continuous_param : Continuous fun y : Strands => (y.1 : ℝ) :=
  continuous_subtypeVal.comp continuous_fst

/-- The set `(a, b) × [M, ω]` of strands. -/
def box (a b : ℝ) (M : ℕ) : Set Strands := {y | a < y.1 ∧ (y.1 : ℝ) < b ∧ (M : ℕ∞) ≤ y.2}

theorem isOpen_box (a b : ℝ) (M : ℕ) : IsOpen (box a b M) :=
  (isOpen_lt continuous_const continuous_param).inter
    ((isOpen_lt continuous_param continuous_const).inter
      ((isOpen_setOf_natCast_le M).preimage continuous_snd))

theorem frontier_inner_box_subset {a b : ℝ} (hb : b < 1) (M : ℕ) :
    frontier (inner (box a b M)) ⊆ ends a ∪ ends b := by
  refine (frontier_inner_subset (isOpen_box a b M)).trans ?_
  rintro _ ⟨y, ⟨hy, y', hyy', hy'⟩, rfl⟩
  have hcl : closure (box a b M) ⊆ {y | a ≤ y.1 ∧ (y.1 : ℝ) ≤ b ∧ (M : ℕ∞) ≤ y.2} := by
    refine closure_minimal (fun y hy => ⟨hy.1.le, hy.2.1.le, hy.2.2⟩)
      ((isClosed_le continuous_const continuous_param).inter ((isClosed_le continuous_param
        continuous_const).inter (isClosed_Ici.preimage continuous_snd)))
  obtain ⟨hay, hyb, hMy⟩ := hcl hy
  rcases proj_eq_iff.1 hyy' with rfl | ⟨hy'2, hy2, h⟩ | ⟨-, h⟩
  · rcases hay.eq_or_lt with h | h
    · exact Or.inl ⟨y', Or.inl h.symm, rfl⟩
    rcases hyb.eq_or_lt with h' | h'
    · exact Or.inr ⟨y', Or.inl h', rfl⟩
    · exact absurd ⟨h, h', hMy⟩ hy'
  · by_cases h₁ : a < y'.1
    · have h₂ : b ≤ y'.1 := not_lt.1 fun h₂ => hy' ⟨h₁, h₂, hy'2 ▸ le_top⟩
      refine Or.inr ⟨y, Or.inr ⟨hy2, y'.1, h.symm, ?_⟩, rfl⟩
      rw [abs_of_nonpos (by linarith), abs_of_nonpos (by linarith)]
      linarith
    · refine Or.inl ⟨y, Or.inr ⟨hy2, y'.1, h.symm, ?_⟩, rfl⟩
      rw [abs_of_nonneg (by linarith), abs_of_nonneg (by linarith [not_lt.1 h₁])]
      linarith [not_lt.1 h₁]
  · linarith

/-! ### The point `p` -/

/-- The image of `(0, ω)` has arbitrarily small open neighbourhoods whose boundaries have at most
one accumulation point. -/
theorem derivedFrontierLE_origin : DerivedFrontierLE (proj (0, ⊤)) (1 : Ordinal.{0}) 1 := by
  intro U hU
  obtain ⟨O, hOU, hO, hxO⟩ := mem_nhds_iff.1 hU
  obtain ⟨δ, hδ, M, hbox⟩ := exists_box (hO.preimage continuous_proj) hxO
  have ha : min δ (1 / 2) ∈ Icc (0 : ℝ) 1 :=
    ⟨le_min hδ.le (by norm_num), (min_le_right _ _).trans (by norm_num)⟩
  refine ⟨inner (box (-1) (min δ (1 / 2)) M), isOpen_inner (isOpen_box _ _ _),
    proj_mem_inner ⟨?_, ?_, le_top⟩ ?_ fun _ t ht => ?_, (inner_subset fun y hy => ?_).trans hOU,
    ?_⟩
  · norm_num
  · exact lt_min hδ (by norm_num)
  · norm_num
  · exact ht.mem_Ioo.1.ne' rfl
  · refine hbox y ?_ hy.2.2
    rw [Icc.coe_zero, sub_zero, abs_of_nonneg y.1.2.1]
    exact hy.2.1.trans_le (min_le_left _ _)
  · have hempty : ends (-1) = ∅ := by
      refine image_eq_empty.2 (eq_empty_iff_forall_notMem.2 ?_)
      rintro y (hy | ⟨-, t, ht, hle⟩)
      · linarith [y.1.2.1]
      · rw [abs_of_nonneg (by linarith [y.1.2.1])] at hle
        linarith [y.1.2.1, ht.abs_sub_le]
    have hsub := frontier_inner_box_subset (a := -1)
      ((min_le_right δ (1 / 2)).trans_lt (by norm_num)) M
    rw [hempty, empty_union] at hsub
    rw [transfiniteDerivedSet_one]
    refine (encard_le_encard ((derivedSet_mono _ _ hsub).trans
      (derivedSet_ends_subset ⟨min δ (1 / 2), ha⟩))).trans ?_
    simp

/-- A connected set with a point in `V` and a point outside `V` meets the frontier of `V`. -/
theorem inter_frontier_nonempty {Y : Type*} [TopologicalSpace Y] {S V : Set Y}
    (hS : IsPreconnected S) (h₁ : (S ∩ V).Nonempty) (h₂ : (S \ V).Nonempty) :
    (S ∩ frontier V).Nonempty := by
  by_contra hne
  have hd : ∀ y ∈ S, y ∉ frontier V := fun y hy h => hne ⟨y, hy, h⟩
  obtain ⟨y₁, hy₁, hy₁V⟩ := h₁
  obtain ⟨y₂, hy₂, hy₂V⟩ := h₂
  have hint : ∀ y ∈ S, y ∈ V → y ∈ interior V := fun y hy hyV =>
    by_contra fun h => hd y hy ⟨subset_closure hyV, h⟩
  have hcov : S ⊆ interior V ∪ (closure V)ᶜ := fun y hy => by
    by_cases h : y ∈ closure V
    · exact Or.inl (by_contra fun h' => hd y hy ⟨h, h'⟩)
    · exact Or.inr h
  obtain ⟨y, -, hy, hy'⟩ := hS (interior V) (closure V)ᶜ isOpen_interior
    isClosed_closure.isOpen_compl hcov ⟨y₁, hy₁, hint y₁ hy₁ hy₁V⟩
    ⟨y₂, hy₂, fun h => hd y₂ hy₂ ⟨h, fun h' => hy₂V (interior_subset h')⟩⟩
  exact hy' (subset_closure (interior_subset hy))

/-- The image of `(0, ω)` does not have arbitrarily small open neighbourhoods with finite
boundaries: almost all of the arcs `Jₙ` lead from a neighbourhood of this point to the image of
`(1, ω)`, so they meet its boundary, in points that are different for different `n`. -/
theorem not_genusLE_origin : ¬ GenusLE (proj (0, ⊤)) (1 : Ordinal.{0}) := by
  intro h
  have hne : proj (0, ⊤) ≠ proj (1, ⊤) := fun h => by
    rcases proj_eq_iff.1 h with h | ⟨-, -, h⟩ | ⟨h, -⟩
    · exact zero_ne_one (congrArg Prod.fst h)
    · exact h.mem_Ioo.1.ne' rfl
    · exact zero_ne_one h
  obtain ⟨U, hU, hUc, hU1⟩ := exists_mem_nhds_isClosed_subset
    (isOpen_compl_singleton.mem_nhds (show proj (0, ⊤) ∈ ({proj (1, ⊤)} : Set TypeSpace)ᶜ from hne))
  obtain ⟨V, hV, hpV, hVU, hD⟩ := h U hU
  have h1V : proj (1, ⊤) ∉ closure V := fun h => hU1 (hUc.closure_subset_iff.2 hVU h) rfl
  have hfin : (frontier V).Finite := by
    have h' := (isClosed_frontier (s := V)).isCompact.finite_iteratedDerivedSet_of_succ_eq_empty
      (β := (0 : Ordinal.{0}))
    rw [iteratedDerivedSet_zero, zero_add, ← transfiniteDerivedSet_eq_iteratedDerivedSet
      isClosed_frontier] at h'
    exact h' hD
  obtain ⟨δ, hδ, M, hbox⟩ := exists_box (hV.preimage continuous_proj) hpV
  have hex : ∀ j : ℕ, ∃ x : unitInterval, proj (x, ((M + j : ℕ) : ℕ∞)) ∈ frontier V := by
    intro j
    have hMj : (M : ℕ∞) ≤ ((M + j : ℕ) : ℕ∞) := by exact_mod_cast Nat.le_add_right M j
    obtain ⟨_, ⟨y, ⟨-, hy⟩, rfl⟩, hyV⟩ := inter_frontier_nonempty (V := V)
      (isPreconnected_strand ((M + j : ℕ) : ℕ∞))
      ⟨proj (0, ((M + j : ℕ) : ℕ∞)), ⟨(0, _), ⟨mem_univ _, mem_singleton _⟩, rfl⟩,
        hbox (0, ((M + j : ℕ) : ℕ∞)) (by simpa using hδ) hMj⟩
      ⟨proj (1, ((M + j : ℕ) : ℕ∞)), ⟨(1, _), ⟨mem_univ _, mem_singleton _⟩, rfl⟩, fun h =>
        h1V (subset_closure (proj_one _ ▸ h))⟩
    refine ⟨y.1, ?_⟩
    have : y = (y.1, ((M + j : ℕ) : ℕ∞)) := Prod.ext rfl hy
    exact this ▸ hyV
  choose x hx using hex
  refine infinite_of_injective_forall_mem (f := fun j => proj (x j, ((M + j : ℕ) : ℕ∞)))
    (fun i j hij => ?_) hx hfin
  rcases proj_eq_iff.1 hij with h | ⟨h, -⟩ | ⟨h, -⟩
  · have h' : ((M + i : ℕ) : ℕ∞) = ((M + j : ℕ) : ℕ∞) := congrArg Prod.snd h
    have h'' : M + i = M + j := by exact_mod_cast h'
    omega
  · exact absurd h (ENat.natCast_ne_top _)
  · refine absurd (frontier_subset_closure (hx i)) ?_
    have : proj (x i, ((M + i : ℕ) : ℕ∞)) = proj (1, ⊤) :=
      proj_eq_iff.2 (Or.inr (Or.inr ⟨h, rfl⟩))
    rwa [this]

/-! ### The points on the boundaries of the small neighbourhoods of `p` -/

/-- The image of a point `(t, n)` of a strand `n < ω`, `t < 1`, has arbitrarily small open
neighbourhoods whose boundaries have at most two points. -/
theorem derivedFrontierLE_of_ne_top {y : Strands} (h1 : (y.1 : ℝ) < 1)
    (hn : y.2 ≠ ⊤) : DerivedFrontierLE (proj y) (1 : Ordinal.{0}) 1 := by
  intro U hU
  obtain ⟨O, hOU, hO, hxO⟩ := mem_nhds_iff.1 hU
  have hcont : Continuous fun t : unitInterval => proj (t, y.2) :=
    continuous_proj.comp (by fun_prop)
  obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.1 (hO.preimage hcont) y.1 hxO
  obtain ⟨ε, hε, hεδ, hε1⟩ : ∃ ε > 0, ε ≤ δ ∧ (y.1 : ℝ) + ε < 1 :=
    ⟨min δ ((1 - y.1) / 2), lt_min hδ (by linarith), min_le_left _ _, by
      linarith [min_le_right δ ((1 - (y.1 : ℝ)) / 2)]⟩
  let A : Set Strands := {w | (y.1 : ℝ) - ε < w.1 ∧ (w.1 : ℝ) < y.1 + ε ∧ w.2 = y.2}
  have hA : IsOpen A := (isOpen_lt continuous_const continuous_param).inter
    ((isOpen_lt continuous_param continuous_const).inter
      ((ENat.isOpen_singleton hn).preimage continuous_snd))
  refine ⟨inner A, isOpen_inner hA, proj_mem_inner ⟨by linarith, by linarith, rfl⟩ h1.ne
    fun h => absurd h hn, (inner_subset ?_).trans hOU, ?_⟩
  · rintro ⟨w, n⟩ ⟨h₁, h₂, h₃⟩
    obtain rfl : n = y.2 := h₃
    refine hball ?_
    rw [Metric.mem_ball, Subtype.dist_eq, Real.dist_eq, abs_lt]
    constructor <;> linarith
  · have hcl : closure A ⊆ {w | (y.1 : ℝ) - ε ≤ w.1 ∧ (w.1 : ℝ) ≤ y.1 + ε ∧ w.2 = y.2} := by
      refine closure_minimal (fun w hw => ⟨hw.1.le, hw.2.1.le, hw.2.2⟩)
        ((isClosed_le continuous_const continuous_param).inter ((isClosed_le continuous_param
          continuous_const).inter (isClosed_singleton.preimage continuous_snd)))
    have hfin : (frontier (inner A)).Finite := by
      refine ((((toFinite ({(y.1 : ℝ) - ε, (y.1 : ℝ) + ε} : Set ℝ)).preimage
        (Subtype.val_injective (p := (· ∈ Icc (0 : ℝ) 1))).injOn).prod
          (finite_singleton y.2)).image proj).subset ((frontier_inner_subset hA).trans ?_)
      rintro _ ⟨w, ⟨hw, w', hww', hw'⟩, rfl⟩
      obtain ⟨h₁, h₂, h₃⟩ := hcl hw
      refine ⟨w, ⟨?_, h₃⟩, rfl⟩
      rcases proj_eq_iff.1 hww' with rfl | ⟨-, h, -⟩ | ⟨-, h⟩
      · rcases h₁.eq_or_lt with h | h
        · exact Or.inl h.symm
        rcases h₂.eq_or_lt with h' | h'
        · exact Or.inr h'
        · exact absurd ⟨h, h', h₃⟩ hw'
      · exact absurd (h₃.symm.trans h) hn
      · linarith
    rw [transfiniteDerivedSet_one, hfin.derivedSet_eq_empty]
    simp

/-- The image of a point `(u, ω)` such that `u` lies between the points of pairs of arbitrarily high
level, and is not a point of a pair, has arbitrarily small open neighbourhoods whose boundaries have
at most one accumulation point. -/
theorem derivedFrontierLE_of_pairs {u : unitInterval} (h1 : (u : ℝ) ≠ 1)
    (hu : ∀ t, ¬ Partner u t)
    (hp : ∀ n : ℕ, ∃ m ≥ n, ∃ s t, CrossingPair m s t ∧ s < u ∧ u < t) :
    DerivedFrontierLE (proj (u, ⊤)) (1 : Ordinal.{0}) 1 := by
  intro U hU
  obtain ⟨O, hOU, hO, hxO⟩ := mem_nhds_iff.1 hU
  obtain ⟨δ, hδ, M, hbox⟩ := exists_box (hO.preimage continuous_proj) hxO
  obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one hδ (by norm_num : (1 / 3 : ℝ) < 1)
  obtain ⟨m, hm, s, t, h, hs, ht⟩ := hp n
  have hlen : t - s < δ := by
    have h₁ : (1 / 3 : ℝ) ^ m ≤ (1 / 3) ^ n :=
      pow_le_pow_of_le_one (by norm_num) (by norm_num) hm
    have h₂ : (0 : ℝ) < (1 / 3) ^ m := by positivity
    rw [h.sub_eq]
    linarith
  refine ⟨inner (box s t M), isOpen_inner (isOpen_box _ _ _),
    proj_mem_inner ⟨hs, ht, le_top⟩ h1 fun _ => hu, (inner_subset fun y hy => ?_).trans hOU, ?_⟩
  · refine hbox y ?_ hy.2.2
    rw [abs_lt]
    constructor <;> linarith [hy.1, hy.2.1]
  · obtain ⟨hs01, ht01⟩ := h.mem_Ioo
    let s' : unitInterval := ⟨s, hs01.1.le, hs01.2.le⟩
    let t' : unitInterval := ⟨t, ht01.1.le, ht01.2.le⟩
    have heq : proj (t', ⊤) = proj (s', ⊤) :=
      proj_eq_iff.2 (Or.inr (Or.inl ⟨rfl, rfl, m, Or.inr h⟩))
    have hsub : derivedSet (frontier (inner (box s t M))) ⊆ {proj (s', ⊤)} := by
      refine (derivedSet_mono _ _ (frontier_inner_box_subset ht01.2 M)).trans ?_
      rw [derivedSet_union]
      exact union_subset (derivedSet_ends_subset s') (heq ▸ derivedSet_ends_subset t')
    rw [transfiniteDerivedSet_one]
    exact (encard_le_encard hsub).trans (by simp)

/-- The levels `2/5 (2/3)^k` are not of the form `b / 3^m`. -/
theorem level_ne (k m : ℕ) (b : ℤ) : (2 / 5 * (2 / 3) ^ k : ℝ) ≠ b / 3 ^ m := by
  intro h
  have h3k : (3 : ℝ) ^ k ≠ 0 := by positivity
  have h3m : (3 : ℝ) ^ m ≠ 0 := by positivity
  rw [div_pow] at h
  field_simp at h
  have h' : (2 : ℤ) * 2 ^ k * 3 ^ m = 5 * (3 ^ k * b) := by
    have : (2 : ℝ) * 2 ^ k * 3 ^ m = 5 * (3 ^ k * b) := by linarith
    exact_mod_cast this
  have h5 : Prime (5 : ℤ) := Nat.prime_iff_prime_int.1 Nat.prime_five
  rcases h5.dvd_or_dvd (Dvd.intro _ h'.symm) with h | h
  · rcases h5.dvd_or_dvd h with h | h
    · norm_num at h
    · exact absurd (h5.dvd_of_dvd_pow h) (by norm_num)
  · exact absurd (h5.dvd_of_dvd_pow h) (by norm_num)

/-- The image of `(0, ω)` has arbitrarily small open neighbourhoods all of whose boundary points
have arbitrarily small open neighbourhoods whose boundaries have at most one accumulation point. -/
theorem exists_neighbourhood_origin {U : Set TypeSpace} (hU : U ∈ 𝓝 (proj (0, ⊤))) :
    ∃ V, IsOpen V ∧ proj (0, ⊤) ∈ V ∧ V ⊆ U ∧
      ∀ q ∈ frontier V, DerivedFrontierLE q (1 : Ordinal.{0}) 1 := by
  obtain ⟨g, hg, hgs⟩ := exists_crossing_function
  obtain ⟨O, hOU, hO, hxO⟩ := mem_nhds_iff.1 hU
  obtain ⟨δ, hδ, M, hbox⟩ := exists_box (hO.preimage continuous_proj) hxO
  obtain ⟨k, hk⟩ := exists_pow_lt_of_lt_one hδ (by norm_num : (1 / 3 : ℝ) < 1)
  set c : ℝ := 2 / 5 * (2 / 3) ^ (k + 1) with hc
  have hpk : (0 : ℝ) < (2 / 3) ^ k := by positivity
  have hpk1 : (2 / 3 : ℝ) ^ k ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
  have hc0 : 0 < c := by positivity
  have hck : c < 1 / 3 * (2 / 3) ^ k := by
    rw [hc, pow_succ]
    linarith
  have hc1 : c < 1 := by linarith
  let A : Set Strands := {y | g y.1 < c ∧ (M : ℕ∞) ≤ y.2}
  have hgc : Continuous fun y : Strands => g y.1 := hg.continuous.comp (by fun_prop)
  have hA : IsOpen A := (isOpen_lt hgc continuous_const).inter
    ((isOpen_setOf_natCast_le M).preimage continuous_snd)
  have hnopair : ∀ s t, Partner s t → g s ≠ c := by
    rintro s t ⟨n, h | h⟩ hs
    · obtain ⟨-, b, hb⟩ := h.value hg hgs
      exact level_ne (k + 1) (n + 1) b (hc ▸ hs ▸ hb)
    · obtain ⟨heq, b, hb⟩ := h.value hg hgs
      exact level_ne (k + 1) (n + 1) b (hc ▸ hs ▸ heq ▸ hb)
  refine ⟨inner A, isOpen_inner hA, proj_mem_inner ⟨?_, le_top⟩ (by norm_num) fun _ t ht =>
    ht.mem_Ioo.1.ne' rfl, (inner_subset fun y hy => ?_).trans hOU, fun q hq => ?_⟩
  · change g ((0 : unitInterval) : ℝ) < c
    rwa [Icc.coe_zero, hg.zero 0 le_rfl]
  · refine hbox y ?_ hy.2
    rw [Icc.coe_zero, sub_zero, abs_of_nonneg y.1.2.1]
    exact (lt_of_crossing_lt hg hgs k _ (hy.1.trans hck)).trans hk
  · obtain ⟨y, ⟨hy, y', hyy', hy'⟩, rfl⟩ := frontier_inner_subset hA hq
    have hcl : closure A ⊆ {y | g y.1 ≤ c ∧ (M : ℕ∞) ≤ y.2} :=
      closure_minimal (fun y hy => ⟨hy.1.le, hy.2⟩) ((isClosed_le hgc continuous_const).inter
        (isClosed_Ici.preimage continuous_snd))
    obtain ⟨hyc, hyM⟩ := hcl hy
    have hgy : g y.1 = c := by
      rcases proj_eq_iff.1 hyy' with rfl | ⟨hy'2, hy2, h⟩ | ⟨-, h⟩
      · exact le_antisymm hyc (not_lt.1 fun h => hy' ⟨h, hyM⟩)
      · have heq : g y'.1 = g y.1 := by
          obtain ⟨n, h | h⟩ := h
          · exact (h.value hg hgs).1
          · exact (h.value hg hgs).1.symm
        refine le_antisymm hyc (not_lt.1 fun h' => hy' ⟨heq ▸ h', ?_⟩)
        rw [hy'2]
        exact le_top
      · rw [h, hg.one 1 le_rfl] at hyc
        linarith
    have h0 : (0 : ℝ) < y.1 := not_le.1 fun h => by
      rw [hg.zero _ h] at hgy
      exact hc0.ne hgy
    have h1 : (y.1 : ℝ) < 1 := not_le.1 fun h => by
      rw [hg.one _ h] at hgy
      exact hc1.ne' hgy
    by_cases hn : y.2 = ⊤
    · have hyeq : y = (y.1, ⊤) := Prod.ext rfl hn
      rw [hyeq]
      refine derivedFrontierLE_of_pairs h1.ne (fun t ht => hnopair _ _ ht hgy) fun n =>
        exists_crossingPair n _ ⟨h0, h1⟩ fun m a ha => ?_
      obtain ⟨b, hb⟩ := exists_crossing_value hg hgs m a
      rw [← ha, hgy] at hb
      exact level_ne (k + 1) m b hb
    · exact derivedFrontierLE_of_ne_top h1 hn

/-- (`III:remark-type2-literal`, p. 115) The counterexample: there is a curve with a point `p` that
is not of genus `1` and has arbitrarily small neighbourhoods whose boundaries have at most one
accumulation point, so that `p` is of type `(2, 1)`, and that has arbitrarily small neighbourhoods
all of whose boundary points `q` have this last property, so that `q` is of genus `1` or of type
`(2, 1)`. -/
theorem exists_curve : ∃ (X : Type) (_ : MetricSpace X), IsCurve X ∧ ∃ p : X,
    ¬ GenusLE p (1 : Ordinal.{0}) ∧ DerivedFrontierLE p (1 : Ordinal.{0}) 1 ∧
      ∀ U ∈ 𝓝 p, ∃ V, IsOpen V ∧ p ∈ V ∧ V ⊆ U ∧
        ∀ q ∈ frontier V, DerivedFrontierLE q (1 : Ordinal.{0}) 1 :=
  ⟨TypeSpace, TopologicalSpace.metrizableSpaceMetric TypeSpace, isCurve_typeSpace, proj (0, ⊤),
    not_genusLE_origin, derivedFrontierLE_origin, fun _ hU => exists_neighbourhood_origin hU⟩

end Menger1927.TypeExample
