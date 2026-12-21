module

public import Menger1927.PartIII.Defs
public import Menger1927.PartIII.TypeExample.Function
public import ContinuumTheory.Continuum.CompactQuotient
public import ContinuumTheory.Order.DerivedSetMap
public import ContinuumTheory.Order.LinearSet
public import ContinuumTheory.Order.TypeCriteria
public import Mathlib.Data.Nat.Prime.Int
public import Mathlib.Topology.InductiveDimension.Classes
public import Mathlib.Topology.Metrizable.Urysohn
public import Mathlib.Topology.Separation.CompletelyRegular
public import Mathlib.Topology.UnitInterval

/-! # The counterexamples to the remark of p. 115 (`III:remark-type2-literal`)

For every `α = β + 1` with `1 ≤ β` and `α < ω₁`, and every `n ≥ 1`, a curve `K` with a point `p` of
type `(α, n)` that has arbitrarily small neighbourhoods whose boundaries contain no point of a type
`≧ (α, 2)`. According to the remark of p. 115, each small neighbourhood of `p` has at least `n` such
points on its boundary.

Let `E` be a countable compact space whose `β`-th derived set `T` has `n` points; for the type
`(2, 1)` it can be a convergent sequence with its limit. `K` is the quotient of `[0, 1] × E` that
identifies

* the two points `(s, e)` and `(t, e)` for every `e ∈ T` and every pair `s, t` of `CrossingPair`,
* all points `(1, e)`, `e ∈ E`, and
* all points `(0, e)`, `e ∈ T`.

So `K` consists of the arcs `J(e)`, `e ∈ E - T` (the images of `[0, 1] × {e}`), with one end in
common, and of the curves `C(e)`, `e ∈ T`, to which they converge; `C(e)` is a path that touches
itself in the points `x = {s, t}` that come from the pairs. The point `p` is the common beginning of
the `C(e)`, the image of `(0, e)` for `e ∈ T`.

* A small neighbourhood of `p` contains the beginnings `(0, e)` of the strands of a neighbourhood of
  `T` in `E`, and not their common end, so all these strands meet its boundary. The boundary is thus
  mapped onto a neighbourhood of `T` by the second coordinate, and its `β`-th derived set has at
  least as many points as that of `E`.
* Let `Z` be an open and closed set of `E` that contains `T`. The `β`-th derived set of the boundary
  of the image of `[0, a) × Z` consists of the points `(a, e)`, `e ∈ T`: the boundary is made of the
  points `(a, e)`, `e ∈ Z`, and of the self-touchings of the `C(e)` around `(a, e)`, `e ∈ T`. So `p`
  is of type `(α, n)`.
* If `(s, t)` is a pair and `e ∈ T`, the points `(s, e)` and `(t, e)` are one point `x` of `K`, and
  for an open and closed `Z` with `T ∩ Z = {e}` the `β`-th derived set of the boundary of the image
  of `(s, t) × Z` is contained in `{x}`. So a point `(u, e)` such that `u` lies between the points
  of arbitrarily close pairs is of type `(α, 1)` or of genus `< α`.
* For the function `g` of `exists_crossing_function`, `g s = g t` for all pairs, so `{g < c}`
  defines an open set of `K`, whose boundary lies in `{g = c}`. For `c = 2/5 (2/3)^k` the points `u`
  with `g u = c` lie between the points of arbitrarily close pairs. These open sets, cut off at an
  open and closed set `Z` that contains `T`, are arbitrarily small neighbourhoods of `p`, and no
  point of their boundaries is of a type `≧ (α, 2)`.

The boundaries of these neighbourhoods have uncountably many points of type `(α, 1)`;
`theorem_III_remark_type2` proves the remark for neighbourhoods whose boundaries have only countably
many points of genus `≧ α`, and for `α = 1`.
-/

@[expose] public section

open Set Topology Filter
open scoped Ordinal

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

/-- The union of the strands: `[0, 1] × E`. -/
abbrev Strands (E : Type) : Type := unitInterval × E

/-- The identifications: `(s, e)` and `(t, e)` for `e ∈ T` and the pairs `s, t`; all the points
`(1, e)`; and all the points `(0, e)`, `e ∈ T`. -/
def strandSetoid {E : Type} (T : Finset E) : Setoid (Strands E) where
  r y y' := y = y' ∨ (y.2 = y'.2 ∧ y.2 ∈ T ∧ Partner y.1 y'.1) ∨
    ((y.1 : ℝ) = 1 ∧ (y'.1 : ℝ) = 1) ∨
      (((y.1 : ℝ) = 0 ∧ y.2 ∈ T) ∧ (y'.1 : ℝ) = 0 ∧ y'.2 ∈ T)
  iseqv := by
    refine ⟨fun y => Or.inl rfl, fun {y y'} h => ?_, fun {y y' y''} h h' => ?_⟩
    · rcases h with rfl | ⟨h₁, h₂, h⟩ | ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩
      · exact Or.inl rfl
      · exact Or.inr (Or.inl ⟨h₁.symm, h₁ ▸ h₂, h.symm⟩)
      · exact Or.inr (Or.inr (Or.inl ⟨h₂, h₁⟩))
      · exact Or.inr (Or.inr (Or.inr ⟨h₂, h₁⟩))
    · rcases h with rfl | ⟨h₁, h₂, h⟩ | ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩
      · exact h'
      · rcases h' with rfl | ⟨h₁', h₂', h'⟩ | ⟨h₁', h₂'⟩ | ⟨h₁', h₂'⟩
        · exact Or.inr (Or.inl ⟨h₁, h₂, h⟩)
        · exact Or.inl (Prod.ext (Subtype.ext (h.eq_of_partner h')) (h₁.trans h₁'))
        · exact absurd h₁' h.symm.mem_Ioo.2.ne
        · exact absurd h₁'.1 h.symm.mem_Ioo.1.ne'
      · rcases h' with rfl | ⟨h₁', h₂', h'⟩ | ⟨h₁', h₂'⟩ | ⟨h₁', h₂'⟩
        · exact Or.inr (Or.inr (Or.inl ⟨h₁, h₂⟩))
        · exact absurd h₂ h'.mem_Ioo.2.ne
        · exact Or.inr (Or.inr (Or.inl ⟨h₁, h₂'⟩))
        · exact absurd (h₂.symm.trans h₁'.1) one_ne_zero
      · rcases h' with rfl | ⟨h₁', h₂', h'⟩ | ⟨h₁', h₂'⟩ | ⟨h₁', h₂'⟩
        · exact Or.inr (Or.inr (Or.inr ⟨h₁, h₂⟩))
        · exact absurd h₂.1 h'.mem_Ioo.1.ne'
        · exact absurd (h₁'.symm.trans h₂.1) one_ne_zero
        · exact Or.inr (Or.inr (Or.inr ⟨h₁, h₂'⟩))

/-- The space of the counterexample. -/
def TypeSpace {E : Type} (T : Finset E) : Type := Quotient (strandSetoid T)

/-- The projection of the strands onto the space. -/
def proj {E : Type} (T : Finset E) : Strands E → TypeSpace T := Quotient.mk (strandSetoid T)

section Fibres

variable {E : Type} {T : Finset E}

theorem proj_eq_iff {y y' : Strands E} : proj T y = proj T y' ↔ y = y' ∨
    (y.2 = y'.2 ∧ y.2 ∈ T ∧ Partner y.1 y'.1) ∨ ((y.1 : ℝ) = 1 ∧ (y'.1 : ℝ) = 1) ∨
      (((y.1 : ℝ) = 0 ∧ y.2 ∈ T) ∧ (y'.1 : ℝ) = 0 ∧ y'.2 ∈ T) :=
  Quotient.eq (r := strandSetoid T)

theorem proj_surjective : Function.Surjective (proj T) := Quotient.mk_surjective

theorem proj_one (e e' : E) : proj T (1, e) = proj T (1, e') :=
  proj_eq_iff.2 (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩)))

theorem proj_zero {e e' : E} (he : e ∈ T) (he' : e' ∈ T) : proj T (0, e) = proj T (0, e') :=
  proj_eq_iff.2 (Or.inr (Or.inr (Or.inr ⟨⟨rfl, he⟩, rfl, he'⟩)))

theorem singleton_zero_prod_subset {e : E} (he : e ∈ T) {O : Set (TypeSpace T)}
    (hO : proj T (0, e) ∈ O) : ({0} : Set unitInterval) ×ˢ (T : Set E) ⊆ proj T ⁻¹' O := by
  rintro ⟨x, e'⟩ ⟨rfl, he'⟩
  rw [mem_preimage, proj_zero he' he]
  exact hO

theorem proj_zero_ne_proj_one (e e' : E) : proj T (0, e) ≠ proj T (1, e') := fun h => by
  rcases proj_eq_iff.1 h with h | ⟨-, -, h⟩ | ⟨h, -⟩ | ⟨-, h, -⟩
  · exact zero_ne_one (congrArg Prod.fst h)
  · exact h.mem_Ioo.1.ne' rfl
  · exact zero_ne_one h
  · exact one_ne_zero h

/-- The points of the space whose fibres lie in the set `A` of strands. -/
def inner (T : Finset E) (A : Set (Strands E)) : Set (TypeSpace T) := (proj T '' Aᶜ)ᶜ

theorem mem_inner_iff {A : Set (Strands E)} {z : TypeSpace T} :
    z ∈ inner T A ↔ ∀ y, proj T y = z → y ∈ A :=
  mem_compl_image_compl_iff

theorem inner_subset {A : Set (Strands E)} {U : Set (TypeSpace T)} (h : A ⊆ proj T ⁻¹' U) :
    inner T A ⊆ U := fun z hz => by
  obtain ⟨y, rfl⟩ := proj_surjective z
  exact h (mem_inner_iff.1 hz y rfl)

/-- The fibre of a point `y = (t, e)` of `A` with `t ≠ 1` lies in `A` if `A` contains with `(0, e)`,
`e ∈ T`, all points `(0, e')`, `e' ∈ T`, and if `t` is not a point of a pair or `e ∉ T`. -/
theorem proj_mem_inner {A : Set (Strands E)} {y : Strands E} (hy : y ∈ A) (h1 : (y.1 : ℝ) ≠ 1)
    (h0 : (y.1 : ℝ) = 0 → y.2 ∈ T → ∀ e ∈ T, ((0 : unitInterval), e) ∈ A)
    (hp : y.2 ∈ T → ∀ t, ¬ Partner y.1 t) : proj T y ∈ inner T A := by
  refine mem_inner_iff.2 fun y' hy' => ?_
  rcases proj_eq_iff.1 hy' with rfl | ⟨h₂, h₂', h⟩ | ⟨-, h₂⟩ | ⟨⟨h, h'⟩, h₀, hT⟩
  · exact hy
  · exact absurd h.symm (hp (h₂ ▸ h₂') _)
  · exact absurd h₂ h1
  · have : y' = (0, y'.2) := Prod.ext (Subtype.ext h) rfl
    rw [this]
    exact h0 h₀ hT _ h'

/-- The strand of a point: the second coordinate of a point of its fibre. -/
noncomputable def strandOf (z : TypeSpace T) : E := (Quotient.out z).2

/-- The points of a fibre have the same second coordinate, except over the common end of the strands
and over the common beginning of those of `T`. -/
theorem strandOf_proj {y : Strands E} (h1 : (y.1 : ℝ) ≠ 1) (h0 : ¬ ((y.1 : ℝ) = 0 ∧ y.2 ∈ T)) :
    strandOf (proj T y) = y.2 := by
  have h : proj T (Quotient.out (proj T y)) = proj T y := Quotient.out_eq _
  rcases proj_eq_iff.1 h with h | ⟨h, -⟩ | ⟨-, h⟩ | ⟨-, h⟩
  · exact congrArg Prod.snd h
  · exact h
  · exact absurd h h1
  · exact absurd h h0

end Fibres

/-! ### The topology -/

section Topology

variable {E : Type} [TopologicalSpace E]

instance (T : Finset E) : TopologicalSpace (TypeSpace T) :=
  inferInstanceAs (TopologicalSpace (Quotient (strandSetoid T)))

variable {T : Finset E}

theorem continuous_proj : Continuous (proj T) := continuous_quotient_mk'

theorem continuous_param : Continuous fun y : Strands E => (y.1 : ℝ) :=
  continuous_subtypeVal.comp continuous_fst

variable [T2Space E]

theorem isClosed_strandSetoid (T : Finset E) :
    IsClosed {p : Strands E × Strands E | strandSetoid T p.1 p.2} := by
  have hT : IsClosed (T : Set E) := T.finite_toSet.isClosed
  have h₁ : Continuous fun p : Strands E × Strands E => (p.1.1 : ℝ) :=
    continuous_param.comp continuous_fst
  have h₂ : Continuous fun p : Strands E × Strands E => (p.2.1 : ℝ) :=
    continuous_param.comp continuous_snd
  have h₃ : Continuous fun p : Strands E × Strands E => p.1.2 := by fun_prop
  have h₄ : Continuous fun p : Strands E × Strands E => p.2.2 := by fun_prop
  have : {p : Strands E × Strands E | strandSetoid T p.1 p.2} =
      {p | p.1 = p.2} ∪ (({p | p.1.2 = p.2.2} ∩ {p | p.1.2 ∈ (T : Set E)}) ∩
        (fun p : Strands E × Strands E => ((p.1.1 : ℝ), (p.2.1 : ℝ))) ⁻¹'
          {q : ℝ × ℝ | q.1 = q.2 ∨ Partner q.1 q.2}) ∪
        ({p | (p.1.1 : ℝ) = 1} ∩ {p | (p.2.1 : ℝ) = 1}) ∪
        (({p | (p.1.1 : ℝ) = 0} ∩ {p | p.1.2 ∈ (T : Set E)}) ∩
          ({p | (p.2.1 : ℝ) = 0} ∩ {p | p.2.2 ∈ (T : Set E)})) := by
    ext ⟨y, y'⟩
    constructor
    · rintro (h | ⟨h₁, h₂, h⟩ | h | h)
      · exact Or.inl (Or.inl (Or.inl h))
      · exact Or.inl (Or.inl (Or.inr ⟨⟨h₁, h₂⟩, Or.inr h⟩))
      · exact Or.inl (Or.inr h)
      · exact Or.inr h
    · rintro (((h | ⟨⟨h₁, h₂⟩, h | h⟩) | h) | h)
      · exact Or.inl h
      · exact Or.inl (Prod.ext (Subtype.ext h) h₁)
      · exact Or.inr (Or.inl ⟨h₁, h₂, h⟩)
      · exact Or.inr (Or.inr (Or.inl h))
      · exact Or.inr (Or.inr (Or.inr h))
  rw [this]
  exact (((isClosed_eq continuous_fst continuous_snd).union
    (((isClosed_eq h₃ h₄).inter (hT.preimage h₃)).inter
      (Partner.isClosed_eq_or.preimage (h₁.prodMk h₂)))).union
    ((isClosed_eq h₁ continuous_const).inter (isClosed_eq h₂ continuous_const))).union
    (((isClosed_eq h₁ continuous_const).inter (hT.preimage h₃)).inter
      ((isClosed_eq h₂ continuous_const).inter (hT.preimage h₄)))

variable [CompactSpace E]

theorem isClosedMap_proj : IsClosedMap (proj T) :=
  Setoid.isClosedMap_mk_of_isClosed (isClosed_strandSetoid T)

instance : CompactSpace (TypeSpace T) :=
  inferInstanceAs (CompactSpace (Quotient (strandSetoid T)))

instance : T2Space (TypeSpace T) := Setoid.t2Space_quotient_of_isClosed (isClosed_strandSetoid T)

instance [SecondCountableTopology E] : SecondCountableTopology (TypeSpace T) :=
  Setoid.secondCountableTopology_quotient_of_isClosed (isClosed_strandSetoid T)

theorem isOpen_inner {A : Set (Strands E)} (hA : IsOpen A) : IsOpen (inner T A) :=
  isClosedMap_proj.isOpen_compl_image_compl hA

theorem frontier_inner_subset {A : Set (Strands E)} (hA : IsOpen A) :
    frontier (inner T A) ⊆ proj T '' {y ∈ closure A | ∃ y', proj T y' = proj T y ∧ y' ∉ A} :=
  isClosedMap_proj.frontier_compl_image_compl_subset proj_surjective hA

end Topology

/-! ### The curve -/

section Curve

variable {E : Type} [MetricSpace E] [CompactSpace E] [Countable E] {T : Finset E}

/-- An open set of the strands that contains `{x} × C`, `C` closed, contains a set
`(x - δ, x + δ) × Z` with `Z ⊇ C` open and closed in `E`. -/
theorem exists_box {O : Set (Strands E)} (hO : IsOpen O) {x : unitInterval} {C : Set E}
    (hC : IsClosed C) (hx : {x} ×ˢ C ⊆ O) :
    ∃ δ > 0, ∃ Z : Set E, IsClopen Z ∧ C ⊆ Z ∧
      ∀ y : Strands E, |(y.1 : ℝ) - x| < δ → y.2 ∈ Z → y ∈ O := by
  obtain ⟨u, v, hu, hv, hxu, hCv, huv⟩ :=
    generalized_tube_lemma isCompact_singleton hC.isCompact hO hx
  obtain ⟨δ, hδ, hδu⟩ := Metric.isOpen_iff.1 hu x (hxu rfl)
  obtain ⟨Z, hZ, hCZ, hZv⟩ := exists_clopen_of_closed_subset_open hC hv hCv
  refine ⟨δ, hδ, Z, hZ, hCZ, fun y hy hyZ => huv ⟨hδu ?_, hZv hyZ⟩⟩
  rw [Metric.mem_ball, Subtype.dist_eq, Real.dist_eq]
  exact hy

/-- Every point has arbitrarily small open neighbourhoods with countable frontiers. -/
theorem exists_countable_frontier (z : TypeSpace T) {U : Set (TypeSpace T)} (hU : U ∈ 𝓝 z) :
    ∃ V, IsOpen V ∧ z ∈ V ∧ V ⊆ U ∧ (frontier V).Countable := by
  obtain ⟨O, hOU, hO, hzO⟩ := mem_nhds_iff.1 hU
  have hO' : IsOpen (proj T ⁻¹' O) := hO.preimage continuous_proj
  have hK : IsCompact (proj T ⁻¹' {z}) :=
    (isClosed_singleton.preimage continuous_proj).isCompact
  have hbox : ∀ y ∈ proj T ⁻¹' {z}, ∃ B : Set (Strands E), IsOpen B ∧ y ∈ B ∧
      B ⊆ proj T ⁻¹' O ∧ (frontier B).Countable := by
    rintro ⟨x, e⟩ hy
    obtain ⟨δ, hδ, Z, hZ, heZ, hbox⟩ := exists_box hO' (x := x) (C := {e}) isClosed_singleton
      (by
        rw [singleton_prod_singleton, singleton_subset_iff, mem_preimage,
          show proj T (x, e) = z from hy]
        exact hzO)
    refine ⟨Metric.ball x δ ×ˢ Z, Metric.isOpen_ball.prod hZ.isOpen,
      ⟨Metric.mem_ball_self hδ, heZ rfl⟩, fun w hw => hbox w ?_ hw.2, ?_⟩
    · have hw' := hw.1
      rwa [Metric.mem_ball, Subtype.dist_eq, Real.dist_eq] at hw'
    rw [frontier_prod_eq, hZ.frontier_eq, prod_empty, empty_union]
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
  refine ⟨inner T (⋃ y ∈ t, B y), isOpen_inner hA, mem_inner_iff.2 fun y hy => htc hy,
    (inner_subset (iUnion₂_subset fun y hy => hBO y (ht y hy))).trans hOU, ?_⟩
  have hsub : frontier (inner T (⋃ y ∈ t, B y)) ⊆ proj T '' (frontier (⋃ y ∈ t, B y) ∪
      {s : unitInterval | (∃ t, Partner s t) ∨ (s : ℝ) ∈ ({0, 1} : Set ℝ)} ×ˢ univ) := by
    refine (frontier_inner_subset hA).trans ?_
    rintro _ ⟨y, ⟨hy, y', hyy', hy'⟩, rfl⟩
    refine ⟨y, ?_, rfl⟩
    rcases proj_eq_iff.1 hyy' with rfl | ⟨-, -, h⟩ | ⟨-, h⟩ | ⟨-, h, -⟩
    · exact Or.inl (by rw [hA.frontier_eq]; exact ⟨hy, hy'⟩)
    · exact Or.inr ⟨Or.inl ⟨_, h.symm⟩, mem_univ _⟩
    · exact Or.inr ⟨Or.inr (Or.inr h), mem_univ _⟩
    · exact Or.inr ⟨Or.inr (Or.inl h), mem_univ _⟩
  refine Countable.mono hsub (Countable.image (Countable.union
    (Countable.mono (Finset.frontier_biUnion_subset t B)
      (t.countable_toSet.biUnion fun y hy => hBc y (ht y hy)))
    (Countable.prod ?_ (to_countable _))) _)
  exact (Partner.countable_setOf.preimage_of_injOn Subtype.val_injective.injOn).union
    ((toFinite ({0, 1} : Set ℝ)).countable.preimage_of_injOn Subtype.val_injective.injOn)

omit [CompactSpace E] [Countable E] in
theorem isPreconnected_strand (e : E) :
    IsPreconnected (proj T '' (univ ×ˢ {e} : Set (Strands E))) :=
  (isPreconnected_univ.prod isPreconnected_singleton).image _ continuous_proj.continuousOn

theorem isCurve_typeSpace [Nonempty E] : IsCurve (TypeSpace T) := by
  obtain ⟨e₀⟩ := ‹Nonempty E›
  have hun : (⋃ e : E, proj T '' (univ ×ˢ {e} : Set (Strands E))) = univ := by
    refine eq_univ_of_forall fun z => ?_
    obtain ⟨y, rfl⟩ := proj_surjective z
    exact mem_iUnion.2 ⟨y.2, y, ⟨mem_univ _, rfl⟩, rfl⟩
  refine ⟨inferInstance, { isPreconnected_univ := ?_, toNonempty := ⟨proj T (0, e₀)⟩ },
    fun z U hU => ?_⟩
  · rw [← hun]
    exact isPreconnected_iUnion ⟨proj T (1, e₀), mem_iInter.2 fun e =>
      ⟨(1, e), ⟨mem_univ _, rfl⟩, proj_one e e₀⟩⟩ isPreconnected_strand
  · obtain ⟨V, hV, hzV, hVU, hc⟩ := exists_countable_frontier z hU
    exact ⟨V, hV, hzV, hVU, hc.isTotallyDisconnected⟩

end Curve

/-! ### The boundaries of the images of `(a, b) × Z` -/

/-- A set that has only finitely many points outside each neighbourhood of the finite set `F`
accumulates at most at the points of `F`. -/
theorem derivedSet_subset_of_finite {Y : Type*} [TopologicalSpace Y] [T2Space Y] {S F : Set Y}
    (hF : F.Finite) (h : ∀ W, IsOpen W → F ⊆ W → (S \ W).Finite) : derivedSet S ⊆ F := by
  intro k hk
  by_contra hkF
  obtain ⟨W, U, hW, hU, hFW, hkU, hWU⟩ := hF.isCompact.separation_of_notMem hkF
  have hfin : (S ∩ U).Finite := (h W hW hFW).subset fun y hy =>
    ⟨hy.1, fun hyW => disjoint_left.1 hWU hyW hy.2⟩
  have := (mem_derivedSet_inter_isOpen_iff hU hkU).2 hk
  rw [hfin.derivedSet_eq_empty] at this
  exact this

section Boundary

variable {E : Type}

/-- The points `(x, e)`, `e ∈ Z`. -/
def level (T : Finset E) (x : ℝ) (Z : Set E) : Set (TypeSpace T) :=
  proj T '' {y | (y.1 : ℝ) = x ∧ y.2 ∈ Z}

/-- The points `(s, e)`, `e ∈ T ∩ Z`, for the pairs that are at least as long as the distance from
their point `s` to `x`. -/
def pairEnds (T : Finset E) (x : ℝ) (Z : Set E) : Set (TypeSpace T) :=
  proj T '' {y | y.2 ∈ (T : Set E) ∩ Z ∧ ∃ t, Partner y.1 t ∧ |(y.1 : ℝ) - x| ≤ |(y.1 : ℝ) - t|}

/-- The points `(x, e)`, `e ∈ Z`, and the closure of the set of the points of the pairs around them.
They contain the part near `x` of the boundary of the image of a set `(x, b) × Z` or
`(a, x) × Z`. -/
def ends [TopologicalSpace E] (T : Finset E) (x : ℝ) (Z : Set E) : Set (TypeSpace T) :=
  level T x Z ∪ closure (pairEnds T x Z)

/-- The set `(a, b) × Z` of strands. -/
def box (a b : ℝ) (Z : Set E) : Set (Strands E) := {y | a < y.1 ∧ (y.1 : ℝ) < b ∧ y.2 ∈ Z}

variable {T : Finset E}

theorem level_eq_image (x : unitInterval) (Z : Set E) :
    level T x Z = (fun e => proj T (x, e)) '' Z := by
  ext z
  constructor
  · rintro ⟨y, ⟨hy, hyZ⟩, rfl⟩
    exact ⟨y.2, hyZ, congrArg (proj T) (Prod.ext (Subtype.ext hy.symm) rfl)⟩
  · rintro ⟨e, he, rfl⟩
    exact ⟨(x, e), ⟨rfl, he⟩, rfl⟩

theorem encard_level_le (x : unitInterval) {Z : Set E} (hZ : Z ⊆ T) :
    (level T x Z).encard ≤ T.card := by
  rw [level_eq_image, ← encard_coe_eq_coe_finsetCard]
  exact (encard_image_le _ _).trans (encard_le_encard hZ)

variable [MetricSpace E]

theorem isOpen_box (a b : ℝ) {Z : Set E} (hZ : IsOpen Z) : IsOpen (box a b Z) :=
  (isOpen_lt continuous_const continuous_param).inter
    ((isOpen_lt continuous_param continuous_const).inter (hZ.preimage continuous_snd))

variable [CompactSpace E]

theorem isClosed_ends (x : ℝ) {Z : Set E} (hZ : IsClosed Z) : IsClosed (ends T x Z) :=
  (isClosedMap_proj _ ((isClosed_eq continuous_param continuous_const).inter
    (hZ.preimage continuous_snd))).union isClosed_closure

theorem frontier_inner_box_subset {a b : ℝ} (hb : b < 1) {Z : Set E} (hZ : IsClopen Z)
    (h0 : a < 0 → (T : Set E) ⊆ Z) :
    frontier (inner T (box a b Z)) ⊆ ends T a Z ∪ ends T b Z := by
  refine (frontier_inner_subset (isOpen_box a b hZ.isOpen)).trans ?_
  rintro _ ⟨y, ⟨hy, y', hyy', hy'⟩, rfl⟩
  have hcl : closure (box a b Z) ⊆ {y | a ≤ y.1 ∧ (y.1 : ℝ) ≤ b ∧ y.2 ∈ Z} :=
    closure_minimal (fun y hy => ⟨hy.1.le, hy.2.1.le, hy.2.2⟩)
      ((isClosed_le continuous_const continuous_param).inter ((isClosed_le continuous_param
        continuous_const).inter (hZ.isClosed.preimage continuous_snd)))
  obtain ⟨hay, hyb, hyZ⟩ := hcl hy
  have hends : (y.1 : ℝ) = a ∨ (y.1 : ℝ) = b → proj T y ∈ ends T a Z ∪ ends T b Z := by
    rintro (h | h)
    · exact Or.inl (Or.inl ⟨y, ⟨h, hyZ⟩, rfl⟩)
    · exact Or.inr (Or.inl ⟨y, ⟨h, hyZ⟩, rfl⟩)
  rcases proj_eq_iff.1 hyy' with rfl | ⟨h₂, hT, h⟩ | ⟨-, h⟩ | ⟨⟨h, hT⟩, h', hT'⟩
  · refine hends ?_
    rcases hay.eq_or_lt with h | h
    · exact Or.inl h.symm
    rcases hyb.eq_or_lt with h' | h'
    · exact Or.inr h'
    · exact absurd ⟨h, h', hyZ⟩ hy'
  · have hyT : y.2 ∈ (T : Set E) ∩ Z := ⟨h₂ ▸ hT, hyZ⟩
    by_cases h₁ : a < y'.1
    · have h₃ : b ≤ y'.1 := not_lt.1 fun h₃ => hy' ⟨h₁, h₃, h₂ ▸ hyZ⟩
      refine Or.inr (Or.inr (subset_closure ⟨y, ⟨hyT, y'.1, h.symm, ?_⟩, rfl⟩))
      rw [abs_of_nonpos (by linarith), abs_of_nonpos (by linarith)]
      linarith
    · refine Or.inl (Or.inr (subset_closure ⟨y, ⟨hyT, y'.1, h.symm, ?_⟩, rfl⟩))
      rw [abs_of_nonneg (by linarith), abs_of_nonneg (by linarith [not_lt.1 h₁])]
      linarith [not_lt.1 h₁]
  · linarith
  · refine hends ?_
    rcases hay.eq_or_lt with ha | ha
    · exact Or.inl ha.symm
    rcases hyb.eq_or_lt with hb' | hb'
    · exact Or.inr hb'
    · exact absurd ⟨by linarith, by linarith, h0 (by linarith) hT⟩ hy'

variable [Countable E]

theorem derivedSet_pairEnds_subset (x : unitInterval) (Z : Set E) :
    derivedSet (pairEnds T x Z) ⊆ level T x (T ∩ Z) := by
  have hfin : ((T : Set E) ∩ Z).Finite := T.finite_toSet.subset inter_subset_left
  refine derivedSet_subset_of_finite ?_ fun W hW hFW => ?_
  · rw [level_eq_image]
    exact hfin.image _
  obtain ⟨δ, hδ, Z', -, hZ', hbox⟩ := exists_box (hW.preimage continuous_proj) (x := x)
    hfin.isClosed (by
      rintro ⟨x', e⟩ ⟨rfl, he⟩
      exact hFW ⟨_, ⟨rfl, he⟩, rfl⟩)
  have hpairs : {s : unitInterval | ∃ t, Partner s t ∧ δ ≤ |(s : ℝ) - t|}.Finite := by
    refine (((Partner.finite_setOf_le hδ).image Prod.fst).preimage
      Subtype.val_injective.injOn).subset ?_
    rintro s ⟨t, ht⟩
    exact ⟨(s, t), ht, rfl⟩
  refine ((hpairs.prod T.finite_toSet).image (proj T)).subset ?_
  rintro _ ⟨⟨y, ⟨hyT, t, ht, hle⟩, rfl⟩, hyW⟩
  exact ⟨y, ⟨⟨t, ht, (not_lt.1 fun h => hyW (hbox y h (hZ' hyT))).trans hle⟩, hyT.1⟩, rfl⟩

variable {β : Ordinal.{0}}

/-- The `β`-th derived set of the points around `x` lies in the image of `{x} × (T ∩ Z)`, `T` the
`β`-th derived set of `E`. -/
theorem transfiniteDerivedSet_ends_subset (hβ : 1 ≤ β)
    (hT : iteratedDerivedSet (univ : Set E) β = T) (x : unitInterval) {Z : Set E}
    (hZ : IsClosed Z) :
    transfiniteDerivedSet (ends T x Z) β ⊆ level T x (T ∩ Z) := by
  have hc : Continuous fun e : E => proj T (x, e) := continuous_proj.comp (by fun_prop)
  have h₁ : IsClosed (level T x Z) := by
    rw [level_eq_image]
    exact (hZ.isCompact.image hc).isClosed
  rw [ends, transfiniteDerivedSet_union h₁ isClosed_closure]
  refine union_subset ?_ ?_
  · rw [transfiniteDerivedSet_eq_iteratedDerivedSet h₁, level_eq_image, level_eq_image]
    refine (hZ.isCompact.iteratedDerivedSet_image_subset hc.continuousOn β).trans
      (image_mono fun e he => ⟨?_, iteratedDerivedSet_subset Z β he⟩)
    rw [← hT]
    exact iteratedDerivedSet_mono (subset_univ Z) β he
  · refine (isClosed_closure.transfiniteDerivedSet_antitone hβ).trans ?_
    rw [transfiniteDerivedSet_one, derivedSet_closure]
    exact derivedSet_pairEnds_subset x Z

/-- The `β`-th derived set of the boundary of the image of `(a, b) × Z`, `0 ≤ a` and `b < 1`, lies
in the image of `{a, b} × (T ∩ Z)`, `T` the `β`-th derived set of `E`. -/
theorem transfiniteDerivedSet_frontier_box_subset (hβ : 1 ≤ β)
    (hT : iteratedDerivedSet (univ : Set E) β = T) {a b : unitInterval} (hb : (b : ℝ) < 1)
    {Z : Set E} (hZ : IsClopen Z) :
    transfiniteDerivedSet (frontier (inner T (box a b Z))) β ⊆
      level T a (T ∩ Z) ∪ level T b (T ∩ Z) := by
  refine (transfiniteDerivedSet_mono
    (frontier_inner_box_subset hb hZ fun h => absurd a.2.1 (not_le.2 h)) β).trans ?_
  rw [transfiniteDerivedSet_union (isClosed_ends _ hZ.isClosed) (isClosed_ends _ hZ.isClosed)]
  exact union_subset_union (transfiniteDerivedSet_ends_subset hβ hT a hZ.isClosed)
    (transfiniteDerivedSet_ends_subset hβ hT b hZ.isClosed)

end Boundary

/-! ### The point `p` -/

section Origin

variable {E : Type} [MetricSpace E] [CompactSpace E] [Countable E] {T : Finset E}
  {β : Ordinal.{0}}

/-- The image `p` of the points `(0, e)`, `e ∈ T`, has arbitrarily small open neighbourhoods whose
boundaries have at most as many points in their `β`-th derived sets as `T` has. -/
theorem derivedFrontierLE_origin (hβ : 1 ≤ β) (hT : iteratedDerivedSet (univ : Set E) β = T)
    {e : E} (he : e ∈ T) : DerivedFrontierLE (proj T (0, e)) β T.card := by
  intro U hU
  obtain ⟨O, hOU, hO, hxO⟩ := mem_nhds_iff.1 hU
  obtain ⟨δ, hδ, Z, hZ, hTZ, hbox⟩ := exists_box (hO.preimage continuous_proj)
    T.finite_toSet.isClosed (singleton_zero_prod_subset he hxO)
  let b : unitInterval :=
    ⟨min δ (1 / 2), le_min hδ.le (by norm_num), (min_le_right _ _).trans (by norm_num)⟩
  have hb0 : (0 : ℝ) < b := lt_min hδ (by norm_num)
  have hb1 : (b : ℝ) < 1 := (min_le_right δ (1 / 2)).trans_lt (by norm_num)
  have hmem : ∀ e' ∈ T, ((0 : unitInterval), e') ∈ box (-1) b Z := fun e' he' =>
    ⟨by rw [Icc.coe_zero]; norm_num, by rw [Icc.coe_zero]; exact hb0, hTZ he'⟩
  refine ⟨inner T (box (-1) b Z), isOpen_inner (isOpen_box _ _ hZ.isOpen),
    proj_mem_inner (hmem e he) (by rw [Icc.coe_zero]; norm_num) (fun _ _ => hmem) fun _ t ht =>
      ht.mem_Ioo.1.ne' rfl, (inner_subset fun y hy => ?_).trans hOU, ?_⟩
  · refine hbox y ?_ hy.2.2
    rw [Icc.coe_zero, sub_zero, abs_of_nonneg y.1.2.1]
    exact hy.2.1.trans_le (min_le_left _ _)
  · have hempty : ends T (-1) Z = ∅ := by
      have h₁ : level T (-1) Z = ∅ := by
        refine image_eq_empty.2 (eq_empty_iff_forall_notMem.2 ?_)
        rintro y ⟨hy, -⟩
        linarith [y.1.2.1]
      have h₂ : pairEnds T (-1) Z = ∅ := by
        refine image_eq_empty.2 (eq_empty_iff_forall_notMem.2 ?_)
        rintro y ⟨-, t, ht, hle⟩
        rw [abs_of_nonneg (by linarith [y.1.2.1])] at hle
        linarith [y.1.2.1, ht.abs_sub_le]
      rw [ends, h₁, h₂, closure_empty, empty_union]
    have hsub := frontier_inner_box_subset (T := T) (a := -1) hb1 hZ fun _ => hTZ
    rw [hempty, empty_union] at hsub
    exact (encard_le_encard ((transfiniteDerivedSet_mono hsub β).trans
      (transfiniteDerivedSet_ends_subset hβ hT b hZ.isClosed))).trans
      (encard_level_le b inter_subset_left)

/-- The boundaries of the small neighbourhoods `V` of `p` have at least as many points in their
`β`-th derived sets as `T`: the strands `J(e)` with `e` in a neighbourhood of `T` lead from `V` to
the image of `(1, e)`, so they meet the boundary of `V`, and the second coordinate is a continuous
map of the boundary of `V` whose image contains this neighbourhood of `T`. -/
theorem exists_nhds_card_le_encard (hT : iteratedDerivedSet (univ : Set E) β = T) {e : E}
    (he : e ∈ T) : ∃ U ∈ 𝓝 (proj T (0, e)), ∀ V, IsOpen V → proj T (0, e) ∈ V → V ⊆ U →
      ((T.card : ℕ) : ℕ∞) ≤ (transfiniteDerivedSet (frontier V) β).encard := by
  obtain ⟨U, hU, hUc, hU1⟩ := exists_mem_nhds_isClosed_subset
    (isOpen_compl_singleton.mem_nhds (show proj T (0, e) ∈ ({proj T (1, e)} : Set (TypeSpace T))ᶜ
      from proj_zero_ne_proj_one e e))
  refine ⟨U, hU, fun V hV hpV hVU => ?_⟩
  have h1V : ∀ e', proj T (1, e') ∉ closure V := fun e' h =>
    hU1 (hUc.closure_subset_iff.2 hVU h) (proj_one e' e)
  have hfr : ∀ y, proj T y ∈ frontier V → strandOf (proj T y) = y.2 := by
    intro y hy
    refine strandOf_proj (fun h => h1V y.2 ?_) fun h => ?_
    · have : y = (1, y.2) := Prod.ext (Subtype.ext h) rfl
      exact this ▸ frontier_subset_closure hy
    · have : y = (0, y.2) := Prod.ext (Subtype.ext h.1) rfl
      rw [hV.frontier_eq, this, proj_zero h.2 he] at hy
      exact hy.2 hpV
  have hcont : ContinuousOn strandOf (frontier V) := by
    refine continuousOn_iff_isClosed.2 fun C hC =>
      ⟨proj T '' (univ ×ˢ C), isClosedMap_proj _ (isClosed_univ.prod hC), ?_⟩
    ext z
    obtain ⟨y, rfl⟩ := proj_surjective z
    constructor
    · rintro ⟨h, hz⟩
      rw [mem_preimage, hfr y hz] at h
      exact ⟨⟨y, ⟨mem_univ _, h⟩, rfl⟩, hz⟩
    · rintro ⟨⟨w, ⟨-, hw⟩, hwy⟩, hz⟩
      refine ⟨?_, hz⟩
      rw [mem_preimage]
      rw [← hwy] at hz ⊢
      rw [hfr w hz]
      exact hw
  obtain ⟨δ, hδ, Z, hZ, hTZ, hbox⟩ := exists_box (hV.preimage continuous_proj)
    T.finite_toSet.isClosed (singleton_zero_prod_subset he hpV)
  have hsub : Z ⊆ strandOf '' frontier V := by
    intro e' he'
    obtain ⟨_, ⟨y, ⟨-, hy⟩, rfl⟩, hyV⟩ :=
      (isPreconnected_strand (T := T) e').inter_frontier_nonempty_of_mem (V := V)
        (x := proj T (0, e')) (y := proj T (1, e')) ⟨(0, e'), ⟨mem_univ _, mem_singleton _⟩, rfl⟩
        (hbox (0, e') (by simpa using hδ) he') ⟨(1, e'), ⟨mem_univ _, mem_singleton _⟩, rfl⟩
        fun h => h1V e' (subset_closure h)
    exact ⟨_, hyV, (hfr y hyV).trans hy⟩
  rw [transfiniteDerivedSet_eq_iteratedDerivedSet isClosed_frontier,
    ← encard_coe_eq_coe_finsetCard]
  refine (encard_le_encard fun e' he' => ?_).trans
    (isClosed_frontier.isCompact.encard_iteratedDerivedSet_le_of_subset_image hcont hsub β)
  rw [← univ_inter Z]
  refine (mem_iteratedDerivedSet_inter_isOpen_iff hZ.isOpen β e' (hTZ he')).2 ?_
  rw [hT]
  exact he'

/-! ### The points on the boundaries of the small neighbourhoods of `p` -/

/-- The image of a point `(t, e)` of a strand `e ∉ T`, `0 < t < 1`, has arbitrarily small open
neighbourhoods whose boundaries have empty `β`-th derived sets. -/
theorem genusLE_of_notMem (hβ : 1 ≤ β) (hT : iteratedDerivedSet (univ : Set E) β = T)
    {y : Strands E} (h0 : (0 : ℝ) < y.1) (h1 : (y.1 : ℝ) < 1) (hy : y.2 ∉ T) :
    GenusLE (proj T y) β := by
  intro U hU
  obtain ⟨O, hOU, hO, hxO⟩ := mem_nhds_iff.1 hU
  obtain ⟨δ, hδ, Z, hZ, hyZ, hbox⟩ := exists_box (x := y.1) (C := {y.2})
    ((hO.preimage continuous_proj).inter
      (T.finite_toSet.isClosed.isOpen_compl.preimage continuous_snd)) isClosed_singleton (by
      rw [singleton_prod_singleton, singleton_subset_iff]
      exact ⟨hxO, hy⟩)
  have hTZ : (T : Set E) ∩ Z = ∅ := eq_empty_iff_forall_notMem.2 fun e he =>
    (hbox (y.1, e) (by simpa using hδ) he.2).2 he.1
  obtain ⟨ε, hε, hεδ, hε0, hε1⟩ :
      ∃ ε > 0, ε ≤ δ ∧ 0 ≤ (y.1 : ℝ) - ε ∧ (y.1 : ℝ) + ε < 1 := by
    refine ⟨min δ (min y.1 ((1 - y.1) / 2)), lt_min hδ (lt_min h0 (by linarith)),
      min_le_left _ _, ?_, ?_⟩
    · linarith [(min_le_right δ (min (y.1 : ℝ) ((1 - y.1) / 2))).trans (min_le_left _ _)]
    · linarith [(min_le_right δ (min (y.1 : ℝ) ((1 - y.1) / 2))).trans (min_le_right _ _)]
  let a : unitInterval := ⟨y.1 - ε, hε0, by linarith⟩
  let b : unitInterval := ⟨y.1 + ε, by linarith, hε1.le⟩
  refine ⟨inner T (box a b Z), isOpen_inner (isOpen_box _ _ hZ.isOpen),
    proj_mem_inner ⟨?_, ?_, hyZ rfl⟩ h1.ne (fun h => absurd h h0.ne') fun h => absurd h hy,
    (inner_subset fun w hw => ?_).trans hOU, ?_⟩
  · exact sub_lt_self _ hε
  · exact lt_add_of_pos_right _ hε
  · refine (hbox w ?_ hw.2.2).1
    have h₁ : (y.1 : ℝ) - ε < w.1 := hw.1
    have h₂ : (w.1 : ℝ) < y.1 + ε := hw.2.1
    rw [abs_lt]
    constructor <;> linarith
  · have h := transfiniteDerivedSet_frontier_box_subset hβ hT (a := a) (b := b) hε1 hZ
    rw [hTZ, level_eq_image, level_eq_image, image_empty, image_empty, union_empty] at h
    exact subset_empty_iff.1 h

/-- The image of a point `(u, e)` with `e ∈ T`, such that `u` lies between the points of pairs of
arbitrarily high level and is not a point of a pair, has arbitrarily small open neighbourhoods whose
boundaries have at most one point in their `β`-th derived sets. -/
theorem derivedFrontierLE_of_pairs (hβ : 1 ≤ β) (hT : iteratedDerivedSet (univ : Set E) β = T)
    {u : unitInterval} {e : E} (he : e ∈ T) (h0 : (u : ℝ) ≠ 0) (h1 : (u : ℝ) ≠ 1)
    (hu : ∀ t, ¬ Partner u t)
    (hp : ∀ n : ℕ, ∃ m ≥ n, ∃ s t, CrossingPair m s t ∧ s < u ∧ u < t) :
    DerivedFrontierLE (proj T (u, e)) β 1 := by
  intro U hU
  obtain ⟨O, hOU, hO, hxO⟩ := mem_nhds_iff.1 hU
  have hTe : ((T : Set E) \ {e}).Finite := T.finite_toSet.subset sdiff_subset
  obtain ⟨δ, hδ, Z, hZ, heZ, hbox⟩ := exists_box (x := u) (C := {e})
    ((hO.preimage continuous_proj).inter (hTe.isClosed.isOpen_compl.preimage continuous_snd))
    isClosed_singleton (by
      rw [singleton_prod_singleton, singleton_subset_iff]
      exact ⟨hxO, fun h => h.2 rfl⟩)
  have hTZ : (T : Set E) ∩ Z ⊆ {e} := fun e' he' => by
    by_contra h
    exact (hbox (u, e') (by simpa using hδ) he'.2).2 ⟨he'.1, h⟩
  obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one hδ (by norm_num : (1 / 3 : ℝ) < 1)
  obtain ⟨m, hm, s, t, h, hs, ht⟩ := hp n
  have hlen : t - s < δ := by
    have h₁ : (1 / 3 : ℝ) ^ m ≤ (1 / 3) ^ n :=
      pow_le_pow_of_le_one (by norm_num) (by norm_num) hm
    have h₂ : (0 : ℝ) < (1 / 3) ^ m := by positivity
    rw [h.sub_eq]
    linarith
  obtain ⟨hs01, ht01⟩ := h.mem_Ioo
  let s' : unitInterval := ⟨s, hs01.1.le, hs01.2.le⟩
  let t' : unitInterval := ⟨t, ht01.1.le, ht01.2.le⟩
  refine ⟨inner T (box s' t' Z), isOpen_inner (isOpen_box _ _ hZ.isOpen),
    proj_mem_inner ⟨hs, ht, heZ rfl⟩ h1 (fun h => absurd h h0) fun _ => hu,
    (inner_subset fun y hy => ?_).trans hOU, ?_⟩
  · refine (hbox y ?_ hy.2.2).1
    have h₁ : s < y.1 := hy.1
    have h₂ : (y.1 : ℝ) < t := hy.2.1
    rw [abs_lt]
    constructor <;> linarith
  · have heq : proj T (t', e) = proj T (s', e) :=
      proj_eq_iff.2 (Or.inr (Or.inl ⟨rfl, he, m, Or.inr h⟩))
    have hsub : transfiniteDerivedSet (frontier (inner T (box s' t' Z))) β ⊆ {proj T (s', e)} := by
      refine (transfiniteDerivedSet_frontier_box_subset hβ hT ht01.2 hZ).trans ?_
      rw [level_eq_image, level_eq_image]
      refine union_subset ?_ ?_
      · rintro _ ⟨e', he', rfl⟩
        rw [mem_singleton_iff.1 (hTZ he')]
        exact mem_singleton _
      · rintro _ ⟨e', he', rfl⟩
        rw [mem_singleton_iff.1 (hTZ he')]
        exact heq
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

/-- The point `p` has arbitrarily small open neighbourhoods all of whose boundary points have
arbitrarily small open neighbourhoods whose boundaries have at most one point in their `β`-th
derived sets. -/
theorem exists_neighbourhood_origin (hβ : 1 ≤ β) (hT : iteratedDerivedSet (univ : Set E) β = T)
    {e : E} (he : e ∈ T) {U : Set (TypeSpace T)} (hU : U ∈ 𝓝 (proj T (0, e))) :
    ∃ V, IsOpen V ∧ proj T (0, e) ∈ V ∧ V ⊆ U ∧ ∀ q ∈ frontier V, DerivedFrontierLE q β 1 := by
  obtain ⟨g, hg, hgs⟩ := exists_crossing_function
  obtain ⟨O, hOU, hO, hxO⟩ := mem_nhds_iff.1 hU
  obtain ⟨δ, hδ, Z, hZ, hTZ, hbox⟩ := exists_box (hO.preimage continuous_proj)
    T.finite_toSet.isClosed (singleton_zero_prod_subset he hxO)
  obtain ⟨k, hk⟩ := exists_pow_lt_of_lt_one hδ (by norm_num : (1 / 3 : ℝ) < 1)
  set c : ℝ := 2 / 5 * (2 / 3) ^ (k + 1) with hc
  have hpk : (0 : ℝ) < (2 / 3) ^ k := by positivity
  have hpk1 : (2 / 3 : ℝ) ^ k ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
  have hc0 : 0 < c := by positivity
  have hck : c < 1 / 3 * (2 / 3) ^ k := by
    rw [hc, pow_succ]
    linarith
  have hc1 : c < 1 := by linarith
  let A : Set (Strands E) := {y | g y.1 < c ∧ y.2 ∈ Z}
  have hgc : Continuous fun y : Strands E => g y.1 := hg.continuous.comp continuous_param
  have hA : IsOpen A := (isOpen_lt hgc continuous_const).inter
    (hZ.isOpen.preimage continuous_snd)
  have hmem : ∀ e' ∈ T, ((0 : unitInterval), e') ∈ A := fun e' he' => by
    refine ⟨?_, hTZ he'⟩
    rwa [Icc.coe_zero, hg.zero 0 le_rfl]
  have hnopair : ∀ s t, Partner s t → g s ≠ c := by
    rintro s t ⟨n, h | h⟩ hs
    · obtain ⟨-, b, hb⟩ := h.value hg hgs
      exact level_ne (k + 1) (n + 1) b (hc ▸ hs ▸ hb)
    · obtain ⟨heq, b, hb⟩ := h.value hg hgs
      exact level_ne (k + 1) (n + 1) b (hc ▸ hs ▸ heq ▸ hb)
  refine ⟨inner T A, isOpen_inner hA, proj_mem_inner (hmem e he) (by rw [Icc.coe_zero]; norm_num)
    (fun _ _ => hmem) fun _ t ht => ht.mem_Ioo.1.ne' rfl,
    (inner_subset fun y hy => ?_).trans hOU, fun q hq => ?_⟩
  · refine hbox y ?_ hy.2
    rw [Icc.coe_zero, sub_zero, abs_of_nonneg y.1.2.1]
    exact (lt_of_crossing_lt hg hgs k _ (hy.1.trans hck)).trans hk
  · obtain ⟨y, ⟨hy, y', hyy', hy'⟩, rfl⟩ := frontier_inner_subset hA hq
    have hcl : closure A ⊆ {y | g y.1 ≤ c ∧ y.2 ∈ Z} :=
      closure_minimal (fun y hy => ⟨hy.1.le, hy.2⟩) ((isClosed_le hgc continuous_const).inter
        (hZ.isClosed.preimage continuous_snd))
    obtain ⟨hyc, hyZ⟩ := hcl hy
    have hgy : g y.1 = c := by
      rcases proj_eq_iff.1 hyy' with rfl | ⟨h₂, -, h⟩ | ⟨-, h⟩ | ⟨⟨h, hT'⟩, -⟩
      · exact le_antisymm hyc (not_lt.1 fun h => hy' ⟨h, hyZ⟩)
      · have heq : g y'.1 = g y.1 := by
          obtain ⟨n, h | h⟩ := h
          · exact (h.value hg hgs).1
          · exact (h.value hg hgs).1.symm
        exact le_antisymm hyc (not_lt.1 fun h' => hy' ⟨heq ▸ h', h₂ ▸ hyZ⟩)
      · rw [h, hg.one 1 le_rfl] at hyc
        linarith
      · have : y' = (0, y'.2) := Prod.ext (Subtype.ext h) rfl
        exact absurd (this ▸ hmem _ hT') hy'
    have h0 : (0 : ℝ) < y.1 := not_le.1 fun h => by
      rw [hg.zero _ h] at hgy
      exact hc0.ne hgy
    have h1 : (y.1 : ℝ) < 1 := not_le.1 fun h => by
      rw [hg.one _ h] at hgy
      exact hc1.ne' hgy
    by_cases hy2 : y.2 ∈ T
    · refine derivedFrontierLE_of_pairs hβ hT hy2 h0.ne' h1.ne (fun t ht => hnopair _ _ ht hgy)
        fun n => exists_crossingPair n _ ⟨h0, h1⟩ fun m a ha => ?_
      obtain ⟨b, hb⟩ := exists_crossing_value hg hgs m a
      rw [← ha, hgy] at hb
      exact level_ne (k + 1) m b hb
    · exact (genusLE_of_notMem hβ hT h0 h1 hy2).derivedFrontierLE_zero.mono zero_le_one

end Origin

/-- For every `β < ω₁` and every `n` there is a countable compact metric space whose `β`-th derived
set has `n` points. -/
theorem exists_countable_compactSpace {β : Ordinal.{0}} (hβ : β < ω₁) (n : ℕ) :
    ∃ (E : Type) (_ : MetricSpace E) (_ : CompactSpace E) (_ : Countable E) (T : Finset E),
      T.card = n ∧ iteratedDerivedSet (univ : Set E) β = T := by
  obtain ⟨A, hA, hn⟩ := exists_isCompact_encard_iteratedDerivedSet_eq hβ n
  have hfin : (iteratedDerivedSet A β).Finite := finite_of_encard_eq_coe hn
  have hcount : A.Countable := hA.isClosed.countable_of_iteratedDerivedSet_eq_empty
    (α := β + 1) (by
      rw [iteratedDerivedSet_succ, relDerivedSet_apply, hfin.derivedSet_eq_empty, empty_inter])
  have himg := (IsEmbedding.subtypeVal (p := (· ∈ A))).image_iteratedDerivedSet univ β
  rw [image_univ, Subtype.range_coe_subtype, ofPred_mem_eq] at himg
  have hfin' : (iteratedDerivedSet (univ : Set A) β).Finite :=
    Finite.of_finite_image (himg ▸ hfin) Subtype.val_injective.injOn
  refine ⟨A, inferInstance, isCompact_iff_compactSpace.1 hA, hcount.to_subtype, hfin'.toFinset,
    ?_, hfin'.coe_toFinset.symm⟩
  have h : ((hfin'.toFinset.card : ℕ) : ℕ∞) = n := by
    rw [← encard_coe_eq_coe_finsetCard, hfin'.coe_toFinset, ← hn, ← himg,
      Subtype.val_injective.encard_image]
  exact_mod_cast h

/-- (`III:remark-type2-literal`, p. 115) The counterexamples: for `1 ≤ β < ω₁` and `n ≥ 1` there is
a curve with a point `p` of type `(β + 1, n)` that has arbitrarily small neighbourhoods all of whose
boundary points `q` have arbitrarily small neighbourhoods whose boundaries have at most one point in
their `β`-th derived sets, so that `q` is of genus at most `β` or of type `(β + 1, 1)`. -/
theorem exists_curve {β : Ordinal.{0}} (hβ1 : 1 ≤ β) (hβ : β < ω₁) {n : ℕ} (hn : 1 ≤ n) :
    ∃ (X : Type) (_ : MetricSpace X), IsCurve X ∧ ∃ p : X, HasType p (β + 1) n ∧
      ∀ U ∈ 𝓝 p, ∃ V, IsOpen V ∧ p ∈ V ∧ V ⊆ U ∧ ∀ q ∈ frontier V, DerivedFrontierLE q β 1 := by
  obtain ⟨E, _, _, _, T, rfl, hT⟩ := exists_countable_compactSpace hβ n
  obtain ⟨e, he⟩ := Finset.card_pos.1 hn
  have : Nonempty E := ⟨e⟩
  exact ⟨TypeSpace T, TopologicalSpace.metrizableSpaceMetric (TypeSpace T), isCurve_typeSpace,
    proj T (0, e), hasType_of_le_encard hn (derivedFrontierLE_origin hβ1 hT he)
      (exists_nhds_card_le_encard hT he), fun _ hU => exists_neighbourhood_origin hβ1 hT he hU⟩

end Menger1927.TypeExample
