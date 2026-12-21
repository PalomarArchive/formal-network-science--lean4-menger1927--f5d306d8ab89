module

public import Menger1927.PartIII.Defs
public import ContinuumTheory.Order.LinearSet
public import ContinuumTheory.Order.PlaneFan
public import Mathlib.Analysis.Calculus.Deriv.Inv
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
public import Mathlib.Analysis.Convex.Segment

/-! # Part III, the examples (pp. 112 and 114)

* The cone over a linear set (`III:type-exists`, p. 112): "Die Existenz von Punkten des Typus
  `(α, n)` erkennt man, indem man alle Punkte einer linearen Menge `A`, deren `(α - 1)`-te
  Ableitung genau `n` Punkte enthält, mit einem Punkt `q` ausserhalb der die Menge `A` tragenden
  Geraden durch Strecken verbindet. Die Summe aller dieser Strecken ist im Punkt `q` vom Typus
  `(α, n)`. In ähnlicher Weise zeigt man die Existenz von Punkten des Typus `(α, ω)`."
* The curve `y = sin(1/x)` (`III:sine`, p. 112).
* A point of limit genus (`III:limit-genus`, p. 112), which can be an isolated point of the points
  of highest genus of a curve (`III:limit-isolated`, p. 114, footnote 1).

The plane is `ℝ × ℝ`; its metric (the maximum of the coordinate distances) gives the usual
topology, and every notion here is topological. A curve in the plane is a set `K` with
`IsCurve K`, and the genus and type of a point of `K` are those in `K`.

## Readings

* The linear set `A` is compact (closed and bounded): otherwise the union of the segments is not
  compact, and not a curve. The line carrying it is the first axis, and `q` any point off it;
  any line and point off it are carried there by an affine homeomorphism of the plane.
* The sine curve: with `x > 0` as printed, the set is closed but not bounded, hence not a curve;
  the types are local, and those of the points of `x = 0` are those in any bounded piece
  `0 < x ≤ c` with the segment. Its points with `x > 0` are regular (of type `(1, 2)`,
  `III:sine-graph`), so "die halbregulären Punkte" of the claim are the semiregular points that are
  not regular (of order `ℵ₀`), the points of the segment.
* Menger gives no ambient space for the examples of type `(α, ω)` and of limit genus; they are
  stated in the plane, where his constructions live (cones over linear sets, shrinking to a point).

## The proofs

* The cone is Menger's construction. Its argument, which he leaves out, is the projection from `q`
  onto the line of `A` (`ContinuumTheory.Order.PlaneFan`): it maps the frontier of a neighbourhood
  of `q` cut out by a parallel to the line one-to-one into `A`, and the frontier of any
  neighbourhood of `q` that contains no point of the line onto `A`, and a continuous image of a
  compact set has no larger derived sets.
* "In ähnlicher Weise", for the types `(α, ω)`: segments from `q` towards the points of a linear
  set, shortened so that their ends converge to `q`. With whole segments the set `A` would have
  infinitely many points in its `(α - 1)`-th derived set, hence, being compact, a point in the
  `α`-th, and the genus of `q` would exceed `α`. The same construction, over sets whose derived sets
  are empty from higher and higher finite orders on, gives the point of genus `ω` that the paper
  describes, and the other points of that curve have finite genus.
* The linear sets with a given derived set are built by transfinite recursion
  (`ContinuumTheory.Order.LinearSet`).
* The sine curve: the frontiers of small rectangles for the upper bounds; for the lower bounds, the
  arcs of the curve between two consecutive extrema, each of which leaves a small neighbourhood of a
  point of the segment.

## References

* K. Menger, *Zur allgemeinen Kurventheorie*, Fund. Math. 10 (1927), 96-115, pp. 112 and 114.
-/

@[expose] public section

open Set Topology Ordinal Filter

namespace Menger1927

/-- The union of the segments joining `q` to the points of `A` ("die Summe aller dieser
Strecken"). -/
def cone (q : ℝ × ℝ) (A : Set (ℝ × ℝ)) : Set (ℝ × ℝ) :=
  ⋃ a ∈ A, segment ℝ q a

/-- The cone over a set on the first axis is the fan of full segments over its first coordinates. -/
theorem cone_eq_planeFan {A : Set (ℝ × ℝ)} (hAL : ∀ a ∈ A, a.2 = 0) (q : ℝ × ℝ) :
    cone q A = planeFan q (Prod.fst '' A) fun _ => 1 := by
  rw [cone, planeFan, biUnion_image]
  refine iUnion₂_congr fun a ha => ?_
  rw [one_smul, show ((a.1, 0) : ℝ × ℝ) = a from Prod.ext rfl (hAL a ha).symm, add_comm,
    sub_add_cancel]

/-- (`III:type-exists-cone`, p. 112) Let `A` be a compact set on the first axis whose `β`-th
derived set has exactly `n ≥ 1` points, and `q` a point off the axis. The union of the segments
joining `q` to the points of `A` is a curve, and `q` is a point of it of type `(β + 1, n)`. The
projection from `q` onto the axis compares the frontiers of the small neighbourhoods of `q` with
`A`. -/
theorem cone_hasType {A : Set (ℝ × ℝ)} (hA : IsCompact A) (hAL : ∀ a ∈ A, a.2 = 0)
    {q : ℝ × ℝ} (hq : q.2 ≠ 0) {β : Ordinal.{0}} {n : ℕ} (hn : 1 ≤ n)
    (hAn : (transfiniteDerivedSet A β).encard = n) :
    IsCurve (cone q A) ∧ ∃ h : q ∈ cone q A, HasType (⟨q, h⟩ : cone q A) (β + 1) n := by
  have hinj : InjOn Prod.fst A := fun a ha b hb hab =>
    Prod.ext hab ((hAL a ha).trans (hAL b hb).symm)
  have hA' : IsCompact (Prod.fst '' A) := hA.image continuous_fst
  have hAn' : (iteratedDerivedSet (Prod.fst '' A) β).encard = n := by
    rw [← hA.image_iteratedDerivedSet_of_injOn continuous_fst.continuousOn hinj,
      (hinj.mono (iteratedDerivedSet_subset A β)).encard_image,
      ← transfiniteDerivedSet_eq_iteratedDerivedSet hA.isClosed, hAn]
  have he : iteratedDerivedSet (Prod.fst '' A) (β + 1) = ∅ := by
    rw [iteratedDerivedSet_succ, relDerivedSet_apply,
      (finite_of_encard_eq_coe hAn').derivedSet_eq_empty, empty_inter]
  have hne : (Prod.fst '' A).Nonempty := by
    refine Nonempty.mono (iteratedDerivedSet_subset _ β) (encard_pos.1 ?_)
    rw [hAn']
    exact_mod_cast hn
  rw [cone_eq_planeFan hAL]
  have hr : ∀ a ∈ Prod.fst '' A, (0 : ℝ) ≤ 1 := fun _ _ => zero_le_one
  have hsep : ∀ δ > (0 : ℝ), {a ∈ Prod.fst '' A | δ ≤ 1} ⊆ Prod.fst '' A := fun _ _ =>
    sep_subset _ _
  refine ⟨isCurve_planeFan hA' (hA'.isClosed.countable_of_iteratedDerivedSet_eq_empty he) hne
    continuousOn_const, mem_planeFan_vertex hne, ?_⟩
  refine hasType_of_derivedFrontierLE_iff (by exact_mod_cast hn)
    ((genusLE_planeFan_vertex_iff hq hA' continuousOn_const hr _ _).2 fun δ hδ =>
      subset_empty_iff.1 (he ▸ iteratedDerivedSet_mono (hsep δ hδ) (β + 1))) fun m => ?_
  rw [derivedFrontierLE_planeFan_vertex_iff hq hA' continuousOn_const hr]
  refine ⟨fun h => ?_, fun h δ hδ => ?_⟩
  · have := h 1 one_pos
    simp only [le_refl, and_true, ofPred_mem_eq] at this
    rwa [hAn'] at this
  · exact ((encard_le_encard (iteratedDerivedSet_mono (hsep δ hδ) β)).trans hAn'.le).trans h

/-- (`III:type-exists`, p. 112) For every isolated ordinal `α = β + 1` of the first or second
number class and every `n ≥ 1`, some plane curve has a point of type `(α, n)`: the vertex of the
cone over a compact linear set whose `β`-th derived set has `n` points. -/
theorem theorem_III_type_exists {β : Ordinal.{0}} (hβ : β + 1 < ω₁) {n : ℕ} (hn : 1 ≤ n) :
    ∃ K : Set (ℝ × ℝ), IsCurve K ∧ ∃ p : K, HasType p (β + 1) n := by
  obtain ⟨A, hA, hAn⟩ := exists_isCompact_encard_iteratedDerivedSet_eq
    ((Order.lt_add_one_iff.2 le_rfl).trans hβ) n
  have he : IsEmbedding fun a : ℝ => ((a, 0) : ℝ × ℝ) := isEmbedding_prodMkLeft 0
  have hA' : IsCompact ((fun a : ℝ => ((a, 0) : ℝ × ℝ)) '' A) := hA.image he.continuous
  obtain ⟨hK, h, ht⟩ := cone_hasType hA' (by rintro _ ⟨a, -, rfl⟩; rfl) (q := (0, 1)) one_ne_zero
    hn (β := β) (by
      rw [transfiniteDerivedSet_eq_iteratedDerivedSet hA'.isClosed, ← he.image_iteratedDerivedSet,
        he.injective.encard_image, hAn])
  exact ⟨_, hK, _, ht⟩

/-- The fan with vertex `(0, 1)` over the union of `0` and of compact sets `A k ⊆ (0, 1]` converging
to `0`, the segment towards `(a, 0)` shortened to the part `a` of it, is a curve if the sets `A k`
have finite derived sets of some orders, and the genus and the sizes of the derived sets of the
frontiers at its vertex are those of the parts `[δ, ∞)`, `δ > 0`, of the union. Each other point
lies over a point `a ≠ 0` of the union, and has genus at most `α` if `a` is not in the `α`-th
derived set of the union. -/
theorem isCurve_nullFan {A : ℕ → Set ℝ} {c : ℕ → ℝ} {β : ℕ → Ordinal.{0}}
    (hAc : ∀ k, IsCompact (A k)) (hA : ∀ k, A k ⊆ Ioc 0 1)
    (hnull : ∀ U ∈ 𝓝 (0 : ℝ), {k | ¬ A k ⊆ U}.Finite)
    (hc : ∀ k, iteratedDerivedSet (A k) (β k) = {c k}) :
    IsCurve (planeFan (0, 1) (insert 0 (⋃ k, A k)) id) ∧
      ∃ h : ((0, 1) : ℝ × ℝ) ∈ planeFan (0, 1) (insert 0 (⋃ k, A k)) id,
        (∀ α, GenusLE (⟨_, h⟩ : planeFan (0, 1) (insert 0 (⋃ k, A k)) id) α ↔
          ∀ δ > 0, iteratedDerivedSet {a ∈ insert 0 (⋃ k, A k) | δ ≤ id a} α = ∅) ∧
        (∀ α (m : ℕ), DerivedFrontierLE (⟨_, h⟩ : planeFan (0, 1) (insert 0 (⋃ k, A k)) id) α m ↔
          ∀ δ > 0, (iteratedDerivedSet {a ∈ insert 0 (⋃ k, A k) | δ ≤ id a} α).encard ≤ m) ∧
        ∀ z : planeFan (0, 1) (insert 0 (⋃ k, A k)) id, z ≠ ⟨_, h⟩ → ∃ a ≠ 0,
          ∀ α, a ∉ iteratedDerivedSet (insert 0 (⋃ k, A k)) α → GenusLE z α := by
  have hT : IsCompact (insert 0 (⋃ k, A k)) := isCompact_insert_iUnion hAc hnull
  have hTc : (insert 0 (⋃ k, A k)).Countable :=
    (countable_iUnion fun k => (hAc k).isClosed.countable_of_iteratedDerivedSet_eq_empty
      (iteratedDerivedSet_eq_empty_of_eq_singleton (hc k)
        (Order.lt_add_one_iff.2 le_rfl))).insert 0
  have hr : ∀ a ∈ insert 0 (⋃ k, A k), 0 ≤ id a := by
    rintro a (rfl | ha)
    · exact le_rfl
    · obtain ⟨k, hk⟩ := mem_iUnion.1 ha
      exact (hA k hk).1.le
  have hq : ((0, 1) : ℝ × ℝ).2 ≠ 0 := one_ne_zero
  refine ⟨isCurve_planeFan hT hTc (insert_nonempty _ _) continuousOn_id,
    mem_planeFan_vertex (insert_nonempty _ _),
    fun α => genusLE_planeFan_vertex_iff hq hT continuousOn_id hr _ α,
    fun α m => derivedFrontierLE_planeFan_vertex_iff hq hT continuousOn_id hr _ α m,
    fun z hz => ?_⟩
  have hzq : (z : ℝ × ℝ) ≠ (0, 1) := fun h => hz (Subtype.ext h)
  have hz0 := fanHeight_pos_of_ne hq hr z.2 hzq
  have hza : fanHeight (0, 1) z ≤ fanProj (0, 1) z := ((planeFan_spec hq hr z.2).2.2 hz0.ne').2.1
  exact ⟨fanProj (0, 1) z, (hz0.trans_le hza).ne',
    fun α hα => genusLE_planeFan_of_ne hq hT hTc continuousOn_id hr hzq hα⟩

/-- (`III:type-exists-omega`, p. 112) "In ähnlicher Weise zeigt man die Existenz von Punkten des
Typus `(α, ω)`": for every isolated ordinal `α = β + 1` of the first or second number class, some
plane curve has a point of type `(α, ω)`. It is the common end `q` of segments directed towards the
points of a linear set, the union of `0` and of compact sets `A k` converging to `0`, the `β`-th
derived set of each being a point; the segment towards `a` is shortened to its part `a`, so that a
small neighbourhood of `q` leaves out only the segments over finitely many of the sets `A k`, and
over as many as one wishes if it is small enough. -/
theorem theorem_III_type_exists_omega {β : Ordinal.{0}} (hβ : β + 1 < ω₁) :
    ∃ K : Set (ℝ × ℝ), IsCurve K ∧ ∃ p : K, HasType p (β + 1) ⊤ := by
  have hβ' : β < ω₁ := (Order.lt_add_one_iff.2 le_rfl).trans hβ
  obtain ⟨A, c, hAc, hA, hnull, hc, hci⟩ := exists_null_family_iteratedDerivedSet
    (β := fun _ => β) fun _ => exists_isCompact_iteratedDerivedSet_eq_singleton hβ'
  obtain ⟨hK, h, hg, hd, -⟩ := isCurve_nullFan hAc hA hnull hc
  refine ⟨_, hK, ⟨_, h⟩, hasType_of_derivedFrontierLE_iff le_top
    ((hg _).2 fun δ hδ => iteratedDerivedSet_sep_le_insert_iUnion_eq_empty hAc hnull
      (fun k => iteratedDerivedSet_eq_empty_of_eq_singleton (hc k) (Order.lt_add_one_iff.2 le_rfl))
      hδ) fun m => ⟨fun hm => ?_, fun hm => absurd hm (by simp)⟩⟩
  obtain ⟨δ, hδ, hsub⟩ := exists_pos_forall_lt_subset_sep_le hAc hA (m + 1)
  have h1 : (c '' Iio (m + 1)).encard ≤ m := by
    refine (encard_le_encard ?_).trans ((hd _ _).1 hm δ hδ)
    rintro _ ⟨k, hk, rfl⟩
    exact iteratedDerivedSet_mono (hsub k hk) β
      (hc k ▸ mem_singleton (c k) : c k ∈ iteratedDerivedSet (A k) β)
  rw [hci.encard_image, ← Finset.coe_Iio, encard_coe_eq_coe_finsetCard, Nat.card_Iio] at h1
  exact absurd (Nat.cast_le.1 h1) (by simp)

/-- The curve of p. 112: the points `y = sin(1/x)`, `x > 0`, and the segment `x = 0`,
`-1 ≤ y ≤ 1` ("Häufungskontinuum"). -/
def sineCurve : Set (ℝ × ℝ) :=
  {z | 0 < z.1 ∧ z.2 = Real.sin z.1⁻¹} ∪ {z | z.1 = 0 ∧ -1 ≤ z.2 ∧ z.2 ≤ 1}

theorem sineCurve_fst_nonneg (z : sineCurve) : 0 ≤ (z : ℝ × ℝ).1 := by
  rcases z.2 with h | h
  · exact h.1.le
  · exact h.1.ge

theorem sineCurve_eq_of_pos {z : ℝ × ℝ} (hz : z ∈ sineCurve) (h : 0 < z.1) :
    z = (z.1, Real.sin z.1⁻¹) := by
  rcases hz with hz | hz
  · exact Prod.ext rfl hz.2
  · exact absurd hz.1 h.ne'

theorem mem_sineCurve_of_pos {x : ℝ} (hx : 0 < x) : (x, Real.sin x⁻¹) ∈ sineCurve :=
  Or.inl ⟨hx, rfl⟩

theorem mem_sineCurve_zero {y : ℝ} (h₁ : -1 ≤ y) (h₂ : y ≤ 1) : ((0 : ℝ), y) ∈ sineCurve :=
  Or.inr ⟨rfl, h₁, h₂⟩

/-- A horizontal line at a height `e ≠ ±1` meets the sine curve in a set whose only possible
accumulation point is `(0, e)`: at a point `x > 0` with `sin(1/x) = e` the derivative of `sin(1/x)`
is not zero, so that `sin(1/x)` differs from `e` at the other points near `x`. -/
theorem sineCurve_derivedSet_level {e : ℝ} (he₁ : e ≠ 1) (he₂ : e ≠ -1) :
    derivedSet {z : sineCurve | (z : ℝ × ℝ).2 = e} ⊆ {w | (w : ℝ × ℝ) = (0, e)} := by
  intro w hw
  have hcl : IsClosed {z : sineCurve | (z : ℝ × ℝ).2 = e} :=
    isClosed_eq (continuous_snd.comp continuous_subtypeVal) continuous_const
  have hwe : (w : ℝ × ℝ).2 = e := (isClosed_iff_derivedSet_subset _).1 hcl hw
  rcases (sineCurve_fst_nonneg w).eq_or_lt with h0 | h0
  · exact Prod.ext h0.symm hwe
  exfalso
  have hsin : Real.sin (w : ℝ × ℝ).1⁻¹ = e := by
    rw [← hwe]
    exact (congrArg Prod.snd (sineCurve_eq_of_pos w.2 h0)).symm
  have hcos : Real.cos (w : ℝ × ℝ).1⁻¹ ≠ 0 := by
    intro hc
    have h := Real.sin_sq_add_cos_sq (w : ℝ × ℝ).1⁻¹
    rw [hc, hsin] at h
    have h' : (e - 1) * (e + 1) = 0 := by linarith
    rcases mul_eq_zero.1 h' with h' | h'
    · exact he₁ (by linarith)
    · exact he₂ (by linarith)
  have hd := (Real.hasDerivAt_sin (w : ℝ × ℝ).1⁻¹).comp (w : ℝ × ℝ).1 (hasDerivAt_inv h0.ne')
  have hne := hd.eventually_ne (c := e)
    (mul_ne_zero hcos (neg_ne_zero.2 (inv_ne_zero (pow_ne_zero 2 h0.ne'))))
  rw [eventually_nhdsWithin_iff] at hne
  have hfst : Continuous fun z : sineCurve => (z : ℝ × ℝ).1 :=
    continuous_fst.comp continuous_subtypeVal
  have hev := (hfst.continuousAt (x := w)).eventually (hne.and (lt_mem_nhds h0))
  obtain ⟨z, ⟨⟨hz, hz0⟩, hze⟩, hzw⟩ := accPt_iff_nhds.1 hw _ hev
  have hz' := sineCurve_eq_of_pos z.2 hz0
  refine hz (fun h => hzw (Subtype.ext ?_)) ((congrArg Prod.snd hz').symm.trans hze)
  rw [hz', sineCurve_eq_of_pos w.2 h0, mem_singleton_iff.1 h]

/-- The points `(0, y)` of the sine curve have arbitrarily small neighbourhoods, cut out by two
horizontal lines at heights `a < y < b` other than `±1` and by a vertical line, such that the first
derived set of the frontier contains at most the points `(0, a)` and `(0, b)`. -/
theorem sineCurve_exists_nhds {y : ℝ} (h : ((0 : ℝ), y) ∈ sineCurve) {U : Set sineCurve}
    (hU : U ∈ 𝓝 ⟨((0 : ℝ), y), h⟩) :
    ∃ ε > 0, ∀ a b, y - ε < a → a < y → y < b → b < y + ε → a ≠ -1 → b ≠ 1 →
      ∃ V, IsOpen V ∧ ⟨((0 : ℝ), y), h⟩ ∈ V ∧ V ⊆ U ∧
        derivedSet (frontier V) ⊆ {w | (w : ℝ × ℝ) = (0, a) ∨ (w : ℝ × ℝ) = (0, b)} := by
  have hy : -1 ≤ y ∧ y ≤ 1 := by
    rcases h with h | h
    · exact absurd h.1 (lt_irrefl _)
    · exact h.2
  rw [nhds_subtype, Filter.mem_comap] at hU
  obtain ⟨W, hW, hWU⟩ := hU
  obtain ⟨ε, hε, hεW⟩ := Metric.mem_nhds_iff.1 hW
  refine ⟨ε, hε, fun a b ha₁ ha₂ hb₁ hb₂ ha hb => ?_⟩
  have hfst : Continuous fun z : sineCurve => (z : ℝ × ℝ).1 :=
    continuous_fst.comp continuous_subtypeVal
  have hsnd : Continuous fun z : sineCurve => (z : ℝ × ℝ).2 :=
    continuous_snd.comp continuous_subtypeVal
  refine ⟨{z | (z : ℝ × ℝ).1 < ε} ∩ (fun z : sineCurve => (z : ℝ × ℝ).2) ⁻¹' Ioo a b,
    (isOpen_lt hfst continuous_const).inter (isOpen_Ioo.preimage hsnd), ⟨hε, ha₂, hb₁⟩,
    fun z hz => hWU (hεW ?_), ?_⟩
  · rw [Metric.mem_ball, Prod.dist_eq, max_lt_iff, Real.dist_eq, Real.dist_eq, abs_lt, abs_lt]
    obtain ⟨h1, h2, h3⟩ := hz
    have h0 := sineCurve_fst_nonneg z
    have h1' : (z : ℝ × ℝ).1 < ε := h1
    exact ⟨⟨by linarith, by linarith⟩, by linarith, by linarith⟩
  · have hsub : frontier ({z : sineCurve | (z : ℝ × ℝ).1 < ε} ∩
        (fun z : sineCurve => (z : ℝ × ℝ).2) ⁻¹' Ioo a b) ⊆
        {z | (z : ℝ × ℝ).1 = ε} ∪ ({z | (z : ℝ × ℝ).2 = a} ∪ {z | (z : ℝ × ℝ).2 = b}) := by
      refine (frontier_inter_subset _ _).trans (union_subset_union
        (inter_subset_left.trans (frontier_lt_subset_eq hfst continuous_const))
        (inter_subset_right.trans fun z hz => ?_))
      have := hsnd.frontier_preimage_subset (Ioo a b) hz
      rw [mem_preimage, frontier_Ioo (ha₂.trans hb₁)] at this
      exact this
    have hvert : {z : sineCurve | (z : ℝ × ℝ).1 = ε}.Subsingleton := by
      intro z hz w hw
      have hz' : (z : ℝ × ℝ).1 = ε := hz
      have hw' : (w : ℝ × ℝ).1 = ε := hw
      refine Subtype.ext ?_
      rw [sineCurve_eq_of_pos z.2 (hz'.symm ▸ hε), sineCurve_eq_of_pos w.2 (hw'.symm ▸ hε), hz',
        hw']
    refine (derivedSet_mono _ _ hsub).trans ?_
    rw [derivedSet_union, derivedSet_union, hvert.finite.derivedSet_eq_empty, empty_union]
    exact union_subset_union
      (sineCurve_derivedSet_level (by linarith [hy.2]) ha)
      (sineCurve_derivedSet_level hb (by linarith [hy.1]))

/-- Let `V` be an open set of the sine curve that contains `(0, y)` and no point of height `e`,
`-1 ≤ e ≤ 1`. The derived set of its frontier contains a point `(0, w)` with `w` between `y` and `e`
and other than `y`. Each arc of the curve between two consecutive extrema of `sin(1/x)` contains a
subarc from the height `y` to the height `e`; those near the segment `x = 0` start in `V`, and leave
it, so each contains a point of the frontier, and these points accumulate at a point of the segment.
-/
theorem sineCurve_exists_mem_derivedSet {y e : ℝ} (hy : y ∈ Icc (-1 : ℝ) 1)
    (he : e ∈ Icc (-1 : ℝ) 1) (h : ((0 : ℝ), y) ∈ sineCurve) {V : Set sineCurve} (hV : IsOpen V)
    (hyV : ⟨((0 : ℝ), y), h⟩ ∈ V) (heV : ∀ z ∈ V, (z : ℝ × ℝ).2 ≠ e) :
    ∃ w ∈ uIcc y e, w ≠ y ∧ ∃ hw : ((0 : ℝ), w) ∈ sineCurve,
      (⟨((0 : ℝ), w), hw⟩ : sineCurve) ∈ derivedSet (frontier V) := by
  have hπ := Real.pi_pos
  let τ : ℕ → ℝ := fun n => (n + 1 : ℕ) * (2 * Real.pi)
  let γ : ℝ → ℝ × ℝ := fun t => (t⁻¹, Real.sin t)
  have hτ : Tendsto τ atTop atTop :=
    ((tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 1)).atTop_mul_const (by positivity))
  have hτ1 : ∀ n, 2 * Real.pi ≤ τ n := fun n => by
    have : (1 : ℝ) ≤ (n + 1 : ℕ) := by exact_mod_cast Nat.le_add_left 1 n
    simp only [τ]
    nlinarith
  have hsinτ : ∀ n s, Real.sin (s + τ n) = Real.sin s := fun n s =>
    Real.sin_add_nat_mul_two_pi s (n + 1)
  -- a point of the arc over `[arcsin y, arcsin e] + τ n`
  have harc : ∀ n, ∀ t ∈ uIcc (Real.arcsin y + τ n) (Real.arcsin e + τ n),
      0 < t ∧ τ n - Real.pi ≤ t ∧ Real.sin t ∈ uIcc y e := by
    intro n t ht
    have ht' : t - τ n ∈ uIcc (Real.arcsin y) (Real.arcsin e) := by
      rcases mem_uIcc.1 ht with ht | ht
      · exact mem_uIcc.2 (Or.inl ⟨by linarith [ht.1], by linarith [ht.2]⟩)
      · exact mem_uIcc.2 (Or.inr ⟨by linarith [ht.1], by linarith [ht.2]⟩)
    have hI : uIcc (Real.arcsin y) (Real.arcsin e) ⊆ Icc (-(Real.pi / 2)) (Real.pi / 2) :=
      uIcc_subset_Icc (Real.arcsin_mem_Icc y) (Real.arcsin_mem_Icc e)
    have h1 := (hI ht').1
    have h2 := hτ1 n
    refine ⟨by linarith, by linarith, ?_⟩
    have := (Real.monotoneOn_sin.mono hI).mapsTo_uIcc ht'
    rw [Real.sin_arcsin hy.1 hy.2, Real.sin_arcsin he.1 he.2] at this
    rwa [← hsinτ n (t - τ n), sub_add_cancel] at this
  have hγS : ∀ {t}, 0 < t → γ t ∈ sineCurve := fun {t} ht => by
    have := mem_sineCurve_of_pos (inv_pos.2 ht)
    rwa [inv_inv] at this
  -- the arcs far out start in `V`
  have hstart : ∀ᶠ n in atTop, ∀ hn : γ (Real.arcsin y + τ n) ∈ sineCurve,
      (⟨_, hn⟩ : sineCurve) ∈ V := by
    obtain ⟨W, hW, hWV⟩ := isOpen_induced_iff.1 hV
    have hyW : ((0 : ℝ), y) ∈ W := by
      rw [← hWV] at hyV
      exact hyV
    have hlim : Tendsto (fun n => γ (Real.arcsin y + τ n)) atTop (𝓝 (0, y)) := by
      refine Tendsto.prodMk_nhds
        (tendsto_inv_atTop_zero.comp (tendsto_atTop_add_const_left _ _ hτ)) ?_
      refine tendsto_const_nhds.congr fun n => ?_
      rw [hsinτ, Real.sin_arcsin hy.1 hy.2]
    filter_upwards [hlim.eventually (hW.mem_nhds hyW)] with n hn hn'
    rw [← hWV]
    exact hn
  obtain ⟨N, hN⟩ := eventually_atTop.1 hstart
  have hfr : ∀ n, ∃ w ∈ frontier V, 0 < (w : ℝ × ℝ).1 ∧ (w : ℝ × ℝ).1 ≤ (τ (n + N) - Real.pi)⁻¹ ∧
      (w : ℝ × ℝ).2 ∈ uIcc y e := by
    intro n
    have hγ : ContinuousOn γ (uIcc (Real.arcsin y + τ (n + N)) (Real.arcsin e + τ (n + N))) :=
      (continuousOn_id.inv₀ fun t ht => (harc _ t ht).1.ne').prodMk Real.continuous_sin.continuousOn
    obtain ⟨w, hw, t, ht, hwt⟩ := exists_mem_frontier_of_continuousOn_uIcc (V := V) hγ
      (fun t ht => hγS (harc _ t ht).1) (hN _ (Nat.le_add_left N n) _) fun hmem =>
        heV _ hmem (by
          change Real.sin (Real.arcsin e + τ (n + N)) = e
          rw [hsinτ, Real.sin_arcsin he.1 he.2])
    obtain ⟨h1, h2, h3⟩ := harc _ t ht
    have h4 := hτ1 (n + N)
    refine ⟨w, hw, ?_⟩
    rw [hwt]
    exact ⟨inv_pos.2 h1, inv_anti₀ (by linarith) h2, h3⟩
  choose f hfV hf0 hfle hfI using hfr
  obtain ⟨w, hw, φ, hφ, hlim⟩ := isCompact_uIcc.tendsto_subseq hfI
  have hwI := uIcc_subset_Icc hy he hw
  have hwS : ((0 : ℝ), w) ∈ sineCurve := mem_sineCurve_zero hwI.1 hwI.2
  have hfst : Tendsto (fun n => (f n : ℝ × ℝ).1) atTop (𝓝 0) := by
    refine squeeze_zero (fun n => (hf0 n).le) hfle (tendsto_inv_atTop_zero.comp ?_)
    exact tendsto_atTop_add_const_right _ _ (hτ.comp (tendsto_add_atTop_nat N))
  have htend : Tendsto (f ∘ φ) atTop (𝓝 ⟨((0 : ℝ), w), hwS⟩) :=
    tendsto_subtype_rng.2 ((hfst.comp hφ.tendsto_atTop).prodMk_nhds hlim)
  have hacc : (⟨((0 : ℝ), w), hwS⟩ : sineCurve) ∈ derivedSet (frontier V) := by
    rw [mem_derivedSet, accPt_iff_nhds]
    intro U hU
    obtain ⟨n, hn⟩ := (htend.eventually hU).exists
    refine ⟨f (φ n), ⟨hn, hfV _⟩, fun hn' => ?_⟩
    have := hf0 (φ n)
    rw [hn'] at this
    exact lt_irrefl _ this
  refine ⟨w, hw, ?_, hwS, hacc⟩
  rintro rfl
  have hmem := (isClosed_iff_derivedSet_subset _).1 isClosed_frontier hacc
  rw [hV.frontier_eq] at hmem
  exact hmem.2 hyV

/-- (`III:sine`, p. 112) "In der Kurve, welche aus den Punkten `y = sin(1/x)`, `x > 0`, und dem
Häufungskontinuum `-1 ≦ y ≦ +1`, `x = 0` besteht, sind die halbregulären Punkte vom Typus
`(2, 2)`, bis auf die beiden Punkte `x = 0`, `y = ±1`, die vom Typus `(2, 1)` sind." The points
`(0, y)`, `-1 < y < 1`, are of type `(2, 2)`, and `(0, 1)` and `(0, -1)` of type `(2, 1)`. The
paper states it without an argument. The frontier of a small rectangle accumulates only at the
points of the segment on its horizontal sides, and the frontier of any small neighbourhood
accumulates at a point of the segment on each side of `(0, y)` on which the segment continues. -/
theorem theorem_III_sine :
    (∀ y : ℝ, -1 < y → y < 1 →
      ∃ h : ((0 : ℝ), y) ∈ sineCurve, HasType (⟨((0 : ℝ), y), h⟩ : sineCurve) 2 2) ∧
    ∀ y : ℝ, (y = 1 ∨ y = -1) →
      ∃ h : ((0 : ℝ), y) ∈ sineCurve, HasType (⟨((0 : ℝ), y), h⟩ : sineCurve) 2 1 := by
  have hsnd : Continuous fun z : sineCurve => (z : ℝ × ℝ).2 :=
    continuous_snd.comp continuous_subtypeVal
  have hnhds : ∀ {y e : ℝ} (h : ((0 : ℝ), y) ∈ sineCurve), y ≠ e →
      {z : sineCurve | (z : ℝ × ℝ).2 ≠ e} ∈ 𝓝 ⟨((0 : ℝ), y), h⟩ := fun h hye =>
    (isOpen_ne_fun hsnd continuous_const).mem_nhds hye
  have h2 : (2 : Ordinal.{0}) = 1 + 1 := one_add_one_eq_two.symm
  constructor
  · intro y hy₁ hy₂
    have h := mem_sineCurve_zero hy₁.le hy₂.le
    refine ⟨h, ?_⟩
    rw [h2]
    refine hasType_of_le_encard (n := 2) one_le_two (fun U hU => ?_)
      ⟨_, Filter.inter_mem (hnhds h hy₂.ne) (hnhds h hy₁.ne'), fun V hV hyV hVU => ?_⟩
    · obtain ⟨ε, hε, hεU⟩ := sineCurve_exists_nhds h hU
      obtain ⟨a, ha, hay⟩ := exists_between (max_lt (sub_lt_self y hε) hy₁)
      obtain ⟨b, hyb, hb⟩ := exists_between (lt_min (lt_add_of_pos_right y hε) hy₂)
      obtain ⟨V, hV, hyV, hVU, hd⟩ := hεU a b ((le_max_left _ _).trans_lt ha) hay hyb
        (hb.trans_le (min_le_left _ _)) ((le_max_right _ _).trans_lt ha).ne'
        (hb.trans_le (min_le_right _ _)).ne
      refine ⟨V, hV, hyV, hVU, ?_⟩
      rw [transfiniteDerivedSet_one, ← Subtype.val_injective.encard_image]
      refine (encard_le_encard (t := {((0 : ℝ), a), ((0 : ℝ), b)}) ?_).trans
        ((encard_insert_le _ _).trans (by rw [encard_singleton, one_add_one_eq_two]; rfl))
      rintro _ ⟨w, hw, rfl⟩
      exact hd hw
    · obtain ⟨w₁, hw₁, hne₁, hS₁, hd₁⟩ := sineCurve_exists_mem_derivedSet ⟨hy₁.le, hy₂.le⟩
        (e := 1) ⟨by norm_num, le_rfl⟩ h hV hyV fun z hz => (hVU hz).1
      obtain ⟨w₂, hw₂, hne₂, hS₂, hd₂⟩ := sineCurve_exists_mem_derivedSet ⟨hy₁.le, hy₂.le⟩
        (e := -1) ⟨le_rfl, by norm_num⟩ h hV hyV fun z hz => (hVU hz).2
      rw [uIcc_of_le hy₂.le] at hw₁
      rw [uIcc_of_ge hy₁.le] at hw₂
      have hne : (⟨((0 : ℝ), w₁), hS₁⟩ : sineCurve) ≠ ⟨((0 : ℝ), w₂), hS₂⟩ := fun heq => by
        have h12 : w₁ = w₂ := congrArg (fun z : sineCurve => (z : ℝ × ℝ).2) heq
        exact hne₁ (le_antisymm (h12.trans_le hw₂.2) hw₁.1)
      rw [transfiniteDerivedSet_one, Nat.cast_ofNat, ← encard_pair hne]
      exact encard_le_encard (insert_subset hd₁ (singleton_subset_iff.2 hd₂))
  · intro y hy
    have hyI : y ∈ Icc (-1 : ℝ) 1 := by rcases hy with rfl | rfl <;> norm_num
    have hneg : -y ∈ Icc (-1 : ℝ) 1 := by rcases hy with rfl | rfl <;> norm_num
    have hy0 : y ≠ -y := by rcases hy with rfl | rfl <;> norm_num
    have h := mem_sineCurve_zero hyI.1 hyI.2
    refine ⟨h, ?_⟩
    rw [h2]
    refine hasType_of_le_encard (n := 1) le_rfl (fun U hU => ?_)
      ⟨_, hnhds h hy0, fun V hV hyV hVU => ?_⟩
    · obtain ⟨ε, hε, hεU⟩ := sineCurve_exists_nhds h hU
      have hμ : 0 < min ε 1 := lt_min hε one_pos
      have hμ₁ := min_le_left ε 1
      have hμ₂ := min_le_right ε 1
      obtain ⟨V, hV, hyV, hVU, hd⟩ := hεU (y - min ε 1 / 2) (y + min ε 1 / 2) (by linarith)
        (by linarith) (by linarith) (by linarith)
        (by rcases hy with rfl | rfl <;> intro h <;> linarith)
        (by rcases hy with rfl | rfl <;> intro h <;> linarith)
      refine ⟨V, hV, hyV, hVU, ?_⟩
      rw [transfiniteDerivedSet_one, ← Subtype.val_injective.encard_image]
      have hsub : Subtype.val '' derivedSet (frontier V) ⊆ {((0 : ℝ), y - y * (min ε 1 / 2))} := by
        rintro _ ⟨w, hw, rfl⟩
        have hwS := w.2
        rcases hd hw with hw | hw <;> rw [hw] at hwS ⊢ <;> rcases hy with rfl | rfl
        · simp
        · rcases hwS with hS | hS
          · exact absurd hS.1 (lt_irrefl _)
          · exact absurd hS.2.1 (not_le.2 (by simpa using hμ))
        · rcases hwS with hS | hS
          · exact absurd hS.1 (lt_irrefl _)
          · exact absurd hS.2.2 (not_le.2 (by simpa using hμ))
        · simp
      exact (encard_le_encard hsub).trans (encard_singleton _).le
    · obtain ⟨w, -, -, hS, hd⟩ := sineCurve_exists_mem_derivedSet hyI hneg h hV hyV
        fun z hz => hVU hz
      rw [transfiniteDerivedSet_one, Nat.cast_one, one_le_encard_iff_nonempty]
      exact ⟨_, hd⟩

/-- The points `(x, sin(1/x))`, `x > 0`, of the sine curve have arbitrarily small neighbourhoods,
cut out by two vertical lines, whose frontiers have at most the two points over the ends of an
interval. -/
theorem sineCurve_exists_nhds_graph {x : ℝ} (hx : 0 < x) {U : Set sineCurve}
    (hU : U ∈ 𝓝 ⟨(x, Real.sin x⁻¹), mem_sineCurve_of_pos hx⟩) :
    ∃ V, IsOpen V ∧ ⟨(x, Real.sin x⁻¹), mem_sineCurve_of_pos hx⟩ ∈ V ∧ V ⊆ U ∧
      (frontier V).encard ≤ 2 := by
  have hfst : Continuous fun z : sineCurve => (z : ℝ × ℝ).1 :=
    continuous_fst.comp continuous_subtypeVal
  rw [nhds_subtype, Filter.mem_comap] at hU
  obtain ⟨W, hW, hWU⟩ := hU
  have hg : ContinuousAt (fun t : ℝ => (t, Real.sin t⁻¹)) x :=
    continuousAt_id.prodMk (Real.continuous_sin.continuousAt.comp (continuousAt_inv₀ hx.ne'))
  obtain ⟨ε, hε, hεW⟩ := Metric.mem_nhds_iff.1 (hg.preimage_mem_nhds hW)
  rw [Real.ball_eq_Ioo] at hεW
  obtain ⟨a, ha, hax⟩ := exists_between (max_lt (sub_lt_self x hε) hx)
  obtain ⟨b, hxb, hb⟩ := exists_between (lt_add_of_pos_right x hε)
  have ha0 : 0 < a := (le_max_right _ _).trans_lt ha
  refine ⟨(fun z : sineCurve => (z : ℝ × ℝ).1) ⁻¹' Ioo a b, isOpen_Ioo.preimage hfst, ⟨hax, hxb⟩,
    fun z hz => hWU ?_, ?_⟩
  · have hz' : (z : ℝ × ℝ).1 ∈ Ioo a b := hz
    rw [mem_preimage, sineCurve_eq_of_pos z.2 (ha0.trans hz'.1)]
    exact hεW ⟨((le_max_left _ _).trans_lt ha).trans hz'.1, hz'.2.trans hb⟩
  · rw [← Subtype.val_injective.encard_image]
    refine (encard_le_encard (t := {(a, Real.sin a⁻¹), (b, Real.sin b⁻¹)}) ?_).trans
      ((encard_insert_le _ _).trans (by rw [encard_singleton, one_add_one_eq_two]))
    rintro _ ⟨z, hz, rfl⟩
    have := hfst.frontier_preimage_subset (Ioo a b) hz
    rw [mem_preimage, frontier_Ioo (hax.trans hxb)] at this
    rcases this with h | h
    · rw [sineCurve_eq_of_pos z.2 (h.symm ▸ ha0), h]
      exact mem_insert _ _
    · rw [sineCurve_eq_of_pos z.2 (mem_singleton_iff.1 h ▸ ha0.trans (hax.trans hxb)),
        mem_singleton_iff.1 h]
      exact mem_insert_of_mem _ rfl

/-- If an open set `V` of the sine curve contains the point over `x > 0` and no point over `x' > 0`,
its frontier has a point over the interval between `x` and `x'`, other than the point over `x`: the
arc of the curve over this interval leaves `V`. -/
theorem sineCurve_exists_mem_frontier {x x' : ℝ} (hx : 0 < x) (hx' : 0 < x') {V : Set sineCurve}
    (hV : IsOpen V) (hxV : ⟨(x, Real.sin x⁻¹), mem_sineCurve_of_pos hx⟩ ∈ V)
    (hx'V : ∀ z ∈ V, (z : ℝ × ℝ).1 ≠ x') :
    ∃ w ∈ frontier V, (w : ℝ × ℝ).1 ∈ uIcc x x' ∧ (w : ℝ × ℝ).1 ≠ x := by
  have hpos : ∀ t ∈ uIcc x x', 0 < t := fun t ht => (lt_min hx hx').trans_le ht.1
  have hg : ContinuousOn (fun t : ℝ => (t, Real.sin t⁻¹)) (uIcc x x') :=
    continuousOn_id.prodMk (Real.continuous_sin.comp_continuousOn
      (continuousOn_id.inv₀ fun t ht => (hpos t ht).ne'))
  obtain ⟨w, hw, t, ht, hwt⟩ := exists_mem_frontier_of_continuousOn_uIcc (V := V) hg
    (fun t ht => mem_sineCurve_of_pos (hpos t ht)) hxV fun hmem => hx'V _ hmem rfl
  refine ⟨w, hw, hwt ▸ ht, fun hwx => ?_⟩
  have htx : t = x := by rw [← hwx, hwt]
  have hwp : w = ⟨(x, Real.sin x⁻¹), mem_sineCurve_of_pos hx⟩ :=
    Subtype.ext (by rw [hwt, htx])
  rw [hV.frontier_eq] at hw
  exact hw.2 (hwp ▸ hxV)

/-- (`III:sine-graph`, p. 112) The points `(x, sin(1/x))`, `x > 0`, of the sine curve are regular,
of type `(1, 2)`: the semiregular points of type `(2, 2)` or `(2, 1)` in `III:sine` are those that
are not regular. The two arcs of the curve on either side of the point leave each small
neighbourhood of it. -/
theorem sineCurve_graph {x : ℝ} (hx : 0 < x) :
    ∃ h : (x, Real.sin x⁻¹) ∈ sineCurve,
      IsRegularPoint (⟨(x, Real.sin x⁻¹), h⟩ : sineCurve) ∧
        HasType (⟨(x, Real.sin x⁻¹), h⟩ : sineCurve) 1 2 := by
  have hfst : Continuous fun z : sineCurve => (z : ℝ × ℝ).1 :=
    continuous_fst.comp continuous_subtypeVal
  refine ⟨mem_sineCurve_of_pos hx, fun U hU => ?_, ?_⟩
  · obtain ⟨V, hV, hxV, hVU, h2⟩ := sineCurve_exists_nhds_graph hx hU
    exact ⟨V, hV, hxV, hVU, finite_of_encard_le_coe (k := 2) h2⟩
  · rw [← zero_add (1 : Ordinal.{0})]
    have hnhds : ∀ {x' : ℝ}, x ≠ x' → {z : sineCurve | (z : ℝ × ℝ).1 ≠ x'} ∈
        𝓝 ⟨(x, Real.sin x⁻¹), mem_sineCurve_of_pos hx⟩ := fun hne =>
      (isOpen_ne_fun hfst continuous_const).mem_nhds hne
    have h₁ : x / 2 < x := by linarith
    have h₂ : x < 2 * x := by linarith
    refine hasType_of_le_encard (n := 2) one_le_two (fun U hU => ?_)
      ⟨_, Filter.inter_mem (hnhds h₁.ne') (hnhds h₂.ne), fun V hV hxV hVU => ?_⟩
    · obtain ⟨V, hV, hxV, hVU, h2⟩ := sineCurve_exists_nhds_graph hx hU
      exact ⟨V, hV, hxV, hVU, by rwa [transfiniteDerivedSet_zero]⟩
    · obtain ⟨w₁, hw₁, hI₁, hne₁⟩ := sineCurve_exists_mem_frontier hx (half_pos hx) hV hxV
        fun z hz => (hVU hz).1
      obtain ⟨w₂, hw₂, hI₂, -⟩ := sineCurve_exists_mem_frontier hx (by linarith) hV hxV
        fun z hz => (hVU hz).2
      rw [uIcc_of_ge h₁.le] at hI₁
      rw [uIcc_of_le h₂.le] at hI₂
      have hne : w₁ ≠ w₂ := fun h => hne₁ (le_antisymm hI₁.2 (h ▸ hI₂.1))
      rw [transfiniteDerivedSet_zero, Nat.cast_ofNat, ← encard_pair hne]
      exact encard_le_encard (insert_subset hw₁ (singleton_subset_iff.2 hw₂))

/-- The curve for the point of limit genus: the fan with vertex `p` over `0` and sets `A k` of
numbers converging to `0`, the `k`-th derived set of `A k` being a point, with segments that shrink
to `p` along with the numbers. A small neighbourhood of `p` leaves out only the segments over
finitely many of the sets `A k`, so its frontier can be chosen with an empty derived set of finite
order, and the order grows as the neighbourhood shrinks: `p` has genus `ω`. The other points lie
over points of the sets `A k`, and have finite genus. -/
theorem exists_isCurve_genus_eq_omega0 :
    ∃ K : Set (ℝ × ℝ), IsCurve K ∧ ∃ p : K, Order.IsSuccLimit (ω : Ordinal.{0}) ∧
      genus p = ((ω : Ordinal.{0}) : WithTop Ordinal.{0}) ∧
      ∀ z : K, z ≠ p → genus z < ((ω : Ordinal.{0}) : WithTop Ordinal.{0}) := by
  obtain ⟨A, c, hAc, hA, hnull, hc, -⟩ := exists_null_family_iteratedDerivedSet
    (β := fun k => (k : Ordinal)) fun k => exists_isCompact_iteratedDerivedSet_eq_singleton
      ((natCast_lt_omega0 k).trans omega0_lt_omega_one)
  have hω : Order.IsSuccLimit (ω : Ordinal.{0}) := isSuccLimit_omega0
  have hAω : ∀ k, iteratedDerivedSet (A k) ω = ∅ := fun k =>
    iteratedDerivedSet_eq_empty_of_eq_singleton (hc k) (natCast_lt_omega0 k)
  obtain ⟨hK, h, hg, -, hz'⟩ := isCurve_nullFan hAc hA hnull hc
  refine ⟨_, hK, ⟨_, h⟩, hω, le_antisymm ((genus_le_coe_iff _ _).2 ((hg ω).2 fun δ hδ =>
    iteratedDerivedSet_sep_le_insert_iUnion_eq_empty hAc hnull hAω hδ))
    (le_iInf₂ fun γ hγ => WithTop.coe_le_coe.2 (not_lt.1 fun hlt => ?_)), fun z hz => ?_⟩
  · obtain ⟨m, rfl⟩ := lt_omega0.1 hlt
    obtain ⟨δ, hδ, hsub⟩ := exists_pos_forall_lt_subset_sep_le hAc hA (m + 1)
    have h1 := iteratedDerivedSet_mono (hsub m m.lt_succ_self) (m : Ordinal)
      (hc m ▸ mem_singleton (c m) : c m ∈ iteratedDerivedSet (A m) m)
    exact ((hg m).1 hγ δ hδ ▸ h1 : c m ∈ (∅ : Set ℝ))
  · obtain ⟨a, ha0, ha⟩ := hz' z hz
    have haω : a ∉ iteratedDerivedSet (insert 0 (⋃ k, A k)) ω := fun haω => by
      obtain ⟨k, hk⟩ := (mem_iteratedDerivedSet_insert_iUnion_iff (fun k => (hAc k).isClosed) hnull
        ha0 ω).1 haω
      exact (hAω k ▸ hk : a ∈ (∅ : Set ℝ))
    rw [iteratedDerivedSet_limit hω, mem_iInter₂] at haω
    push Not at haω
    obtain ⟨γ, hγ, haγ⟩ := haω
    exact ((genus_le_coe_iff z γ).2 (ha γ haγ)).trans_lt (WithTop.coe_lt_coe.2 hγ)

/-- (`III:limit-genus`, p. 112) "Als Geschlecht `α` des Punktes `p` kann sich auch eine Grenzzahl
ergeben ... Es können beispielsweise zu dem Punkt `p` beliebig kleine Umgebungen existieren, deren
Begrenzungen leere Ableitungen von endlicher Ordnung besitzen, ohne dass schon beliebig kleine
Umgebungen existieren würden, so dass eine bestimmte endliche Ableitung aller dieser Begrenzungen
leer wäre." Some plane curve has a point `p` of genus `ω`; every neighbourhood of `p` contains an
open neighbourhood whose boundary has an empty derived set of some finite order, and for no finite
`k` are there arbitrarily small neighbourhoods whose boundaries have empty `k`-th derived sets.

The curve is that of `exists_isCurve_genus_eq_omega0`. The boundaries are compact, so one with an
empty `ω`-th derived set has an empty derived set of finite order. -/
theorem theorem_III_limit_genus :
    ∃ K : Set (ℝ × ℝ), IsCurve K ∧ ∃ p : K,
      genus p = ((ω : Ordinal.{0}) : WithTop Ordinal.{0}) ∧
      (∀ U ∈ 𝓝 p, ∃ V, IsOpen V ∧ p ∈ V ∧ V ⊆ U ∧
        ∃ k : ℕ, transfiniteDerivedSet (frontier V) (k : Ordinal.{0}) = ∅) ∧
      ∀ k : ℕ, ¬ ∀ U ∈ 𝓝 p, ∃ V, IsOpen V ∧ p ∈ V ∧ V ⊆ U ∧
        transfiniteDerivedSet (frontier V) (k : Ordinal.{0}) = ∅ := by
  obtain ⟨K, hK, p, hω, hp, -⟩ := exists_isCurve_genus_eq_omega0
  have : CompactSpace K := hK.1
  refine ⟨K, hK, p, hp, fun U hU => ?_, fun k hk => ?_⟩
  · obtain ⟨V, hV, hpV, hVU, h⟩ := (genus_le_coe_iff p ω).1 hp.le U hU
    rw [transfiniteDerivedSet_eq_iteratedDerivedSet isClosed_frontier] at h
    obtain ⟨γ, hγ, h⟩ :=
      isClosed_frontier.isCompact.exists_lt_iteratedDerivedSet_eq_empty_of_isSuccLimit hω h
    obtain ⟨k, rfl⟩ := lt_omega0.1 hγ
    exact ⟨V, hV, hpV, hVU, k,
      (transfiniteDerivedSet_eq_iteratedDerivedSet isClosed_frontier _).trans h⟩
  · have h : genus p ≤ ((k : Ordinal.{0}) : WithTop Ordinal.{0}) := (genus_le_coe_iff p _).2 hk
    rw [hp] at h
    exact absurd (WithTop.coe_le_coe.1 h) (not_le.2 (natCast_lt_omega0 k))

/-- (`III:limit-isolated`, p. 114, footnote 1) "Punkte, deren Geschlecht eine Grenzzahl ist,
können, selbst wenn sie die Punkte höchsten Geschlechtes einer gegebenen Kurve sind, isoliert
auftreten." Some plane curve has a point `p` whose genus is a limit ordinal and is the highest
genus of the curve, and some neighbourhood of `p` has no other point of that genus. The paper gives
no example; in the curve of `III:limit-genus` every point other than `p` has finite genus. -/
theorem theorem_III_limit_isolated :
    ∃ K : Set (ℝ × ℝ), IsCurve K ∧ ∃ p : K,
      (∃ γ : Ordinal.{0}, Order.IsSuccLimit γ ∧ genus p = (γ : WithTop Ordinal.{0})) ∧
      (∀ q : K, genus q ≤ genus p) ∧
      ∃ U ∈ 𝓝 p, ∀ q ∈ U, q ≠ p → genus q < genus p := by
  obtain ⟨K, hK, p, hω, hp, hlt⟩ := exists_isCurve_genus_eq_omega0
  refine ⟨K, hK, p, ⟨ω, hω, hp⟩, fun q => ?_, univ, Filter.univ_mem, fun q _ hq => ?_⟩
  · rcases eq_or_ne q p with rfl | hq
    · exact le_rfl
    · exact hp ▸ (hlt q hq).le
  · exact hp ▸ hlt q hq

end Menger1927
