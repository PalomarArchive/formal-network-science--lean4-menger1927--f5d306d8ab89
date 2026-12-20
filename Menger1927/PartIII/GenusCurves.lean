module

public import Menger1927.PartIII.Defs
public import ContinuumTheory.Order.DerivedSet
public import ContinuumTheory.Curve.Regular
public import Mathlib.Topology.UnitInterval
public import Mathlib.Topology.Instances.ENNReal.Lemmas

/-! # Part III (p. 114): the decompositions of the curves of genus `≦ α`

The two halves of the characterization of p. 114 (`III:genus-curves`), for a compact metric space,
and the unit interval as a counterexample to its literal reading (`III:genus-curves-literal`).
Menger gives no proof; the argument generalizes that of Satz XX of his *Kurven* (Math. Ann. 95,
1925, p. 300), the case `α = 1` (`External.Menger1925.exists_finite_decomposition`).

* `hasGenusDecomposition_of_forall_genusLE`: if every point has genus at most `α`, then for every
  `ε > 0` finitely many open neighbourhoods `W_1, ..., W_n` of diameter `< ε`, whose frontiers
  have empty `α`-th derived sets, cover the space. The open sets
  `U_i = W_i \ (closure W_1 ∪ ... ∪ closure W_{i-1})` have closures whose pairwise intersections
  lie in the frontiers of the `W_i`. Their union contains every point outside these frontiers,
  so its closure is the space: the complement of the union of the closures is an open subset of
  the union of the frontiers, whose `α`-th derived set is empty, and none of its points is
  isolated, so it is empty.
* `genusLE_of_hasGenusDecomposition`: conversely, for a point `p` and `ε > 0`, the complement of
  the union of the pieces not containing `p` is an open neighbourhood of `p`. It lies in the union
  of the pieces containing `p`, so within `ε` of `p`, and its frontier lies in the pairwise
  intersections of the pieces (as in `MengerSystem.star_mem_nhds_and_diam_le`).
* `unitInterval_genusCurvesLiteral_counterexample`: the unit interval is a curve with the
  decompositions of `HasGenusDecomposition _ 1` (its points are regular, so of genus at most `1`),
  and its point `0` is not of genus `< 1`.
-/

@[expose] public section

open Set Topology Filter

universe u

namespace Menger1927

variable {X : Type u} [MetricSpace X]

/-- (`III:genus-curves`, p. 114, "genus `≦ α` implies the decompositions") In a compact metric
space all of whose points have genus at most `α`, for every `ε > 0`, the space is the union of the
closures of finitely many open sets of diameter `< ε`, any two of which have closures whose
intersection has empty `α`-th derived set. -/
theorem hasGenusDecomposition_of_forall_genusLE [CompactSpace X] {α : Ordinal.{u}}
    (h : ∀ x : X, GenusLE x α) : HasGenusDecomposition X α := by
  intro ε hε
  -- Around every point, an open neighbourhood inside the ball of radius `ε / 3` whose frontier
  -- has empty `α`-th derived set; finitely many of them, `W 0, ..., W (n - 1)`, cover the space.
  choose V hVo hxV hVb hVf using fun x : X =>
    h x _ (Metric.ball_mem_nhds x (by positivity : 0 < ε / 3))
  obtain ⟨t, ht⟩ := isCompact_univ.elim_finite_subcover V hVo
    (fun x _ => mem_iUnion.mpr ⟨x, hxV x⟩)
  set n := t.card
  let e : Fin n ≃ t := t.equivFin.symm
  set W : Fin n → Set X := fun i => V (e i) with hW
  have hWo : ∀ i, IsOpen (W i) := fun i => hVo _
  have hWf : ∀ i, transfiniteDerivedSet (frontier (W i)) α = ∅ := fun i => hVf _
  have hWcover : ∀ x, ∃ i, x ∈ W i := fun x => by
    obtain ⟨y, hy, hxy⟩ := mem_iUnion₂.mp (ht (mem_univ x))
    exact ⟨t.equivFin ⟨y, hy⟩, by simpa [hW, e] using hxy⟩
  -- The open sets `U i = W i \ (closure (W 0) ∪ ... ∪ closure (W (i - 1)))`.
  set U : Fin n → Set X := fun i => W i \ ⋃ (j) (_ : j < i), closure (W j) with hU
  refine ⟨n, U, fun i => (hWo i).sdiff
    (isClosed_iUnion_of_finite fun j => isClosed_iUnion_of_finite fun _ => isClosed_closure),
    fun i => ?_, ?_, ?_⟩
  · calc Metric.diam (U i) ≤ Metric.diam (Metric.ball (e i : X) (ε / 3)) :=
          Metric.diam_mono (sdiff_subset.trans (hVb _)) Metric.isBounded_ball
      _ ≤ 2 * (ε / 3) := Metric.diam_ball (by positivity)
      _ < ε := by linarith
  · -- A point outside the frontiers of the `W j` lies in `U i` for the first `i` with `x ∈ W i`.
    set F := ⋃ j, frontier (W j) with hF
    have hFα : transfiniteDerivedSet F α = ∅ := by
      rw [hF, transfiniteDerivedSet_iUnion fun j => isClosed_frontier]
      simp [hWf]
    have hUF : ∀ x, x ∉ F → ∃ i, x ∈ U i := by
      intro x hx
      obtain ⟨i, hi, hmin⟩ := wellFounded_lt.has_min {i | x ∈ W i} (hWcover x)
      refine ⟨i, hi, fun hx' => ?_⟩
      obtain ⟨j, hji, hxj⟩ := mem_iUnion₂.mp hx'
      rw [closure_eq_self_union_frontier] at hxj
      rcases hxj with hxj | hxj
      · exact hmin j hxj hji
      · exact hx (mem_iUnion.2 ⟨j, hxj⟩)
    -- The complement of the union of the closures of the `U i` is an open subset of `F`, none of
    -- whose points is isolated, so it lies in the empty `α`-th derived set of `F`.
    set O := (⋃ i, closure (U i))ᶜ with hO
    have hOo : IsOpen O := (isClosed_iUnion_of_finite fun i => isClosed_closure).isOpen_compl
    have hOF : O ⊆ F := fun x hx => by
      by_contra hxF
      obtain ⟨i, hi⟩ := hUF x hxF
      exact hx (mem_iUnion.2 ⟨i, subset_closure hi⟩)
    have hOe : O = ∅ := subset_empty_iff.1 <| hFα ▸
      subset_transfiniteDerivedSet_of_isOpen hOo hOF (fun y hy => by
        obtain ⟨j, hj⟩ := mem_iUnion.1 (hOF hy)
        exact (hWo j).nhdsNE_neBot_of_mem_frontier hj) α
    exact compl_empty_iff.1 hOe
  · -- For `i < j`, the closures of `U i` and `U j` meet inside the frontier of `W i`.
    have key : ∀ i j, i < j → closure (U i) ∩ closure (U j) ⊆ frontier (W i) := by
      intro i j hij x ⟨hxi, hxj⟩
      rw [(hWo i).frontier_eq]
      refine ⟨closure_mono sdiff_subset hxi, fun hxW => ?_⟩
      have hUj : U j ⊆ (W i)ᶜ := fun y hy hyW =>
        hy.2 (mem_iUnion₂.2 ⟨i, hij, subset_closure hyW⟩)
      exact closure_minimal hUj (hWo i).isClosed_compl hxj hxW
    intro i j hij
    rcases lt_or_gt_of_ne hij with h | h
    · exact subset_empty_iff.1 ((transfiniteDerivedSet_mono (key i j h) α).trans (hWf i).subset)
    · rw [inter_comm]
      exact subset_empty_iff.1 ((transfiniteDerivedSet_mono (key j i h) α).trans (hWf j).subset)

/-- (`III:genus-curves`, p. 114, "the decompositions imply genus `≦ α`") In a compact metric
space with the decompositions of `HasGenusDecomposition X α`, every point has genus at most `α`.
For a point `x` and `ε > 0`, the complement `V` of the union of the pieces not containing `x` is
an open neighbourhood of `x`; it lies in the union of the pieces containing `x`, so within `ε` of
`x`, and a point of its frontier lies in a piece not containing `x` and in the closure of `V`, so
in a piece containing `x`. -/
theorem genusLE_of_hasGenusDecomposition [CompactSpace X] {α : Ordinal.{u}}
    (h : HasGenusDecomposition X α) (x : X) : GenusLE x α := by
  intro N hN
  obtain ⟨r, hr, hrN⟩ := Metric.mem_nhds_iff.1 hN
  obtain ⟨m, U, -, hUd, hcov, hint⟩ := h r hr
  set C : Fin m → Set X := fun i => closure (U i) with hC
  have hCc : ∀ i, IsClosed (C i) := fun i => isClosed_closure
  have hcovC : ∀ y, ∃ i, y ∈ C i := fun y => mem_iUnion.1 (hcov ▸ mem_univ y)
  -- The pieces not containing `x`, and those containing it.
  set P := ⋃ (i) (_ : x ∉ C i), C i with hP
  set S := ⋃ (i) (_ : x ∈ C i), C i with hS
  have hPc : IsClosed P :=
    isClosed_iUnion_of_finite fun i => isClosed_iUnion_of_finite fun _ => hCc i
  have hSc : IsClosed S :=
    isClosed_iUnion_of_finite fun i => isClosed_iUnion_of_finite fun _ => hCc i
  have hPS : Pᶜ ⊆ S := fun y hy => by
    obtain ⟨i, hi⟩ := hcovC y
    by_cases hxi : x ∈ C i
    · exact mem_iUnion₂.2 ⟨i, hxi, hi⟩
    · exact absurd (mem_iUnion₂.2 ⟨i, hxi, hi⟩) hy
  refine ⟨Pᶜ, hPc.isOpen_compl, fun hx => ?_, fun y hy => hrN ?_, ?_⟩
  · obtain ⟨i, hi, hxi⟩ := mem_iUnion₂.1 hx
    exact hi hxi
  · obtain ⟨i, hxi, hyi⟩ := mem_iUnion₂.1 (hPS hy)
    rw [Metric.mem_ball]
    calc dist y x ≤ Metric.diam (C i) :=
          Metric.dist_le_diam_of_mem (hCc i).isCompact.isBounded hyi hxi
      _ = Metric.diam (U i) := Metric.diam_closure _
      _ < r := hUd i
  · -- The frontier lies in the union of the pairwise intersections of the pieces.
    set Q := ⋃ p : {p : Fin m × Fin m // p.1 ≠ p.2}, C p.1.1 ∩ C p.1.2 with hQ
    have hQα : transfiniteDerivedSet Q α = ∅ := by
      rw [hQ, transfiniteDerivedSet_iUnion fun p => (hCc _).inter (hCc _)]
      exact iUnion_eq_empty.2 fun p => hint _ _ p.2
    have hfQ : frontier Pᶜ ⊆ Q := by
      intro y hy
      rw [frontier_compl] at hy
      obtain ⟨j, hxj, hyj⟩ := mem_iUnion₂.1 (hPc.frontier_subset hy)
      rw [frontier_eq_closure_inter_closure] at hy
      obtain ⟨i, hxi, hyi⟩ := mem_iUnion₂.1 (closure_minimal hPS hSc hy.2)
      exact mem_iUnion.2 ⟨⟨(i, j), fun hij : i = j => hxj (hij ▸ hxi)⟩, hyi, hyj⟩
    exact subset_empty_iff.1 (hQα ▸ transfiniteDerivedSet_mono hfQ α)

/-- The points of the real line are regular: the frontier of an open interval is its two end
points. -/
theorem isRegularPoint_real (x : ℝ) : IsRegularPoint x := by
  intro U hU
  obtain ⟨r, hr, hrU⟩ := Metric.mem_nhds_iff.1 hU
  refine ⟨Metric.ball x r, Metric.isOpen_ball, Metric.mem_ball_self hr, hrU, ?_⟩
  rw [Real.ball_eq_Ioo, frontier_Ioo (by linarith)]
  exact Set.toFinite _

/-- The unit interval is a regular curve. -/
theorem isRegularCurve_unitInterval : IsRegularCurve unitInterval :=
  isCompact_Icc.isRegularCurve_subtype (isConnected_Icc zero_le_one)
    fun x _ => isRegularPoint_real x

/-- A regular point of a `T1` space has genus at most `1`: a finite frontier has an empty derived
set. -/
theorem genusLE_one_of_isRegularPoint {Y : Type u} [TopologicalSpace Y] [T1Space Y] {y : Y}
    (hy : IsRegularPoint y) : GenusLE y 1 := by
  intro U hU
  obtain ⟨V, hVo, hyV, hVU, hVf⟩ := hy U hU
  exact ⟨V, hVo, hyV, hVU, by rw [transfiniteDerivedSet_one, hVf.derivedSet_eq_empty]⟩

/-- (`III:genus-curves-literal`, p. 114) The counterexample to the literal reading "genus `< α`"
at `α = 1`: the unit interval is a curve with the decompositions of `HasGenusDecomposition _ 1`,
and its point `0` does not have genus `< 1`. A point of genus `< 1` has arbitrarily small open
neighbourhoods with empty frontiers (`GenusLE _ 0`), which are clopen; in the connected unit
interval the only nonempty clopen set is the whole interval, which is not small. -/
theorem unitInterval_genusCurvesLiteral_counterexample :
    IsCurve unitInterval ∧ HasGenusDecomposition unitInterval 1 ∧
      ¬ genus (0 : unitInterval) < ((1 : Ordinal.{0}) : WithTop Ordinal.{0}) := by
  have hreg := isRegularCurve_unitInterval
  have : CompactSpace unitInterval := hreg.1.1
  refine ⟨hreg.1, hasGenusDecomposition_of_forall_genusLE fun x =>
    genusLE_one_of_isRegularPoint (hreg.2 x), fun hlt => ?_⟩
  -- The infimum defining the genus is below `1`, so `GenusLE 0 γ` for some `γ < 1`, `γ = 0`.
  obtain ⟨γ, hγ⟩ := iInf_lt_iff.1 hlt
  obtain ⟨hG, hγ1⟩ := iInf_lt_iff.1 hγ
  rw [WithTop.coe_lt_coe, Order.lt_one_iff] at hγ1
  subst hγ1
  obtain ⟨V, hVo, h0V, hVU, hVf⟩ := hG {y | (y : ℝ) < 1}
    ((isOpen_lt continuous_subtypeVal continuous_const).mem_nhds (by simp))
  rw [transfiniteDerivedSet_zero] at hVf
  have hV : V = univ := ((isClopen_iff.1 (isClopen_iff_frontier_eq_empty.2 hVf)).resolve_left
    (nonempty_of_mem h0V).ne_empty)
  have h1 : ((1 : unitInterval) : ℝ) < 1 := hVU (hV ▸ mem_univ (1 : unitInterval))
  simp at h1

end Menger1927
