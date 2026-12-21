module

public import ContinuumTheory.Curve.Defs
public import Mathlib.Topology.InductiveDimension.Functions
public import Mathlib.Topology.MetricSpace.Basic
public import Mathlib.Topology.MetricSpace.HausdorffDistance
public import Mathlib.Topology.Separation.Regular
public import Mathlib.Topology.Connected.TotallyDisconnected

/-! # Introduction (pp. 96-97): curves among the compact metric spaces

Menger recalls the dimension theory behind the notion of a curve: a space is `n`-dimensional when
each of its points has arbitrarily small neighbourhoods with at most `(n - 1)`-dimensional
boundaries, and `n` is least, the empty set alone being `(-1)`-dimensional (the small inductive
dimension, Mathlib's `smallInductiveDimension`). Among compact metric spaces the `0`-dimensional
ones are the totally disconnected ones, and the `1`-dimensional continua are the curves.

A continuum, in Menger's usage, is a compact connected space with more than one point.
-/

@[expose] public section

open Set Topology

namespace Menger1927

/-- (`intro:zero-dim`, p. 97) Among the compact metric spaces, the `0`-dimensional ones are the
totally disconnected ones ("die diskontinuierlichen"). A `0`-dimensional space is nonempty, the
empty space being `(-1)`-dimensional. -/
theorem intro_zero_dim (X : Type*) [MetricSpace X] [CompactSpace X] [Nonempty X] :
    smallInductiveDimension X = 0 ↔ TotallyDisconnectedSpace X := by
  constructor
  · intro h
    have : HasSmallInductiveDimensionLE X 0 := by
      rw [← smallInductiveDimension_le_iff, h]
      rfl
    have : ZeroDimensionalSpace X := this
    infer_instance
  · intro _
    have : ZeroDimensionalSpace X := inferInstance
    exact_mod_cast smallInductiveDimension_eq 0 this
      (by rw [hasSmallInductiveDimensionLT_zero_iff]; exact not_isEmpty_of_nonempty X)

/-- (`intro:one-dim`, p. 97) The `1`-dimensional continua are exactly the curves: a compact
connected metric space with more than one point is `1`-dimensional if and only if every point has
arbitrarily small neighbourhoods with totally disconnected boundaries. -/
theorem intro_one_dim (X : Type*) [MetricSpace X] [CompactSpace X] [ConnectedSpace X]
    [Nontrivial X] : smallInductiveDimension X = 1 ↔ IsCurve X := by
  -- A nonempty compact space of dimension at most `0` is totally disconnected, which a connected
  -- space with two points is not: the dimension is not at most `0`.
  have hnot0 : ¬ HasSmallInductiveDimensionLT X 1 := by
    intro h
    have : ZeroDimensionalSpace X := h
    have : Subsingleton X := subsingleton_of_preconnected_totallyDisconnected
    obtain ⟨x, y, hxy⟩ := exists_pair_ne X
    exact hxy (Subsingleton.elim x y)
  constructor
  · intro h
    have hle : HasSmallInductiveDimensionLE X 1 := by
      rw [← smallInductiveDimension_le_iff, h]
      rfl
    refine ⟨inferInstance, inferInstance, fun x U hU => ?_⟩
    obtain _ | ⟨_, s, hs, hfr⟩ := hle
    obtain ⟨V, hVs, hxV, hVU⟩ := hs.mem_nhds_iff.1 hU
    have : ZeroDimensionalSpace (frontier V) := hfr V hVs
    exact ⟨V, hs.isOpen hVs, hxV, hVU, totallyDisconnectedSpace_subtype_iff.1 inferInstance⟩
  · rintro ⟨-, -, hcurve⟩
    have hle : HasSmallInductiveDimensionLE X 1 := by
      refine .succ 1 {V | IsOpen V ∧ IsTotallyDisconnected (frontier V)} ?_ ?_
      · refine TopologicalSpace.isTopologicalBasis_of_isOpen_of_nhds (fun V hV => hV.1)
          fun x U hxU hU => ?_
        obtain ⟨V, hVo, hxV, hVU, hV⟩ := hcurve x U (hU.mem_nhds hxU)
        exact ⟨V, ⟨hVo, hV⟩, hxV, hVU⟩
      · rintro V ⟨-, hV⟩
        have : TotallyDisconnectedSpace (frontier V) := totallyDisconnectedSpace_subtype_iff.2 hV
        have : CompactSpace (frontier V) := isCompact_iff_compactSpace.1 isClosed_frontier.isCompact
        have : ZeroDimensionalSpace (frontier V) := inferInstance
        exact this
    exact_mod_cast smallInductiveDimension_eq 1 hle hnot0

/-- (`intro:curve-subspace`, p. 96, footnote 2) "Ein Teilkontinuum `K` irgend eines Raumes, z. B.
eines `R_n`, heisst demgemäss Kurve, wenn zu jedem Punkt von `K` beliebig kleine Umgebungen
existieren, deren Begrenzungen mit `K` zusammenhangslose Durchschnitte haben": for a compact
connected set `K` of a metric space, this condition, on neighbourhoods taken in the whole space, is
equivalent to `K` being a curve in itself. -/
theorem intro_curve_subspace {X : Type*} [MetricSpace X] {K : Set X} (hK : IsCompact K)
    (hKc : IsConnected K) :
    IsCurve K ↔ ∀ x ∈ K, ∀ U ∈ 𝓝 x, ∃ V, IsOpen V ∧ x ∈ V ∧ V ⊆ U ∧
      IsTotallyDisconnected (frontier V ∩ K) := by
  constructor
  · rintro ⟨-, -, hcurve⟩ x hx U hU
    obtain ⟨ε, hε, hεU⟩ := Metric.mem_nhds_iff.1 hU
    obtain ⟨V', hV'o, hxV', hV'B, hV'fr⟩ := hcurve ⟨x, hx⟩ ((↑) ⁻¹' Metric.ball x ε)
      (continuous_subtypeVal.continuousAt.preimage_mem_nhds (Metric.ball_mem_nhds x hε))
    obtain ⟨O, hOo, rfl⟩ := isOpen_induced_iff.1 hV'o
    have hxO : x ∈ O := hxV'
    have hWB : K ∩ O ⊆ Metric.ball x ε := fun y hy =>
      hV'B (show (⟨y, hy.1⟩ : K) ∈ ((↑) ⁻¹' O : Set K) from hy.2)
    -- The frontier in `K` of its open set `K ∩ O`, as a set of `X`, is totally disconnected.
    have hF : IsTotallyDisconnected (K ∩ (closure (K ∩ O) \ O)) := by
      have h := IsEmbedding.subtypeVal.isTotallyDisconnected_image.2 hV'fr
      refine fun t hts ht => h t (hts.trans ?_) ht
      rintro y ⟨hyK, hyc, hyO⟩
      refine ⟨⟨y, hyK⟩, ?_, rfl⟩
      rw [hV'o.frontier_eq, IsEmbedding.subtypeVal.closure_eq_preimage_closure_image,
        Subtype.image_preimage_coe]
      exact ⟨hyc, hyO⟩
    -- An open set `V` of `X` with `K ∩ O ⊆ V ⊆ U`, whose closure meets `K \ O` only in the closure
    -- of `K ∩ O`: the points of the ball nearer to `K ∩ O` than to `K \ O`.
    obtain ⟨V, hVo, hWV, hVU, hVcl⟩ : ∃ V, IsOpen V ∧ K ∩ O ⊆ V ∧ V ⊆ U ∧
        ∀ y ∈ K, y ∈ closure V → y ∉ O → y ∈ closure (K ∩ O) := by
      rcases (K \ O).eq_empty_or_nonempty with hC | hC
      · exact ⟨Metric.ball x ε, Metric.isOpen_ball, hWB, hεU,
          fun y hy _ hyO => absurd (sdiff_eq_empty.1 hC hy) hyO⟩
      have hCcl : IsClosed (K \ O) := hK.isClosed.sdiff hOo
      refine ⟨Metric.ball x ε ∩ {y | Metric.infDist y (K ∩ O) < Metric.infDist y (K \ O)},
        Metric.isOpen_ball.inter
          (isOpen_lt (Metric.continuous_infDist_pt _) (Metric.continuous_infDist_pt _)),
        fun y hy => ⟨hWB hy, ?_⟩, inter_subset_left.trans hεU, fun y hyK hyV hyO => ?_⟩
      · show Metric.infDist y (K ∩ O) < Metric.infDist y (K \ O)
        rw [Metric.infDist_zero_of_mem hy]
        exact (hCcl.notMem_iff_infDist_pos hC).1 fun h => h.2 hy.2
      · have h1 := closure_lt_subset_le (Metric.continuous_infDist_pt _)
          (Metric.continuous_infDist_pt _) (closure_mono inter_subset_right hyV)
        have h1 : Metric.infDist y (K ∩ O) ≤ Metric.infDist y (K \ O) := h1
        rw [Metric.infDist_zero_of_mem (show y ∈ K \ O from ⟨hyK, hyO⟩)] at h1
        have hW : (K ∩ O).Nonempty := ⟨x, hx, hxO⟩
        exact (Metric.mem_closure_iff_infDist_zero hW).2 (le_antisymm h1 Metric.infDist_nonneg)
    refine ⟨V, hVo, hWV ⟨hx, hxO⟩, hVU, fun t hts ht => hF t (hts.trans ?_) ht⟩
    rintro y ⟨hyfr, hyK⟩
    rw [hVo.frontier_eq] at hyfr
    have hyO : y ∉ O := fun hyO => hyfr.2 (hWV ⟨hyK, hyO⟩)
    exact ⟨hyK, hVcl y hyK hyfr.1 hyO, hyO⟩
  · intro h
    refine ⟨isCompact_iff_compactSpace.1 hK, isConnected_iff_connectedSpace.1 hKc,
      fun x U hU => ?_⟩
    obtain ⟨u, hu, huU⟩ := (mem_nhds_subtype K x U).1 hU
    obtain ⟨V, hVo, hxV, hVu, hV⟩ := h x x.2 u hu
    refine ⟨((↑) : K → X) ⁻¹' V, hVo.preimage continuous_subtypeVal, hxV,
      (preimage_mono hVu).trans huU,
      IsEmbedding.subtypeVal.isTotallyDisconnected fun t hts ht => hV t (hts.trans ?_) ht⟩
    rintro _ ⟨y, hy, rfl⟩
    exact ⟨continuous_subtypeVal.frontier_preimage_subset V hy, y.2⟩

end Menger1927
