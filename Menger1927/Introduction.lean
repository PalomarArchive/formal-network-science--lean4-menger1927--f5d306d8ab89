module

public import ContinuumTheory.Curve.Defs
public import Mathlib.Topology.InductiveDimension.Functions
public import Mathlib.Topology.MetricSpace.Basic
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
      · refine TopologicalSpace.isTopologicalBasis_of_isOpen_of_nhds (fun V hV => hV.1) fun x U hxU hU => ?_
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
  sorry

end Menger1927
