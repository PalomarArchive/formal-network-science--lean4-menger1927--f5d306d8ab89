module

public import ContinuumTheory
public import Mathlib.Topology.InductiveDimension.Functions
public import Mathlib.Topology.MetricSpace.Basic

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
  sorry

/-- (`intro:one-dim`, p. 97) The `1`-dimensional continua are exactly the curves: a compact
connected metric space with more than one point is `1`-dimensional if and only if every point has
arbitrarily small neighbourhoods with totally disconnected boundaries. -/
theorem intro_one_dim (X : Type*) [MetricSpace X] [CompactSpace X] [ConnectedSpace X]
    [Nontrivial X] : smallInductiveDimension X = 1 ↔ IsCurve X := by
  sorry

end Menger1927
