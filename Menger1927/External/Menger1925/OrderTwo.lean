module

public import ContinuumTheory.Curve.Defs
public import Mathlib.Analysis.Complex.Circle
public import Mathlib.Topology.UnitInterval

/-! # Menger 1925: the curves of order at most two

K. Menger, *Grundzüge einer Theorie der Kurven*, Math. Ann. 95 (1925), 277-306, p. 303, as Menger
1927 cites it on p. 107: a curve all of whose points are of order at most `2` is a point, an arc or
a circle.
-/

@[expose] public section

open Topology

namespace External.Menger1925

/-- **Theorem** (`II:kurven-order2`, p. 107; Menger 1925, *Kurven*, p. 303). A curve all of whose
points are of order at most `2` is a point, an arc (homeomorphic to `[0, 1]`) or a circle
(homeomorphic to Mathlib's `Circle`). The point is the degenerate case: `IsCurve` holds for a
space with a single point. -/
theorem subsingleton_or_arc_or_circle_of_orderLE_two {Y : Type*} [MetricSpace Y] (hY : IsCurve Y)
    (h2 : ∀ y : Y, OrderLE y 2) :
    Subsingleton Y ∨ Nonempty (Y ≃ₜ unitInterval) ∨ Nonempty (Y ≃ₜ Circle) := by
  sorry

end External.Menger1925
