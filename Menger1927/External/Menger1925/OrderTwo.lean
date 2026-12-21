module

public import ContinuumTheory.Curve.OrderTwo

/-! # Urysohn 1922 and Menger 1925: the curves of order at most two

The theorem that Menger 1927 cites on p. 107, in footnote 2 ("Vgl. Kurven, Math. Annalen 95, S. 303
… Das Theorem wird auch im wesentlichen in Urysohn's oben zitierter C. R.-Note … ausgesprochen"): a
curve all of whose points are of order at most `2` is a point, an arc or a circle.

The statement in this form is P. Urysohn, *Sur la ramification des lignes cantoriennes*, C. R.
Acad. Sci. Paris 175 (1922), 481-483, Théorème I (p. 482): "Une ligne sans points de ramification
est un arc simple ou une ligne simple fermée". Urysohn's points of ramification are the points of
index, in Menger's terms of order, at least `3`.

K. Menger, *Grundzüge einer Theorie der Kurven*, Math. Ann. 95 (1925), 277-306, Satz XXIV (p. 303),
gives a part of it: "Unter den kompakten Kontinua sind die einfachen Bögen identisch mit den
Kurven, welche abgesehen von zwei Endpunkten nur gewöhnliche Punkte enthalten; die einfachen
geschlossenen Kurven sind identisch mit jenen, welche nur gewöhnliche Punkte enthalten", the
ordinary points (*gewöhnliche Punkte*) being those of order `2`. This covers the curves of order at
most `2` with two end points or none, and does not exclude one end point, or infinitely many;
Satz XXV (p. 304), on the curves with only ordinary points apart from finitely many end and branch
points, assumes finitely many.

The proof is `orderLE_two_classification` of the package `ContinuumTheory`. An arc between two
non-cut points of the curve is the whole curve, or arcs from a point outside it to its two ends close
it to a circle, which is then the whole curve: otherwise some point would be the end of three arcs
that meet only in it, and so of order at least `3`.
-/

@[expose] public section

open Topology

namespace External.Menger1925

/-- **Theorem** (`II:kurven-order2`, p. 107; Urysohn 1922, Théorème I, p. 482; Menger 1925,
*Kurven*, Satz XXIV, p. 303, for two end points or none). A curve all of whose points are of order
at most `2` is a point, an arc (homeomorphic to `[0, 1]`) or a circle (homeomorphic to Mathlib's
`Circle`). The point is the degenerate case: `IsCurve` holds for a space with a single point. By an
arc between two non-cut points, closed to a circle by arcs from a point outside it. -/
theorem subsingleton_or_arc_or_circle_of_orderLE_two {Y : Type*} [MetricSpace Y] (hY : IsCurve Y)
    (h2 : ∀ y : Y, OrderLE y 2) :
    Subsingleton Y ∨ Nonempty (Y ≃ₜ unitInterval) ∨ Nonempty (Y ≃ₜ Circle) := by
  obtain ⟨hc, hconn, -⟩ := hY
  exact orderLE_two_classification h2

end External.Menger1925
