module

public import ContinuumTheory.Arc.Characterization

/-! # Part I, the remark after Satz β (p. 100): the characterization of the arc

"Dieser Satz bildet in gewissem Sinn eine Verallgemeinerung von der Charakterisierung des einfachen
Bogens zwischen zwei Punkten `a` und `b` durch die Tatsache des Zerfallens nach Tilgung eines
beliebigen einzelnen Punktes." Menger recalls the classical characterization of the arc (N. J.
Lennes 1911, R. L. Moore 1920): a continuum is an arc between two of its points exactly when every
other point separates them in it.

* `isArc_iff_separatesIn` (`I:arc-characterization`). Menger gives no argument. The proof is the
  standard one by the separation order, `isArc_iff_separatesIn_singleton` of the package
  `ContinuumTheory`: the sides of the separations at the points of `K` that contain `a`, ordered by
  inclusion, make `K` a connected separable linear order with end points, whose order topology is
  the topology of `K`, hence a copy of `[0, 1]`.
-/

@[expose] public section

open Set Topology

namespace Menger1927

variable {X : Type*} [MetricSpace X]

/-- (`I:arc-characterization`, p. 100) The characterization of the arc that Menger recalls: a
compact connected set `K` of a metric space is an arc from `a` to `b` exactly when `a ≠ b` are
points of `K` and every other point of `K` separates `a` and `b` in `K` ("durch die Tatsache des
Zerfallens nach Tilgung eines beliebigen einzelnen Punktes"). By the separation order of `K`
(Lennes, Moore). -/
theorem isArc_iff_separatesIn {K : Set X} (hK : IsCompact K) (hKc : IsConnected K) {a b : X} :
    IsArc K a b ↔ a ∈ K ∧ b ∈ K ∧ a ≠ b ∧
      ∀ x ∈ K, x ≠ a → x ≠ b → SeparatesIn K {x} {a} {b} :=
  isArc_iff_separatesIn_singleton hK hKc

end Menger1927
