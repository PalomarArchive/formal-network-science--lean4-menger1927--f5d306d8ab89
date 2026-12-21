module

public import ContinuumTheory.PeanoContinuum.HahnMazurkiewicz

/-! # Hahn and Mazurkiewicz: the continuous images of `[0, 1]`

H. Hahn, *Mengentheoretische Charakterisierung der stetigen Kurve*, Sitzungsber. Akad. Wiss. Wien,
Math.-Naturwiss. Kl., Abt. IIa, 123 (1914), 2433-2489, and S. Mazurkiewicz, *Sur les lignes de
Jordan*, Fund. Math. 1 (1920), 166-209: a compact connected metric space is locally connected if
and only if it is a continuous image of `[0, 1]`. Menger 1927 uses it on p. 111, without a
reference, when it names the same curves in two ways: "jede im kleinen zusammenhängende Kurve …,
oder, wie wir statt dessen auch sagen, jede stetig durchlaufbare … Kurve".

The theorem is `isIntervalImage_iff` of the package `ContinuumTheory`, with a textbook proof
(S. Willard, *General Topology*, Theorem 31.5): a locally connected continuum is a continuous image
of the Cantor set, and the map extends over the gaps of the Cantor set by small paths; conversely, a
continuous map of `[0, 1]` onto the space is a quotient map.
-/

@[expose] public section

namespace External.HahnMazurkiewicz

/-- **Theorem** (`II:hahn-mazurkiewicz`, p. 111; Hahn 1914, Mazurkiewicz 1920). A compact
connected metric space is locally connected (*im kleinen zusammenhängend*) if and only if it is a
continuous image of the unit interval (*stetig durchlaufbar*, `IsIntervalImage`). Proved by
extending a continuous map of the Cantor set onto the space over the gaps, and conversely by the
quotient topology. -/
theorem locallyConnectedSpace_iff_isIntervalImage (X : Type*) [MetricSpace X] [CompactSpace X]
    [ConnectedSpace X] : LocallyConnectedSpace X ↔ IsIntervalImage X :=
  ⟨fun _ => isIntervalImage_of_locallyConnectedSpace, fun h => h.locallyConnectedSpace⟩

end External.HahnMazurkiewicz
