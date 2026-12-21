module

public import Mathlib.Topology.Connected.LocallyConnected

/-! # Hahn 1921: the components of an open set of a locally connected space are open

H. Hahn, *Über die Komponenten offener Mengen*, Fund. Math. 2 (1921), 189-192; see also
C. Kuratowski, Fund. Math. 1 (1920), p. 43. Menger 1927 uses it on p. 100 ("nach einem bekannten
Satz"). Mathlib proves it as `IsOpen.connectedComponentIn`.
-/

@[expose] public section

namespace External.Hahn1921

/-- (`ext:hahn1921-components-open`, Hahn 1921) In a locally connected space, every component of an open set is open. Proved by
Mathlib's `IsOpen.connectedComponentIn`. -/
theorem isOpen_connectedComponentIn {X : Type*} [TopologicalSpace X] [LocallyConnectedSpace X]
    {O : Set X} (hO : IsOpen O) (x : X) : IsOpen (connectedComponentIn O x) :=
  hO.connectedComponentIn

end External.Hahn1921
