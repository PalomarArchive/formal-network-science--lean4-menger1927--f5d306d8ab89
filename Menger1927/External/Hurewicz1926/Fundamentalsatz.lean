module

public import Mathlib.Topology.MetricSpace.Basic
public import Mathlib.Topology.Connected.Basic
public import ContinuumTheory.Continuum.ClosedComponent

/-! # Hurewicz 1926: the Fundamentalsatz on systems of neighbourhoods

W. Hurewicz, *Normalbereiche und Dimensionstheorie*, Math. Ann. 96 (1926); an earlier form is in
K. Menger, *Grundzüge einer Theorie der Kurven*, Math. Ann. 95 (1925), p. 287. Menger 1927 states
it on p. 113 and attributes it "in der oben angeführten Schärfe" to Hurewicz:

"Es liege in einen [sic] kompakten metrischen Raum ein System von Umgebungen vor, welches folgenden
Bedingungen genügt: 1) Neben je zwei Umgebungen `U₁` und `U₂` des Systems gehört auch die Umgebung
`U₁ + U₂` dem System an. 2) Neben jeder Umgebung `U` des Systems gehört dem System auch jede
Umgebung an, deren Begrenzung Teil der Begrenzung von `U` ist, wobei die leere Menge als Teil jeder
Menge gilt. Unter diesen Voraussetzungen ist die Menge aller jener Punkte des Raumes, auf die sich
Umgebungen des vorgelegten Systems nicht zusammenziehen, ein `F_σ`, das zu jedem seiner Punkte ein
diesen Punkt enthaltendes Teilkontinuum enthält."

## Readings

* An Umgebung is an open set, its Begrenzung its frontier, and `U₁ + U₂` the union.
* The system contracts to `x` when every neighbourhood of `x` contains a set of the system that
  contains `x`; `nonContractionSet S` is the set of the points to which it does not.
* A Teilkontinuum is a compact connected subset with more than one point, as Kontinuum is in
  Menger's usage. With one-point continua allowed, the conclusion would say nothing beyond `F_σ`,
  and Menger's consequence on p. 113 (a condensed set of points of genus `> α`) would not follow.
* The system is nonempty ("ein System von Umgebungen"). Condition 2) then puts every open and
  closed set, the empty set among them, into the system. The empty system satisfies 1) and 2)
  vacuously, and for it the conclusion fails in a one-point space, whose single point is not in
  any nondegenerate continuum.
* `F_σ`: a countable union of closed sets, stated as such.

## In Hurewicz's paper

Hurewicz works with a compact set `M` of a separable metric space and a domain `𝔑` of sets. A point
is an Unstetigkeitspunkt of `M` with respect to `𝔑` when a sequence of neighbourhoods whose
frontiers meet `M` in sets of `𝔑` contracts to it, and a Stetigkeitspunkt otherwise (§ 5, p. 758).
Theorem III (p. 759) says that every Stetigkeitspunkt of `M` lies in a continuum all of whose points
are Stetigkeitspunkte. Footnote 25 (pp. 759-760) extends it from Normalbereiche to every domain that
contains the subsets of its sets and the finite unions of its sets that are closed in the union. The
Stetigkeitspunkte form an `F_σ` by the theorem of Menger and Urysohn that Hurewicz quotes on p. 748
(footnote 13), whose argument applies to `𝔑` unchanged. For such a domain, the open sets whose
frontiers are in `𝔑` form a nonempty system with Menger's conditions 1) and 2), whose points of
non-contraction are the Stetigkeitspunkte of the whole space: Menger's statement contains Theorem
III for `M` the whole space, with the `F_σ` part. Menger's Satz VII (1925, p. 287) is about a "total
vollständiger Raum", in which bounded closed sets are compact, and has the same conditions on the
system, with the sets of empty frontier put into it by a third one. It concludes that the set of
non-contraction is a condensed `F_σ` each relatively open subset of which contains continua; it does
not give a continuum through each point.

## Proof

Hurewicz's argument of § 4 (pp. 751-753), which § 5 carries over to `𝔑`. The closed component of `x`
with respect to the system is the set of the points `q` such that no set of the system contains `q`
and has a closure missing `x`. It is closed and connected (Satz XVII); it contains `q` exactly when
the closed component of `q` contains `x` (Satz XVI); and it is `{x}` exactly when the system
contracts to `x` (Satz XVIII). So the closed component of a point to which the system does not
contract is a continuum with more than one point, all of whose points are points to which the system
does not contract (Satz XX). Hurewicz's sets `U - closure(U₁ + ... + Uₘ)`, where the sets `Uᵢ` of
the system cover the frontier of the open set `U`, are in the system by conditions 1) and 2), since
their frontiers lie in that of `U₁ + ... + Uₘ`. The `F_σ` part is the argument of Menger that
Hurewicz quotes in footnote 13: for each `n`, the points in no set of the system that lies in a ball
of radius `1 / (n + 1)` form a closed set. The general lemmas are in
`ContinuumTheory.Continuum.ClosedComponent` (`IsMengerSystem`, `closedComponent`).
-/

@[expose] public section

open Set Topology

namespace External.Hurewicz1926

variable {X : Type*} [TopologicalSpace X]

/-- The points to which the system `S` does not contract: the points `x` with a neighbourhood that
contains no set of `S` containing `x`. -/
def nonContractionSet (S : Set (Set X)) : Set X :=
  {x | ¬ ∀ W ∈ 𝓝 x, ∃ V ∈ S, x ∈ V ∧ V ⊆ W}

/-- (`III:fundamentalsatz`, p. 113; Hurewicz 1926) In a compact metric space, let `S` be a nonempty
system of open sets such that 1) the union of two sets of `S` is in `S`, and 2) every open set whose
frontier is contained in the frontier of a set of `S` is in `S`. Then the set of points to which `S`
does not contract is an `F_σ` (a countable union of closed sets), and each of its points lies in a
continuum with more than one point contained in it. -/
theorem fundamentalsatz {X : Type*} [MetricSpace X] [CompactSpace X] (S : Set (Set X))
    (hS : ∀ U ∈ S, IsOpen U) (hne : S.Nonempty)
    (h₁ : ∀ U₁ ∈ S, ∀ U₂ ∈ S, U₁ ∪ U₂ ∈ S)
    (h₂ : ∀ U ∈ S, ∀ V : Set X, IsOpen V → frontier V ⊆ frontier U → V ∈ S) :
    (∃ T : Set (Set X), (∀ t ∈ T, IsClosed t) ∧ T.Countable ∧ nonContractionSet S = ⋃₀ T) ∧
      ∀ x ∈ nonContractionSet S, ∃ C ⊆ nonContractionSet S,
        x ∈ C ∧ IsCompact C ∧ IsConnected C ∧ C.Nontrivial :=
  ⟨isFσ_setOf_not_contractsTo hS, fun _ hx =>
    IsMengerSystem.exists_continuum_of_not_contractsTo ⟨hS, hne, h₁, h₂⟩ hx⟩

end External.Hurewicz1926
