module

public import Menger1927.External.HahnMazurkiewicz.IntervalImage
public import Menger1927.PartII.Defs
public import Mathlib.Topology.InductiveDimension.Functions

/-! # Part II (p. 111): curves as a semicontinuum of arcs and a zero-dimensional set

"Schliesslich bemerken wir, dass die oben implizit verwendete Darstellung der Baumkurven als Summe
eines Semikontinuums, das sich aus abzählbar vielen Bögen zusammensetzt, und einer
nulldimensionalen Menge allgemein für reguläre Kurven gilt. Sogar jede im kleinen zusammenhängende
Kurve, zu deren sämtlichen Punkten beliebig kleine Umgebungen mit abzählbaren Begrenzungen
existieren, oder, wie wir statt dessen auch sagen, jede stetig durchlaufbare halbreguläre Kurve, ist
Summe eines Semikontinuums bestehend aus abzählbar vielen Bögen und einer nulldimensionalen Menge."

* `theorem_II_semicontinuum` (`II:semicontinuum`): the locally connected semiregular curves.
* `semicontinuum_of_isRegularCurve` (`II:semicontinuum-regular`): the regular curves, for which the
  paper sketches a proof.

The decomposition is read as: a countable family of arcs whose union is a semicontinuum, and whose
complement has dimension at most `0`. "Nulldimensional" is read as dimension at most `0`, the
empty set included: for an arc, the arcs of the paper's sketch may cover the whole curve. Since
Menger's "Summe" need not be disjoint, the exact form holds too: for nonempty `X`, the complement of
the union of the arcs, with one point of `X` added, has dimension `0`, and its union with the
semicontinuum is `X`.

The paper's two names for the curves of `theorem_II_semicontinuum`, "im kleinen zusammenhängend"
and "stetig durchlaufbar", agree by the Hahn–Mazurkiewicz theorem
(`External.HahnMazurkiewicz.locallyConnectedSpace_iff_isIntervalImage`, `II:hahn-mazurkiewicz`);
the statement uses the first.
-/

@[expose] public section

open Set Topology

namespace Menger1927

/-- (`II:semicontinuum`, p. 111) Every locally connected curve all of whose points are semiregular
(have arbitrarily small neighbourhoods with countable frontiers) is the union of a semicontinuum
made of countably many arcs and of a set of dimension at most `0`: there is a countable family `𝒜`
of arcs whose union is a semicontinuum, and the complement of that union has small inductive
dimension at most `0`. -/
theorem theorem_II_semicontinuum {X : Type*} [MetricSpace X] (hX : IsCurve X)
    [LocallyConnectedSpace X] (hsr : ∀ x : X, IsSemiregularPoint x) :
    ∃ 𝒜 : Set (Set X), 𝒜.Countable ∧ (∀ A ∈ 𝒜, ∃ a b, IsArc A a b) ∧
      IsSemicontinuum (⋃₀ 𝒜) ∧ smallInductiveDimension ↥(⋃₀ 𝒜)ᶜ ≤ 0 := by
  sorry

/-- (`II:semicontinuum-regular`, p. 111) "Liegt z. B. eine reguläre Kurve vor, so hat man nur ein
System von Kontinua mit den oben (S. 102) angegebenen Eigenschaften zu bilden und in jedem dieser
Kontinua je zwei Begrenzungspunkte durch einen Teilbogen zu verbinden. Die Summe aller dieser
Bögen ist ein Semikontinuum mit nulldimensionalem Komplement": every regular curve is the union of a
semicontinuum made of countably many arcs and of a set of dimension at most `0`. -/
theorem semicontinuum_of_isRegularCurve {X : Type*} [MetricSpace X] (hX : IsRegularCurve X) :
    ∃ 𝒜 : Set (Set X), 𝒜.Countable ∧ (∀ A ∈ 𝒜, ∃ a b, IsArc A a b) ∧
      IsSemicontinuum (⋃₀ 𝒜) ∧ smallInductiveDimension ↥(⋃₀ 𝒜)ᶜ ≤ 0 := by
  sorry

end Menger1927
