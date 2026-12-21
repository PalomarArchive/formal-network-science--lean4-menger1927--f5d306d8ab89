module

public import Menger1927.External.Menger1925.OrderTwo

/-! # Part II (p. 107): the curves of order two

"Nach einem Theorem der Kurventheorie existieren nur endlich viele topologische Typen von Kurven
zweiter Ordnung und der Kreis ergibt sich als umfassendste Kurve zweiter Ordnung." The theorem
cited, in footnote 2, to Menger 1925, *Kurven*, p. 303, and to Urysohn's note in C. R. 175 (1922),
is stated in Urysohn's form, his Théorème I (p. 482): a curve of order at most `2` is a point, an
arc or a circle (`External.Menger1925.subsingleton_or_arc_or_circle_of_orderLE_two`). Satz XXIV of
*Kurven* gives the curves of order at most `2` with two end points or none.

* `order2_finitely_many_types` (`II:order2`): the curves of order at most `2` fall into finitely
  many topological types.
* `circle_universal_order2` (`II:order2-circle`): the circle is a curve of order at most `2` that
  contains a topological image of every curve of order at most `2`.

Both follow from the theorem cited. The types are those of the point, of `[0, 1]` and of the circle;
the circle is of order at most `2` (`Circle.orderLE_two` of the package `ContinuumTheory`), and
contains a point and, as the image of `[0, 1]` under `t ↦ exp (i t)`, an arc.

A curve of order two (*Kurve zweiter Ordnung*) is read as a curve all of whose points are of order
at most `2` (p. 97, *Kurven von höchstens `n`-ter Ordnung*). The circle is Mathlib's `Circle`.
-/

@[expose] public section

open Topology

namespace Menger1927

/-- (`II:order2`, p. 107) "Es existieren nur endlich viele topologische Typen von Kurven zweiter
Ordnung": there are finitely many spaces `Z i` such that every curve all of whose points are of
order at most `2` is homeomorphic to one of them. -/
theorem order2_finitely_many_types :
    ∃ (m : ℕ) (Z : Fin m → Type) (_ : ∀ i, TopologicalSpace (Z i)),
      ∀ (Y : Type) [MetricSpace Y], IsCurve Y → (∀ y : Y, OrderLE y 2) →
        ∃ i, Nonempty (Y ≃ₜ Z i) := by
  refine ⟨3, ![PUnit, unitInterval, Circle], Fin.cons (inferInstanceAs (TopologicalSpace PUnit))
    (Fin.cons (inferInstanceAs (TopologicalSpace unitInterval))
      (Fin.cons (inferInstanceAs (TopologicalSpace Circle)) finZeroElim)), ?_⟩
  intro Y _ hY h2
  rcases External.Menger1925.subsingleton_or_arc_or_circle_of_orderLE_two hY h2 with h | h | h
  · have := hY.2.1
    obtain ⟨y⟩ := this.toNonempty
    have : Unique Y := { default := y, uniq := fun z => Subsingleton.elim z y }
    exact ⟨0, ⟨Homeomorph.homeomorphOfUnique Y PUnit⟩⟩
  · exact ⟨1, h⟩
  · exact ⟨2, h⟩

/-- (`II:order2-circle`, p. 107) "Der Kreis ergibt sich als umfassendste Kurve zweiter Ordnung": the
circle is a curve all of whose points are of order at most `2`, and every such curve has a
topological embedding into the circle. -/
theorem circle_universal_order2 :
    (IsCurve Circle ∧ ∀ z : Circle, OrderLE z 2) ∧
      ∀ (Y : Type) [MetricSpace Y], IsCurve Y → (∀ y : Y, OrderLE y 2) →
        ∃ f : Y → Circle, IsEmbedding f := by
  refine ⟨⟨(isRegularCurve_of_forall_isRegularPoint fun z =>
    (Circle.orderLE_two z).isRegularPoint).1, Circle.orderLE_two⟩, ?_⟩
  intro Y _ hY h2
  rcases External.Menger1925.subsingleton_or_arc_or_circle_of_orderLE_two hY h2 with
    h | ⟨⟨e⟩⟩ | ⟨⟨e⟩⟩
  · exact ⟨fun _ => 1, .of_subsingleton _⟩
  · have := hY.1
    have hcont : Continuous fun y => Circle.exp (e y) :=
      Circle.exp.continuous.comp (continuous_subtypeVal.comp e.continuous)
    refine ⟨_, (hcont.isClosedEmbedding fun y z hyz => e.injective (Subtype.ext ?_)).isEmbedding⟩
    exact Circle.exp_injOn_Icc (by linarith [Real.two_le_pi]) (e y).2 (e z).2 hyz
  · exact ⟨e, e.isEmbedding⟩

end Menger1927
