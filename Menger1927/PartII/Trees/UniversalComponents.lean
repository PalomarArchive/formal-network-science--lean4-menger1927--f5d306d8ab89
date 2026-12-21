module

public import ContinuumTheory.Dendrite.Countable

/-! # Part II (pp. 109-110): arcs of a tree curve, and the components of their complements

The two statements on which the embedding of a tree curve into `B_n` rests:

* `exists_isArc_isEndPoint` (`II:trees-embed-arc`): a tree curve with more than one point contains
  an arc whose end points are end points of the tree curve;
* `isTreeCurve_closure_components` (`II:trees-components`): the branch points on such an arc `s`,
  and the components of the complement of `s`, whose closures are the trees `b_i`.

The paper states both without an argument. The proofs use the theory of dendrites of the package
`ContinuumTheory`.
-/

@[expose] public section

open Set Topology

namespace Menger1927

/-- (`II:trees-embed-arc`, p. 109) "Wir wählen irgend einen zwei Endpunkte von `b` verbindenden
Teilbogen `s` von `b`": a tree curve with more than one point contains an arc whose end points are
end points of the tree curve. The paper gives no argument. The one used here: for `a ≠ b`, a maximal
element above `b` in the order in which `x ≤ y` when `x` lies on the arc from `a` to `y` is an end
point (`exists_cutNumber_eq_one_mem_cutInterval`); an end point `a` is found in this way from any
two points, and a second one from `a` and any other point. -/
theorem exists_isArc_isEndPoint {Y : Type*} [MetricSpace Y] (hY : IsTreeCurve Y) [Nontrivial Y] :
    ∃ (s : Set Y) (a b : Y), IsArc s a b ∧ IsEndPoint a ∧ IsEndPoint b := by
  have := hY.isDendrite
  exact exists_isArc_of_isEndPoint

/-- (`II:trees-components`, p. 110) For an arc `s` of a tree curve `b` joining two end points of
`b`: the branch points of `b` on `s` form a countable set ("die abzählbare Menge `t` der auf `s`
gelegenen Verzweigungspunkte von `b`"); `b - s` has countably many components, with diameters
tending to `0` (for every `ε > 0` only finitely many have diameter at least `ε`) "oder insbesondere
nur endlich viele Komponenten"; and the closure of each component is a tree curve ("deren
abgeschlossene Hüllen `b_{i₁}` (`i = 1, 2, …`) Bäume sind") that meets `s` in one point, a branch
point of `b` ("dem zu `b_{i₁}` gehörigen Punkt von `s`"). The scan prints "Verzweigunspunkte" and
"deren abgeschlossenen Hülle".

The paper gives no argument. The one used here: the component of a point `z` of `b - s` is the
component of `z` in the complement of the first point of `s` on the arcs from `z` to `s`
(`exists_closure_connectedComponentIn_compl_inter`); a component of large diameter contains one of
finitely many small connected sets that cover `b`
(`finite_setOf_le_diam_connectedComponentIn_compl`); and a branch point is the point between any
two of three points of a countable dense set (`countable_setOf_three_le_cutNumber`). -/
theorem isTreeCurve_closure_components {Y : Type*} [MetricSpace Y] (hY : IsTreeCurve Y)
    {s : Set Y} {a b : Y} (hs : IsArc s a b) (ha : IsEndPoint a) (hb : IsEndPoint b) :
    {z ∈ s | IsBranchPoint z}.Countable ∧
      {C : Set Y | ∃ z ∈ sᶜ, C = connectedComponentIn sᶜ z}.Countable ∧
      (∀ ε > 0, {C : Set Y | (∃ z ∈ sᶜ, C = connectedComponentIn sᶜ z) ∧
        ε ≤ Metric.diam C}.Finite) ∧
      ∀ z ∈ sᶜ, IsTreeCurve (closure (connectedComponentIn sᶜ z)) ∧
        ∃ p, closure (connectedComponentIn sᶜ z) ∩ s = {p} ∧ IsBranchPoint p := by
  have := hY.isDendrite
  have hab := hs.ne
  have hcl := hs.isClosed
  have hconn := hs.isConnected
  rw [isEndPoint_iff_cutNumber_eq_one] at ha hb
  refine ⟨countable_setOf_three_le_cutNumber.mono fun z hz =>
    isBranchPoint_iff_three_le_cutNumber.1 hz.2, countable_setOf_connectedComponentIn_compl hcl,
    fun ε hε => finite_setOf_le_diam_connectedComponentIn_compl hcl hconn hε, fun z hz => ?_⟩
  obtain ⟨r, hrs, hzr, heq, hcle, hinter⟩ :=
    exists_closure_connectedComponentIn_compl_inter hcl hconn hz
  refine ⟨hY.subtype isClosed_closure.isCompact
    (isConnected_connectedComponentIn_iff.2 hz).closure, r, hinter, ?_⟩
  rw [isBranchPoint_iff_three_le_cutNumber]
  -- The point `r` is between `z` and every point of `s`.
  have hgate : ∀ k ∈ s, r ∈ cutInterval z k := fun k hk hkC => by
    rw [← heq] at hkC
    exact connectedComponentIn_subset _ _ hkC hk
  have hsab := hs.eq_cutInterval
  have hra : a ≠ r := by
    rintro rfl
    rcases (cutNumber_eq_one_iff hab.symm).1 ha _ _ (hgate b hs.right_mem) with h | h
    · exact hzr h
    · exact hab h.symm
  have hrb : b ≠ r := by
    rintro rfl
    rcases (cutNumber_eq_one_iff hab).1 hb _ _ (hgate a hs.left_mem) with h | h
    · exact hzr h
    · exact hab h
  rw [hsab] at hrs hgate
  exact three_le_cutNumber_of_gate hrs hra hrb hzr hgate

end Menger1927
