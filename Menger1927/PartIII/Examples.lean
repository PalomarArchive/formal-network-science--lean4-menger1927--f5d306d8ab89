module

public import Menger1927.PartIII.Defs
public import Mathlib.Analysis.Complex.Trigonometric
public import Mathlib.Analysis.Convex.Segment

/-! # Part III, the examples (pp. 112 and 114)

* The cone over a linear set (`III:type-exists`, p. 112): "Die Existenz von Punkten des Typus
  `(α, n)` erkennt man, indem man alle Punkte einer linearen Menge `A`, deren `(α - 1)`-te
  Ableitung genau `n` Punkte enthält, mit einem Punkt `q` ausserhalb der die Menge `A` tragenden
  Geraden durch Strecken verbindet. Die Summe aller dieser Strecken ist im Punkt `q` vom Typus
  `(α, n)`. In ähnlicher Weise zeigt man die Existenz von Punkten des Typus `(α, ω)`."
* The curve `y = sin(1/x)` (`III:sine`, p. 112).
* A point of limit genus (`III:limit-genus`, p. 112), which can be an isolated point of the points
  of highest genus of a curve (`III:limit-isolated`, p. 114, footnote 1).

The plane is `ℝ × ℝ`; its metric (the maximum of the coordinate distances) gives the usual
topology, and every notion here is topological. A curve in the plane is a set `K` with
`IsCurve K`, and the genus and type of a point of `K` are those in `K`.

## Readings

* The linear set `A` is compact (closed and bounded): otherwise the union of the segments is not
  compact, and not a curve. The line carrying it is the first axis, and `q` any point off it;
  any line and point off it are carried there by an affine homeomorphism of the plane.
* The sine curve: with `x > 0` as printed, the set is closed but not bounded, hence not a curve;
  the types are local, and those of the points of `x = 0` are those in any bounded piece
  `0 < x ≤ c` with the segment. Its points with `x > 0` are regular (of type `(1, 2)`,
  `III:sine-graph`), so "die halbregulären Punkte" of the claim are the semiregular points that are
  not regular (of order `ℵ₀`), the points of the segment.
* Menger gives no ambient space for the examples of type `(α, ω)` and of limit genus; they are
  stated in the plane, where his constructions live (cones over linear sets, shrinking to a point).

## References

* K. Menger, *Zur allgemeinen Kurventheorie*, Fund. Math. 10 (1927), 96-115, pp. 112 and 114.
-/

@[expose] public section

open Set Topology Ordinal

namespace Menger1927

/-- The union of the segments joining `q` to the points of `A` ("die Summe aller dieser
Strecken"). -/
def cone (q : ℝ × ℝ) (A : Set (ℝ × ℝ)) : Set (ℝ × ℝ) :=
  ⋃ a ∈ A, segment ℝ q a

/-- (`III:type-exists-cone`, p. 112) Let `A` be a compact set on the first axis whose `β`-th
derived set has exactly `n ≥ 1` points, and `q` a point off the axis. The union of the segments
joining `q` to the points of `A` is a curve, and `q` is a point of it of type `(β + 1, n)`. -/
theorem cone_hasType {A : Set (ℝ × ℝ)} (hA : IsCompact A) (hAL : ∀ a ∈ A, a.2 = 0)
    {q : ℝ × ℝ} (hq : q.2 ≠ 0) {β : Ordinal.{0}} {n : ℕ} (hn : 1 ≤ n)
    (hAn : (transfiniteDerivedSet A β).encard = n) :
    IsCurve (cone q A) ∧ ∃ h : q ∈ cone q A, HasType (⟨q, h⟩ : cone q A) (β + 1) n := by
  sorry

/-- (`III:type-exists`, p. 112) For every isolated ordinal `α = β + 1` of the first or second
number class and every `n ≥ 1`, some plane curve has a point of type `(α, n)`. -/
theorem theorem_III_type_exists {β : Ordinal.{0}} (hβ : β + 1 < ω₁) {n : ℕ} (hn : 1 ≤ n) :
    ∃ K : Set (ℝ × ℝ), IsCurve K ∧ ∃ p : K, HasType p (β + 1) n := by
  sorry

/-- (`III:type-exists-omega`, p. 112) "In ähnlicher Weise zeigt man die Existenz von Punkten des
Typus `(α, ω)`": for every isolated ordinal `α = β + 1` of the first or second number class, some
plane curve has a point of type `(α, ω)`. -/
theorem theorem_III_type_exists_omega {β : Ordinal.{0}} (hβ : β + 1 < ω₁) :
    ∃ K : Set (ℝ × ℝ), IsCurve K ∧ ∃ p : K, HasType p (β + 1) ⊤ := by
  sorry

/-- The curve of p. 112: the points `y = sin(1/x)`, `x > 0`, and the segment `x = 0`,
`-1 ≤ y ≤ 1` ("Häufungskontinuum"). -/
def sineCurve : Set (ℝ × ℝ) :=
  {z | 0 < z.1 ∧ z.2 = Real.sin z.1⁻¹} ∪ {z | z.1 = 0 ∧ -1 ≤ z.2 ∧ z.2 ≤ 1}

/-- (`III:sine`, p. 112) "In der Kurve, welche aus den Punkten `y = sin(1/x)`, `x > 0`, und dem
Häufungskontinuum `-1 ≦ y ≦ +1`, `x = 0` besteht, sind die halbregulären Punkte vom Typus
`(2, 2)`, bis auf die beiden Punkte `x = 0`, `y = ±1`, die vom Typus `(2, 1)` sind." The points
`(0, y)`, `-1 < y < 1`, are of type `(2, 2)`, and `(0, 1)` and `(0, -1)` of type `(2, 1)`. -/
theorem theorem_III_sine :
    (∀ y : ℝ, -1 < y → y < 1 →
      ∃ h : ((0 : ℝ), y) ∈ sineCurve, HasType (⟨((0 : ℝ), y), h⟩ : sineCurve) 2 2) ∧
    ∀ y : ℝ, (y = 1 ∨ y = -1) →
      ∃ h : ((0 : ℝ), y) ∈ sineCurve, HasType (⟨((0 : ℝ), y), h⟩ : sineCurve) 2 1 := by
  sorry

/-- (`III:sine-graph`, p. 112) The points `(x, sin(1/x))`, `x > 0`, of the sine curve are regular,
of type `(1, 2)`: the semiregular points of type `(2, 2)` or `(2, 1)` in `III:sine` are those that
are not regular. -/
theorem sineCurve_graph {x : ℝ} (hx : 0 < x) :
    ∃ h : (x, Real.sin x⁻¹) ∈ sineCurve,
      IsRegularPoint (⟨(x, Real.sin x⁻¹), h⟩ : sineCurve) ∧
        HasType (⟨(x, Real.sin x⁻¹), h⟩ : sineCurve) 1 2 := by
  sorry

/-- (`III:limit-genus`, p. 112) "Als Geschlecht `α` des Punktes `p` kann sich auch eine Grenzzahl
ergeben ... Es können beispielsweise zu dem Punkt `p` beliebig kleine Umgebungen existieren, deren
Begrenzungen leere Ableitungen von endlicher Ordnung besitzen, ohne dass schon beliebig kleine
Umgebungen existieren würden, so dass eine bestimmte endliche Ableitung aller dieser Begrenzungen
leer wäre." Some plane curve has a point of genus `ω`, which is what the example describes. -/
theorem theorem_III_limit_genus :
    ∃ K : Set (ℝ × ℝ), IsCurve K ∧
      ∃ p : K, genus p = ((ω : Ordinal.{0}) : WithTop Ordinal.{0}) := by
  sorry

/-- (`III:limit-isolated`, p. 114, footnote 1) "Punkte, deren Geschlecht eine Grenzzahl ist,
können, selbst wenn sie die Punkte höchsten Geschlechtes einer gegebenen Kurve sind, isoliert
auftreten." Some plane curve has a point `p` whose genus is a limit ordinal and is the highest
genus of the curve, and some neighbourhood of `p` has no other point of that genus. -/
theorem theorem_III_limit_isolated :
    ∃ K : Set (ℝ × ℝ), IsCurve K ∧ ∃ p : K,
      (∃ γ : Ordinal.{0}, Order.IsSuccLimit γ ∧ genus p = (γ : WithTop Ordinal.{0})) ∧
      (∀ q : K, genus q ≤ genus p) ∧
      ∃ U ∈ 𝓝 p, ∀ q ∈ U, q ≠ p → genus q < genus p := by
  sorry

end Menger1927
