module

public import Menger1927.External.Menger1926.UniversalCurve
public import Menger1927.PartII.Defs
public import Mathlib.Data.Set.Card
public import Mathlib.Topology.InductiveDimension.Functions

/-! # Part II (p. 106): the sponge, a universal curve

* `spongeDigits_iff` and `card_compl_spongeDigits` (`II:sponge-inner`): of the `27` subcubes of the
  unit cube, the `7` that the construction removes (*die 7 inneren Würfel*) are those disjoint from
  the edges of the cube, and the digits of the others are `spongeDigits`.
* `spongeStepPaper_eq` (`II:sponge-construction`): the set that the construction of p. 106 leaves
  after `n` steps, removing the inner cubes with their boundaries and adding back the boundaries of
  the others as far as they were removed, is `spongeStep n`, the union of the cubes of the `n`-th
  step.
* `ncard_spongeCubes` (`II:sponge-count`): the `n`-th step has `20ⁿ` cubes of side `3⁻ⁿ`.
* `theorem_II_sponge` (`thm:II-sponge`): there are curves of `ℝ³`, continuous images of `[0, 1]`,
  that contain a homeomorphic image of every compact one-dimensional space;
  `mengerSponge_universal` (`thm:II-sponge`): the sponge `∏ I_n` is one.
* `mengerSponge_eq_universalCurve` (`II:sponge-bridge`): the sponge is the universal curve of
  Menger 1926, whose universality the paper cites (`External.Menger1926`).

`ℝ³` is `EuclideanSpace ℝ (Fin 3)`; a homeomorphic subset (*homöomorphe Teilmenge*) is the image of
a topological embedding; "stetig durchlaufbar" is `IsIntervalImage` (a continuous image of
`[0, 1]`); "eindimensional" is small inductive dimension `1`.
-/

@[expose] public section

open Set Topology

namespace Menger1927

/-- (`II:sponge-inner`, p. 106) "Unter diesen 27 Teilwürfeln befinden sich 7 Würfel, die fremd sind
zu den Kanten des Würfels": the subcube of the unit cube with digits `d` meets an edge of the unit
cube exactly when `d ∈ spongeDigits`. This is the bridge between the paper's description of the
kept cubes and the digits that define them. -/
theorem spongeDigits_iff (d : Fin 3 → Fin 3) :
    d ∈ spongeDigits ↔ (ternaryCube ![d] ∩ unitCubeEdges).Nonempty := by
  sorry

/-- (`II:sponge-inner-count`, p. 106) The construction removes `7` of the `27` subcubes. -/
theorem card_compl_spongeDigits : spongeDigitsᶜ.card = 7 := by
  decide

/-- (`II:sponge-construction`, p. 106) "Diese 7 Würfel (wir wollen sie die 7 *inneren* Würfel
nennen) nebst ihren Begrenzungen tilgen wir aus `W`. Zu jedem der 20 nicht getilgten Teilwürfel
nehmen wir seine Begrenzung, soweit sie getilgt wurde, wieder hinzu und wiederholen in ihm diesen
Vorgang der Teilung in 27 Teilwürfel und der Tilgung der 7 inneren": the set that this construction
leaves after `n` steps (`spongeStepPaper n`) is `spongeStep n`, the union of the closed cubes of
side `3⁻ⁿ` whose addresses have all their digits in `spongeDigits`. -/
theorem spongeStepPaper_eq (n : ℕ) : spongeStepPaper n = spongeStep n := by
  sorry

/-- (`II:sponge-count`, p. 106) "Beim `n`-ten Schritt erhalten wir `20ⁿ` Würfel von der
Seitenlänge `1 / 3ⁿ`, deren Summe wir mit `I_n` bezeichnen": the cubes of the `n`-th step, each of
side `3⁻ⁿ` by its definition (`ternaryCube`), are `20ⁿ` distinct cubes. -/
theorem ncard_spongeCubes (n : ℕ) : (spongeCubes n).ncard = 20 ^ n := by
  sorry

/-- **Theorem** (`thm:II-sponge`, p. 106). "Es existieren stetig durchlaufbare Kurven des `R₃`, die
zu jedem kompakten eindimensionalen Raum eine homöomorphe Teilmenge enthalten": there is a subset
`K` of `ℝ³` that is a curve and a continuous image of `[0, 1]`, such that every compact metric space
of dimension `1` has a topological embedding into `K`. -/
theorem theorem_II_sponge :
    ∃ K : Set (EuclideanSpace ℝ (Fin 3)), IsCurve K ∧ IsIntervalImage K ∧
      ∀ (Y : Type) [MetricSpace Y] [CompactSpace Y], smallInductiveDimension Y = 1 →
        ∃ f : Y → K, IsEmbedding f := by
  sorry

/-- **Theorem** (`II:sponge-universal`, p. 106), the curve of the proof. "Die stetig durchlaufbare
Kurve `∏_{n=1}^∞ I_n` ist eine umfassendste Kurve im definierten Sinn": the sponge is a curve and
a continuous image of `[0, 1]`, and every compact metric space of dimension `1` has a topological
embedding into it. The paper cites the embedding to Menger 1926 (`External.Menger1926`). -/
theorem mengerSponge_universal :
    IsCurve mengerSponge ∧ IsIntervalImage mengerSponge ∧
      ∀ (Y : Type) [MetricSpace Y] [CompactSpace Y], smallInductiveDimension Y = 1 →
        ∃ f : Y → mengerSponge, IsEmbedding f := by
  sorry

/-- (`II:sponge-bridge`, p. 106) The sponge of p. 106 is the universal curve of Menger 1926, as
`External.Menger1926` defines it. -/
theorem mengerSponge_eq_universalCurve : mengerSponge = External.Menger1926.universalCurve := rfl

end Menger1927
