module

public import Menger1927.External.Menger1926.UniversalCurve
public import Menger1927.PartII.Defs
public import Menger1927.PartII.Ternary
public import Mathlib.Data.Set.Card
public import Mathlib.Topology.InductiveDimension.Functions

/-! # Part II (p. 106): the sponge, a universal curve

* `spongeDigits_iff` (`II:sponge-inner`): the subcubes of the unit cube that the construction
  removes (*die 7 inneren Würfel*) are those disjoint from the edges of the cube, and the digits of
  the others are `spongeDigits`; `card_compl_spongeDigits` (`II:sponge-inner-count`): of the `27`
  subcubes, `7` are removed.
* `spongeStepPaper_eq` (`II:sponge-construction`): the set that the construction of p. 106 leaves
  after `n` steps, removing the inner cubes with their boundaries and adding back the boundaries of
  the others as far as they were removed, is `spongeStep n`, the union of the cubes of the `n`-th
  step.
* `ncard_spongeCubes` (`II:sponge-count`): the `n`-th step has `20ⁿ` cubes of side `3⁻ⁿ`.
* `theorem_II_sponge` (`thm:II-sponge`): there are curves of `ℝ³`, continuous images of `[0, 1]`,
  that contain a homeomorphic image of every compact one-dimensional space;
  `mengerSponge_universal` (`II:sponge-universal`): the sponge `∏ I_n` is one.
* `mengerSponge_eq_universalCurve` (`II:sponge-bridge`): the sponge is the universal curve of
  Menger 1926, whose universality the paper cites (`External.Menger1926`).

`ℝ³` is `EuclideanSpace ℝ (Fin 3)`; a homeomorphic subset (*homöomorphe Teilmenge*) is the image of
a topological embedding; "stetig durchlaufbar" is `IsIntervalImage` (a continuous image of
`[0, 1]`); "eindimensional" is small inductive dimension `1`.
-/

@[expose] public section

open Set Topology

namespace Menger1927

/-- The digits of the kept subcubes: those with at most one coordinate equal to `1`. -/
theorem mem_spongeDigits (d : Fin 3 → Fin 3) :
    d ∈ spongeDigits ↔ ∀ i j, d i = 1 → d j = 1 → i = j := by
  simp only [spongeDigits, Finset.mem_filter, Finset.mem_univ, true_and, Finset.card_le_one]
  exact ⟨fun h i j hi hj => h i hi j hj, fun h i hi j hj => h i j hi hj⟩

/-- The digits of the kept subcubes, described by the coordinates that are not `1`: there are
two. -/
theorem mem_spongeDigits_iff_exists (d : Fin 3 → Fin 3) :
    d ∈ spongeDigits ↔ ∃ i j, i ≠ j ∧ d i ≠ 1 ∧ d j ≠ 1 := by
  rw [mem_spongeDigits]
  by_cases h0 : d 0 = 1 <;> by_cases h1 : d 1 = 1 <;> by_cases h2 : d 2 = 1 <;>
    simp [Fin.forall_fin_succ, Fin.exists_fin_succ, h0, h1, h2]

/-- The edges of the unit cube are those of the cube with the empty address. -/
theorem ternaryCubeEdges_zero (w : Fin 0 → Fin 3 → Fin 3) : ternaryCubeEdges w = unitCubeEdges := by
  ext x
  have h : x ∈ ternaryCube w ↔ ∀ i, 0 ≤ x i ∧ x i ≤ 1 :=
    forall_congr' fun i => by simp [ternaryCorner_eq, Ternary.corner_zero]
  refine and_congr h ?_
  simp [ternaryCorner_eq, Ternary.corner_zero]

/-- (`II:sponge-inner`, p. 106) "Unter diesen 27 Teilwürfeln befinden sich 7 Würfel, die fremd sind
zu den Kanten des Würfels": the subcube of the unit cube with digits `d` meets an edge of the unit
cube exactly when `d ∈ spongeDigits`. This is the bridge between the paper's description of the
kept cubes and the digits that define them. -/
theorem spongeDigits_iff (d : Fin 3 → Fin 3) :
    d ∈ spongeDigits ↔ (ternaryCube ![d] ∩ unitCubeEdges).Nonempty := by
  have h := not_disjoint_ternaryCubeEdges_iff ![d]
  rw [ternaryCubeEdges_zero, Set.not_disjoint_iff_nonempty_inter] at h
  rw [h, mem_spongeDigits_iff_exists]
  exact Iff.rfl

/-- (`II:sponge-inner-count`, p. 106) The construction removes `7` of the `27` subcubes. -/
theorem card_compl_spongeDigits : spongeDigitsᶜ.card = 7 := by
  decide

/-- The cubes of the paper's construction are those whose digits are all in `spongeDigits`: a
subcube meets the edges of the subdivided cube exactly when its digit is in `spongeDigits`. -/
theorem mem_spongeAddressesPaper {n : ℕ} (w : Fin n → Fin 3 → Fin 3) :
    w ∈ spongeAddressesPaper n ↔ ∀ k, w k ∈ spongeDigits := by
  induction n with
  | zero => exact iff_of_true (mem_univ w) fun k => k.elim0
  | succ n ih =>
    rw [Fin.forall_fin_succ', mem_spongeDigits_iff_exists, ← not_disjoint_ternaryCubeEdges_iff]
    exact and_congr (ih (Fin.init w)) Iff.rfl

/-- The union of the cubes of the `n`-th step, by addresses. -/
theorem mem_spongeStep {n : ℕ} {x : EuclideanSpace ℝ (Fin 3)} :
    x ∈ spongeStep n ↔ ∃ w : Fin n → Fin 3 → Fin 3, (∀ k, w k ∈ spongeDigits) ∧
      x ∈ ternaryCube w := by
  constructor
  · rintro ⟨_, ⟨w, hw, rfl⟩, hx⟩
    exact ⟨w, hw, hx⟩
  · rintro ⟨w, hw, hx⟩
    exact ⟨_, ⟨w, hw, rfl⟩, hx⟩

/-- (`II:sponge-construction`, p. 106) "Diese 7 Würfel (wir wollen sie die 7 *inneren* Würfel
nennen) nebst ihren Begrenzungen tilgen wir aus `W`. Zu jedem der 20 nicht getilgten Würfel
nehmen wir seine Begrenzung, soweit sie getilgt wurde, wieder hinzu und wiederholen in ihm diesen
Vorgang der Teilung in 27 Teilwürfel und der Tilgung der 7 inneren": the set that this construction
leaves after `n` steps (`spongeStepPaper n`) is `spongeStep n`, the union of the closed cubes of
side `3⁻ⁿ` whose addresses have all their digits in `spongeDigits`. A point of a kept cube that the
step removed lies in an inner cube, another cube of the same subdivision; so it is on the boundary
of the kept cube, and is added back. -/
theorem spongeStepPaper_eq (n : ℕ) : spongeStepPaper n = spongeStep n := by
  induction n with
  | zero =>
    ext x
    have h := iUnion_step_eq spongeDigits 0
    rw [show spongeStep 0 = _ from h, Ternary.mem_step_zero]
    exact Iff.rfl
  | succ n ih =>
    rw [spongeStepPaper, ih]
    apply Subset.antisymm
    · rintro x (⟨hx, hxr⟩ | hx)
      · obtain ⟨w, hw, hxw⟩ := mem_spongeStep.1 hx
        obtain ⟨d, hd⟩ := Ternary.exists_mem_cube_snoc hxw
        have hinit : Fin.init (Fin.snoc (α := fun _ => Fin 3 → Fin 3) w d) ∈
            spongeAddressesPaper n := by
          rw [Fin.init_snoc]
          exact (mem_spongeAddressesPaper w).2 hw
        refine mem_spongeStep.2 ⟨_, (mem_spongeAddressesPaper _).1 ⟨hinit, fun hdisj => hxr ?_⟩, hd⟩
        exact mem_iUnion.2 ⟨_, mem_iUnion.2 ⟨hinit, mem_iUnion.2 ⟨hdisj, hd⟩⟩⟩
      · obtain ⟨v, hv, hxv, -⟩ := mem_iUnion₂.1 hx
        exact mem_spongeStep.2 ⟨v, (mem_spongeAddressesPaper v).1 hv,
          (Ternary.isClosed_cube v).frontier_subset hxv⟩
    · intro x hx
      obtain ⟨v, hv, hxv⟩ := mem_spongeStep.1 hx
      by_cases hxr : x ∈ spongeRemoved n
      · refine .inr (mem_iUnion₂.2 ⟨v, (mem_spongeAddressesPaper v).2 hv, ?_, hxr⟩)
        simp only [spongeRemoved, mem_iUnion] at hxr
        obtain ⟨u, -, hu, hxu⟩ := hxr
        have huv : v ≠ u := by
          rintro rfl
          exact ((mem_spongeAddressesPaper v).2 hv).2 hu
        rw [ternaryCube_eq, (Ternary.isClosed_cube v).frontier_eq]
        exact ⟨hxv, fun hint => Set.disjoint_left.1 (Ternary.disjoint_interior_cube huv) hint hxu⟩
      · exact .inl ⟨mem_spongeStep.2 ⟨Fin.init v, fun k => hv _,
          Ternary.cube_subset_cube_init v hxv⟩, hxr⟩

/-- (`II:sponge-count`, p. 106) "Beim `n`-ten Schritt erhalten wir `20ⁿ` Würfel von der
Seitenlänge `1 / 3ⁿ`, deren Summe wir mit `I_n` bezeichnen": the cubes of the `n`-th step, each of
side `3⁻ⁿ` by its definition (`ternaryCube`), are `20ⁿ` distinct cubes. -/
theorem ncard_spongeCubes (n : ℕ) : (spongeCubes n).ncard = 20 ^ n := by
  have hcard : spongeDigits.card = 20 := by
    have h := Finset.card_compl_add_card spongeDigits
    rw [card_compl_spongeDigits, Fintype.card_fun, Fintype.card_fin] at h
    omega
  have himage : spongeCubes n =
      ternaryCube '' ((Fintype.piFinset fun _ : Fin n => spongeDigits :
        Finset (Fin n → Fin 3 → Fin 3)) : Set (Fin n → Fin 3 → Fin 3)) := by
    ext C
    simp only [spongeCubes, mem_ofPred_eq, mem_image, Finset.mem_coe, Fintype.mem_piFinset]
    exact exists_congr fun w => and_congr_right fun _ => eq_comm
  have hinj : Function.Injective (ternaryCube : (Fin n → Fin 3 → Fin 3) → _) :=
    Ternary.cube_injective
  rw [himage, ncard_image_of_injective _ hinj, ncard_coe_finset, Fintype.card_piFinset_const,
    hcard]

/-- (`II:sponge-bridge`, p. 106) The sponge of p. 106 is the universal curve of Menger 1926, as
`External.Menger1926` defines it. -/
theorem mengerSponge_eq_universalCurve : mengerSponge = External.Menger1926.universalCurve := rfl

/-- **Theorem** (`II:sponge-universal`, p. 106), the curve of the proof. "Die stetig durchlaufbare
Kurve `∏_{n=1}^∞ I_n` ist eine umfassendste Kurve im definierten Sinn": the sponge is a curve and
a continuous image of `[0, 1]`, and every compact metric space of dimension `1` has a topological
embedding into it. The paper cites the embedding to Menger 1926 (`External.Menger1926`), whose
universal curve is the sponge (`mengerSponge_eq_universalCurve`); that the sponge is a curve and a
continuous image of `[0, 1]` is `isCurve_and_isIntervalImage_digitSet`. -/
theorem mengerSponge_universal :
    IsCurve mengerSponge ∧ IsIntervalImage mengerSponge ∧
      ∀ (Y : Type) [MetricSpace Y] [CompactSpace Y], smallInductiveDimension Y = 1 →
        ∃ f : Y → mengerSponge, IsEmbedding f := by
  have h : mengerSponge = Ternary.digitSet (spongeDigits : Set (Fin 3 → Fin 3)) :=
    iInter_steps_eq spongeDigits
  have hcurve := isCurve_and_isIntervalImage_digitSet (D := (spongeDigits : Set (Fin 3 → Fin 3)))
    mem_spongeDigits
  rw [← h] at hcurve
  refine ⟨hcurve.1, hcurve.2, fun Y _ _ hY => ?_⟩
  rw [mengerSponge_eq_universalCurve]
  exact External.Menger1926.exists_isEmbedding_universalCurve Y hY

/-- **Theorem** (`thm:II-sponge`, p. 106). "Es existieren stetig durchlaufbare Kurven des `R₃`, die
zu jedem kompakten eindimensionalen Raum eine homöomorphe Teilmenge enthalten": there is a subset
`K` of `ℝ³` that is a curve and a continuous image of `[0, 1]`, such that every compact metric space
of dimension `1` has a topological embedding into `K`. -/
theorem theorem_II_sponge :
    ∃ K : Set (EuclideanSpace ℝ (Fin 3)), IsCurve K ∧ IsIntervalImage K ∧
      ∀ (Y : Type) [MetricSpace Y] [CompactSpace Y], smallInductiveDimension Y = 1 →
        ∃ f : Y → K, IsEmbedding f := by
  exact ⟨mengerSponge, mengerSponge_universal⟩

end Menger1927
