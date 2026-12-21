module

public import ContinuumTheory.Curve.TernaryDigits
public import Menger1927.External.HahnMazurkiewicz.IntervalImage
public import Menger1927.PartII.Defs

/-! # Part II (pp. 106-107): the common part of the sponge and the carpet

The sponge and the carpet are made in the same way from the ternary subdivisions of the unit cube
and of the unit square: at each step the subcubes with digits in a given set are kept. The package
`ContinuumTheory` treats such sets in every dimension (`ContinuumTheory.Curve.TernaryDigits`). This
module carries its results over to the paper's cubes.

* `ternaryCube_eq`, `iUnion_step_eq`, `iInter_steps_eq`: the paper's cubes, steps and limit sets are
  those of the package.
* `not_disjoint_frontier_iff`, `not_disjoint_ternaryCubeEdges_iff`: a subcube meets the boundary,
  the edges, of the subdivided cube exactly when it is not a middle one in some direction, in two
  directions.
* `isCurve_and_isIntervalImage_digitSet`: when the digits kept are those with at most one coordinate
  equal to `1`, as for both the sponge and the carpet, the limit set is a curve and a continuous
  image of `[0, 1]`.
-/

@[expose] public section

open Set Topology

namespace Menger1927

variable {d : ℕ}

theorem ternaryCorner_eq {n : ℕ} (w : Fin n → Fin d → Fin 3) :
    ternaryCorner w = Ternary.corner w := rfl

theorem ternaryCube_eq {n : ℕ} (w : Fin n → Fin d → Fin 3) :
    ternaryCube w = Ternary.cube w := rfl

/-- The union of the cubes of the `n`-th step whose digits are in `D`. -/
theorem iUnion_step_eq (D : Finset (Fin d → Fin 3)) (n : ℕ) :
    ⋃₀ {C | ∃ w : Fin n → Fin d → Fin 3, (∀ k, w k ∈ D) ∧ C = ternaryCube w} =
      Ternary.step (D : Set (Fin d → Fin 3)) n := by
  ext x
  rw [Ternary.mem_step]
  constructor
  · rintro ⟨_, ⟨w, hw, rfl⟩, hx⟩
    exact ⟨w, hw, hx⟩
  · rintro ⟨w, hw, hx⟩
    exact ⟨_, ⟨w, hw, rfl⟩, hx⟩

/-- The set left in the limit, the intersection of the steps from the first on. -/
theorem iInter_steps_eq (D : Finset (Fin d → Fin 3)) :
    ⋂ n : ℕ, ⋃₀ {C | ∃ w : Fin (n + 1) → Fin d → Fin 3, (∀ k, w k ∈ D) ∧ C = ternaryCube w} =
      Ternary.digitSet (D : Set (Fin d → Fin 3)) := by
  rw [← Ternary.iInter_step_succ]
  exact iInter_congr fun n => iUnion_step_eq D (n + 1)

/-- A subcube meets the boundary of the subdivided cube exactly when some digit is not `1`. -/
theorem not_disjoint_frontier_iff {n : ℕ} (v : Fin (n + 1) → Fin d → Fin 3) :
    ¬ Disjoint (ternaryCube v) (frontier (ternaryCube (Fin.init v))) ↔
      ∃ i, v (Fin.last n) i ≠ 1 := by
  rw [ternaryCube_eq, ternaryCube_eq, Set.not_disjoint_iff]
  constructor
  · rintro ⟨x, hx, hxf⟩
    obtain ⟨-, i, hi⟩ := Ternary.mem_frontier_cube.1 hxf
    exact ⟨i, Ternary.last_ne_one_of_mem_cube hx hi⟩
  · rintro ⟨i, hi⟩
    obtain ⟨x, hx, hend⟩ := Ternary.exists_mem_cube_forall_end v
    exact ⟨x, hx, Ternary.mem_frontier_cube.2
      ⟨Ternary.cube_subset_cube_init v hx, i, hend i hi⟩⟩

/-- A subcube meets the edges of the subdivided cube exactly when two of its digits are not
`1`. -/
theorem not_disjoint_ternaryCubeEdges_iff {n : ℕ} (v : Fin (n + 1) → Fin 3 → Fin 3) :
    ¬ Disjoint (ternaryCube v) (ternaryCubeEdges (Fin.init v)) ↔
      ∃ i j, i ≠ j ∧ v (Fin.last n) i ≠ 1 ∧ v (Fin.last n) j ≠ 1 := by
  rw [Set.not_disjoint_iff]
  constructor
  · rintro ⟨x, hx, -, i, j, hij, hi, hj⟩
    exact ⟨i, j, hij, Ternary.last_ne_one_of_mem_cube hx hi,
      Ternary.last_ne_one_of_mem_cube hx hj⟩
  · rintro ⟨i, j, hij, hi, hj⟩
    obtain ⟨x, hx, hend⟩ := Ternary.exists_mem_cube_forall_end v
    exact ⟨x, hx, Ternary.cube_subset_cube_init v hx, i, j, hij, hend i hi, hend j hj⟩

/-- When the digits kept are those with at most one coordinate equal to `1`, the limit set is a
curve and a continuous image of `[0, 1]`. The paper states this of the sponge and of the carpet
without an argument. It is a continuum, as the decreasing intersection of the continua of the
steps; it is a curve, because the planes `x_i = (k + 1/2) / 3^n` cut it into small pieces and meet
it in totally disconnected sets; and for every `n` it is a finite union of continua of diameter at
most a multiple of `3^-n`, so that it is locally connected, and a continuous image of `[0, 1]` by
the theorem of Hahn and Mazurkiewicz (`External.HahnMazurkiewicz`). -/
theorem isCurve_and_isIntervalImage_digitSet {D : Set (Fin d → Fin 3)}
    (hD : ∀ e, e ∈ D ↔ ∀ i j, e i = 1 → e j = 1 → i = j) :
    IsCurve (Ternary.digitSet D) ∧ IsIntervalImage (Ternary.digitSet D) := by
  have hconn : Ternary.ConnectedDigits D := by
    have h : D = {e | ∀ i j, e i = 1 → e j = 1 → i = j} := Set.ext hD
    rw [h]
    exact Ternary.connectedDigits_atMostOne
  have hcurve := hconn.isCurve_digitSet fun e he => (hD e).1 he
  obtain ⟨hc, hconnected, -⟩ := id hcurve
  exact ⟨hcurve, (External.HahnMazurkiewicz.locallyConnectedSpace_iff_isIntervalImage _).1
    hconn.locallyConnectedSpace_digitSet⟩

end Menger1927
