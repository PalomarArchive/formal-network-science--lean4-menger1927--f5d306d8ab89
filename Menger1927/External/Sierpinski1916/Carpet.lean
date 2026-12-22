module

public import ContinuumTheory.Curve.TernaryDigits
public import ContinuumTheory.Plane.MiddleCells
public import Mathlib.Analysis.InnerProductSpace.PiL2

/-! # Sierpiński 1916: a plane curve that contains every plane curve

W. Sierpiński, *Sur une courbe cantorienne qui contient une image biunivoque et continue de toute
courbe donnée*, C. R. Acad. Sci. Paris 162 (1916), 629-632, as Menger 1927 cites it on p. 106: the
curve now called the Sierpiński carpet contains a homeomorphic image of every plane curve. A plane
curve, in Sierpiński's (Cantor's) sense, is a plane continuum without interior points.

The carpet is built from the unit square `[0, 1]²` by dividing it into `9` subsquares of side
`1 / 3`, removing the open innermost one (with lower corner `(1/3, 1/3)`), and repeating this in
every remaining square: what is left at each step is the union of the remaining closed squares.

* `carpet_universal` is the theorem: the carpet is a plane curve, and it contains a topological
  image of every plane curve.
* `carpet_eq_digitSet`: the carpet is the set given by the digits `keptDigits` in the sense of
  `ContinuumTheory.Curve.TernaryDigits`.

The embedding is Sierpiński's. For a plane curve `K` he divides a square around `K` by lines
parallel to its sides, first into nine rectangles, then each of these into nine, and so on, so that
the innermost rectangle of each division misses `K`; the increasing correspondence between these
lines and those of the carpet's squares, in each of the two coordinates, extends to a homeomorphism
of the plane, which maps `K` into the carpet. He asks that the interior of the innermost rectangle
miss `K`, and here the closed rectangle does. The construction of the lines and of the homeomorphism
is `exists_orderIso_forall_exists_notMem_middle` of the package ContinuumTheory, which uses of `K`
only that it is compact and without interior points; a point of the unit square that lies in none of
the closed innermost squares is in the carpet (`mem_carpet_of_forall_exists_notMem`).

That the carpet is a plane curve is evident to Sierpiński. It is the intersection of the compact
connected sets left at the steps (`Ternary.ConnectedDigits.isConnected_digitSet`). It has no
interior points (`interior_carpet`), since each of its points is a limit of centres of removed
squares.
-/

@[expose] public section

open Set Topology

namespace External.Sierpinski1916

/-- The digits `d ∈ {0, 1, 2}²` of the subsquares kept at each step: all but `(1, 1)`. -/
def keptDigits : Finset (Fin 2 → Fin 3) :=
  Finset.univ.filter fun d => d ≠ fun _ => 1

/-- The squares kept at the `n`-th step. -/
def squares (n : ℕ) : Set (Set (EuclideanSpace ℝ (Fin 2))) :=
  {C | ∃ w : Fin n → Fin 2 → Fin 3, (∀ k, w k ∈ keptDigits) ∧ C = Ternary.cube w}

/-- Sierpiński's curve: the intersection over `n ≥ 1` of the unions of the squares kept at the
`n`-th step. -/
def carpet : Set (EuclideanSpace ℝ (Fin 2)) :=
  ⋂ n : ℕ, ⋃₀ squares (n + 1)

/-- The digits of the kept squares are those with at most one coordinate equal to `1`. -/
theorem mem_keptDigits (d : Fin 2 → Fin 3) :
    d ∈ keptDigits ↔ ∀ i j, d i = 1 → d j = 1 → i = j := by
  simp only [keptDigits, Finset.mem_filter, Finset.mem_univ, true_and, Function.ne_iff]
  by_cases h0 : d 0 = 1 <;> by_cases h1 : d 1 = 1 <;>
    simp [Fin.forall_fin_two, Fin.exists_fin_two, h0, h1]

/-- The carpet is the set given by the kept digits. -/
theorem carpet_eq_digitSet : carpet = Ternary.digitSet (keptDigits : Set (Fin 2 → Fin 3)) :=
  (iInter_congr fun n => Ternary.sUnion_cubes_eq_step _ (n + 1)).trans Ternary.iInter_step_succ

/-- The carpet has no interior points: the centres of the squares that contain a point of the carpet
converge to this point, and the centre of a square of step `n` is removed at the step `n + 1`. -/
theorem interior_carpet : interior carpet = ∅ := by
  refine not_nonempty_iff_eq_empty.1 fun ⟨x, hx⟩ => ?_
  choose w _ hw using fun n => Ternary.mem_step.1
    (Ternary.digitSet_subset_step n (carpet_eq_digitSet ▸ interior_subset hx))
  have hc : Filter.Tendsto (fun n : ℕ => WithLp.toLp 2 fun i =>
      Ternary.corner (w n) i + (3 ^ n : ℝ)⁻¹ / 2) Filter.atTop (𝓝 x) := by
    refine ((PiLp.homeomorph 2 (fun _ : Fin 2 => ℝ)).isInducing.tendsto_nhds_iff).2
      (tendsto_pi_nhds.2 fun i => tendsto_iff_dist_tendsto_zero.2
        (squeeze_zero (fun _ => dist_nonneg) (fun n => ?_) (tendsto_inv_atTop_zero.comp
          (tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1 : ℝ) < 3)))))
    have hpos : (0 : ℝ) < (3 ^ n : ℝ)⁻¹ := by positivity
    change dist (Ternary.corner (w n) i + (3 ^ n : ℝ)⁻¹ / 2) (x i) ≤ (3 ^ n : ℝ)⁻¹
    rw [Real.dist_eq, abs_le]
    constructor <;> linarith [(hw n i).1, (hw n i).2]
  obtain ⟨n, hn⟩ := (hc.eventually_mem (isOpen_interior.mem_nhds hx)).exists
  obtain ⟨v, hv, hcv⟩ := Ternary.mem_step.1
    (Ternary.digitSet_subset_step (n + 1) (carpet_eq_digitSet ▸ interior_subset hn))
  refine disjoint_left.1 (Ternary.disjoint_interior_cube fun h => ?_) (?_ : _ ∈ interior
    (Ternary.cube (Fin.snoc (α := fun _ => Fin 2 → Fin 3) (w n) fun _ => 1))) hcv
  · have h1 := hv (Fin.last n)
    rw [← h, Fin.snoc_last] at h1
    exact (Finset.mem_filter.1 h1).2 rfl
  · rw [Ternary.interior_cube]
    intro i
    have hpos : (0 : ℝ) < (3 ^ (n + 1) : ℝ)⁻¹ := by positivity
    rw [Ternary.corner_init, Fin.init_snoc, Fin.snoc_last, Fin.val_one, Nat.cast_one]
    simp only [Ternary.inv_three_pow_succ n]
    constructor <;> linarith

/-- A point of the unit square that lies in none of the closed squares in the middle of the squares
of a subdivision is a point of the carpet. -/
theorem mem_carpet_of_forall_exists_notMem {x : EuclideanSpace ℝ (Fin 2)}
    (hx : ∀ i, x i ∈ Icc 0 1)
    (h : ∀ (n : ℕ) (k : Fin 2 → ℤ),
      ∃ i, x i ∉ Icc ((3 * k i + 1) / 3 ^ (n + 1) : ℝ) ((3 * k i + 2) / 3 ^ (n + 1))) :
    x ∈ carpet := by
  rw [carpet_eq_digitSet]
  refine mem_iInter.2 fun n => ?_
  induction n with
  | zero => exact Ternary.mem_step_zero.2 hx
  | succ n ih =>
    obtain ⟨w, hw, hxw⟩ := Ternary.mem_step.1 ih
    obtain ⟨d, hd⟩ := Ternary.exists_mem_cube_snoc hxw
    refine Ternary.mem_step.2 ⟨_, Fin.forall_fin_succ'.2 ⟨fun k => ?_, ?_⟩, hd⟩
    · simp_all
    · rw [Fin.snoc_last]
      refine Finset.mem_filter.2 ⟨Finset.mem_univ _, fun h1 => ?_⟩
      choose k hk using Ternary.exists_corner_eq w
      obtain ⟨i, hi⟩ := h n k
      have hdi := Ternary.mem_cube_init.1 hd i
      rw [Fin.init_snoc, Fin.snoc_last, h1, hk, Fin.val_one, Nat.cast_one, div_eq_mul_inv,
        Ternary.inv_three_pow_succ n] at hdi
      grind

/-- **Theorem** (`II:sierpinski1916`, p. 106; Sierpiński 1916). The carpet is a plane continuum
without interior points, and every plane continuum without interior points (every plane curve) is
homeomorphic to a subset of it. A continuum is a compact connected set. -/
theorem carpet_universal :
    (IsCompact carpet ∧ IsConnected carpet ∧ interior carpet = ∅) ∧
      ∀ K : Set (EuclideanSpace ℝ (Fin 2)), IsCompact K → IsConnected K → interior K = ∅ →
        ∃ f : K → carpet, IsEmbedding f := by
  have hD : (keptDigits : Set (Fin 2 → Fin 3)) = {d | ∀ i j, d i = 1 → d j = 1 → i = j} :=
    Set.ext mem_keptDigits
  refine ⟨⟨carpet_eq_digitSet ▸ Ternary.isCompact_digitSet _, ?_, interior_carpet⟩,
    fun K hK _ hK' => ?_⟩
  · rw [carpet_eq_digitSet, hD]
    exact Ternary.connectedDigits_atMostOne.isConnected_digitSet
  let h := PiLp.homeomorph 2 (fun _ : Fin 2 => ℝ)
  obtain ⟨φ, hφ, hmid⟩ := exists_orderIso_forall_exists_notMem_middle (hK.image h.continuous)
    (by rw [← h.image_interior, hK', image_empty])
  let Φ := (h.trans (Homeomorph.piOrderIso φ)).trans h.symm
  have hΦ : ∀ x : K, Φ x ∈ carpet := fun x => mem_carpet_of_forall_exists_notMem
    (hφ (h x) (mem_image_of_mem h x.2)) (hmid (h x) (mem_image_of_mem h x.2))
  exact ⟨fun x => ⟨Φ x, hΦ x⟩, (Φ.isEmbedding.comp .subtypeVal).codRestrict carpet hΦ⟩

end External.Sierpinski1916
