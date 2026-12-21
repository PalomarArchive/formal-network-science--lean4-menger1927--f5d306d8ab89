module

public import Menger1927.PartII.Tetrahedron.Coordinates

/-! # The tetrahedral curve as the paper constructs it: removing octahedra

The construction of pp. 107-108 removes from the tetrahedron the interior of the inscribed
octahedron, repeats this in each of the four remaining tetrahedra, and so on.

* `tetraPieceOctahedron w`: the octahedron inscribed in the tetrahedron `tetraPiece w`.
* `tetraRemoved w`: the interior of that octahedron relative to the tetrahedron `tetraPiece w`.
* `tetraStepPaper n`: the set that the construction leaves after `n` steps.
* `tetraPiece_diff_tetraRemoved`: removing the interior of the inscribed octahedron from a
  tetrahedron leaves its four corner tetrahedra.
-/

@[expose] public section

open Set Topology

local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)

namespace Menger1927

/-- The octahedron inscribed in the tetrahedron `tetraPiece w`: the image of `tetraOctahedron` under
the homothety that maps `tetrahedron` onto `tetraPiece w`. -/
noncomputable def tetraPieceOctahedron {n : ℕ} (w : Fin n → Fin 4) : Set ℝ³ :=
  (fun x => (2 ^ n : ℝ)⁻¹ • x + ∑ k : Fin n, (2 ^ ((k : ℕ) + 1) : ℝ)⁻¹ • tetraVertex (w k)) ''
    tetraOctahedron

/-- "Das Innere dieses eingeschriebenen Oktaeders" (p. 107), relative to the tetrahedron
`tetraPiece w` in which the octahedron is inscribed: the points of the tetrahedron near which every
point of the tetrahedron lies in the octahedron. -/
def tetraRemoved {n : ℕ} (w : Fin n → Fin 4) : Set ℝ³ :=
  {x | x ∈ tetraPiece w ∧ tetraPieceOctahedron w ∈ 𝓝[tetraPiece w] x}

/-- The set that the construction of pp. 107-108 leaves after `n` steps: the tetrahedron, from which
the step `n + 1` removes the interior of the octahedron inscribed in each tetrahedron of the
`n`-th step ("Wir tilgen nun aus einem solchen Tetraeder das Innere dieses eingeschriebenen
Oktaeders, wiederholen dieses Verfahren in jedem der vier übrigbleibenden Tetraeder und fahren so
ad infinitum fort"). The tetrahedra of the `n`-th step are the sets `tetraPiece w`, those that
remain by `tetraPiece_diff_tetraRemoved`. -/
noncomputable def tetraStepPaper : ℕ → Set ℝ³
  | 0 => tetrahedron
  | n + 1 => tetraStepPaper n \ ⋃ w : Fin n → Fin 4, tetraRemoved w

/-- The octahedron is the set of the points whose barycentric coordinates lie between `0` and
`1 / 2`. -/
theorem mem_tetraOctahedron_iff {x : ℝ³} :
    x ∈ tetraOctahedron ↔ ∀ i, 0 ≤ tetraCoord i x ∧ tetraCoord i x ≤ 1 / 2 := by
  refine ⟨fun hx i => ?_, fun h => mem_tetraOctahedron_of_le (fun i => (h i).1) fun i => (h i).2⟩
  have hconv : Convex ℝ {y : ℝ³ | 0 ≤ tetraCoord i y ∧ tetraCoord i y ≤ 1 / 2} := by
    rintro y ⟨hy, hy'⟩ z ⟨hz, hz'⟩ a b ha hb hab
    rw [mem_ofPred_eq, tetraCoord_combo i y z hab]
    refine ⟨by positivity, ?_⟩
    calc a * tetraCoord i y + b * tetraCoord i z ≤ a * (1 / 2) + b * (1 / 2) :=
          add_le_add (mul_le_mul_of_nonneg_left hy' ha) (mul_le_mul_of_nonneg_left hz' hb)
      _ = 1 / 2 := by rw [← add_mul, hab, one_mul]
  refine convexHull_min ?_ hconv hx
  rintro _ ⟨j, k, hjk, rfl⟩
  rw [mem_ofPred_eq, tetraCoord_midpoint, tetraCoord_vertex, tetraCoord_vertex]
  rcases eq_or_ne i j with rfl | hij
  · rw [ite_eq_left rfl, ite_eq_right hjk]
    norm_num
  · rw [ite_eq_right hij]
    split_ifs <;> norm_num

/-- The octahedron inscribed in the tetrahedron with address `w`, in barycentric coordinates. -/
theorem mem_tetraPieceOctahedron_iff {n : ℕ} {w : Fin n → Fin 4} {x : ℝ³} :
    x ∈ tetraPieceOctahedron w ↔ ∀ i, (tetraAddr w i : ℝ) ≤ 2 ^ n * tetraCoord i x ∧
      2 ^ n * tetraCoord i x ≤ tetraAddr w i + 1 / 2 := by
  constructor
  · rintro ⟨y, hy, rfl⟩ i
    simp only [tetraCoord_address]
    have h := mem_tetraOctahedron_iff.1 hy i
    constructor <;> linarith [h.1, h.2]
  · intro h
    set v := ∑ k : Fin n, (2 ^ ((k : ℕ) + 1) : ℝ)⁻¹ • tetraVertex (w k) with hv
    have hx : (2 ^ n : ℝ)⁻¹ • ((2 ^ n : ℝ) • (x - v)) + v = x := by
      rw [smul_smul, inv_mul_cancel₀ (by positivity), one_smul, sub_add_cancel]
    refine ⟨(2 ^ n : ℝ) • (x - v), mem_tetraOctahedron_iff.2 fun i => ?_, hx⟩
    have hi := tetraCoord_address w i ((2 ^ n : ℝ) • (x - v))
    rw [← hv, hx] at hi
    constructor <;> linarith [(h i).1, (h i).2]

/-- The interior of the inscribed octahedron relative to the tetrahedron, in barycentric
coordinates. A point of the tetrahedron with a coordinate that is `1 / 2` relative to the
tetrahedron is not in it: towards the vertex of that coordinate the coordinate grows. -/
theorem mem_tetraRemoved_iff {n : ℕ} {w : Fin n → Fin 4} {x : ℝ³} :
    x ∈ tetraRemoved w ↔
      x ∈ tetraPiece w ∧ ∀ i, 2 ^ n * tetraCoord i x < tetraAddr w i + 1 / 2 := by
  refine and_congr_right fun hx => ⟨fun hO i => ?_, fun h => ?_⟩
  · by_contra! hi
    -- The point `y t` of the segment from `x` to the vertex of the tetrahedron at the corner `i`.
    set c : ℝ³ := (2 ^ n : ℝ)⁻¹ • tetraVertex i +
      ∑ k : Fin n, (2 ^ ((k : ℕ) + 1) : ℝ)⁻¹ • tetraVertex (w k) with hc
    have hcoord : ∀ j, 2 ^ n * tetraCoord j c = (if j = i then 1 else 0) + tetraAddr w j :=
      fun j => by rw [hc, tetraCoord_address, tetraCoord_vertex]
    let y : ℝ → ℝ³ := fun t => (1 - t) • x + t • c
    have hy : ∀ t j, 2 ^ n * tetraCoord j (y t) =
        (1 - t) * (2 ^ n * tetraCoord j x) + t * ((if j = i then 1 else 0) + tetraAddr w j) := by
      intro t j
      rw [← hcoord, tetraCoord_combo j x c (sub_add_cancel 1 t)]
      ring
    have hcont : Continuous y := by fun_prop
    have hy0 : y 0 = x := by simp only [y, sub_zero, one_smul, zero_smul, add_zero]
    have htend : Filter.Tendsto y (𝓝[>] 0) (𝓝[tetraPiece w] x) := by
      refine tendsto_nhdsWithin_iff.2
        ⟨(hcont.tendsto' 0 x hy0).mono_left nhdsWithin_le_nhds, ?_⟩
      filter_upwards [Ioo_mem_nhdsGT (zero_lt_one' ℝ)] with t ht
      rw [mem_tetraPiece_iff] at hx ⊢
      intro j
      rw [hy]
      have h0 : (0 : ℝ) ≤ if j = i then 1 else 0 := by split_ifs <;> norm_num
      nlinarith [mul_le_mul_of_nonneg_left (hx j) (sub_nonneg.2 ht.2.le),
        mul_nonneg ht.1.le h0]
    obtain ⟨t, htO, ht⟩ := ((htend.eventually_mem hO).and
      (Ioo_mem_nhdsGT (zero_lt_one' ℝ))).exists
    have h1 := (mem_tetraPieceOctahedron_iff.1 htO i).2
    rw [hy, ite_eq_left rfl] at h1
    nlinarith [mul_le_mul_of_nonneg_left hi (sub_nonneg.2 ht.2.le), ht.1]
  · have hopen : IsOpen {y : ℝ³ | ∀ i, 2 ^ n * tetraCoord i y < tetraAddr w i + 1 / 2} := by
      simp only [ofPred_forall]
      exact isOpen_iInter_of_finite fun i =>
        isOpen_lt (continuous_const.mul (continuous_tetraCoord i)) continuous_const
    refine mem_nhdsWithin.2 ⟨_, hopen, h, fun y hy => ?_⟩
    exact mem_tetraPieceOctahedron_iff.2 fun i => ⟨mem_tetraPiece_iff.1 hy.2 i, (hy.1 i).le⟩

/-- A corner tetrahedron of the tetrahedron with address `w`, in barycentric coordinates. -/
theorem mem_tetraPiece_snoc_iff {n : ℕ} {w : Fin n → Fin 4} {i : Fin 4} {x : ℝ³} :
    x ∈ tetraPiece (Fin.snoc w i : Fin (n + 1) → Fin 4) ↔
      x ∈ tetraPiece w ∧ tetraAddr w i + 1 / 2 ≤ 2 ^ n * tetraCoord i x := by
  simp only [mem_tetraPiece_iff, tetraAddr_succ, Fin.snoc_castSucc, Fin.snoc_last, pow_succ]
  push_cast
  constructor
  · refine fun h => ⟨fun j => ?_, ?_⟩
    · have hj := h j
      have h0 : (0 : ℝ) ≤ if i = j then 1 else 0 := by split_ifs <;> norm_num
      linarith
    · have hi := h i
      rw [ite_eq_left rfl] at hi
      linarith
  · rintro ⟨h, hi⟩ j
    rcases eq_or_ne i j with rfl | hij
    · rw [ite_eq_left rfl]
      linarith
    · rw [ite_eq_right hij]
      linarith [h j]

/-- Removing from a tetrahedron the interior of its inscribed octahedron, relative to the
tetrahedron, leaves its four corner tetrahedra ("die vier übrigbleibenden Tetraeder", p. 108). -/
theorem tetraPiece_diff_tetraRemoved {n : ℕ} (w : Fin n → Fin 4) :
    tetraPiece w \ tetraRemoved w = ⋃ i, tetraPiece (Fin.snoc w i : Fin (n + 1) → Fin 4) := by
  ext x
  simp only [mem_sdiff, mem_tetraRemoved_iff, mem_iUnion, mem_tetraPiece_snoc_iff, not_and,
    not_forall, not_lt]
  constructor
  · rintro ⟨hx, h⟩
    obtain ⟨i, hi⟩ := h hx
    exact ⟨i, hx, hi⟩
  · rintro ⟨i, hx, hi⟩
    exact ⟨hx, fun _ => ⟨i, hi⟩⟩

/-- What is removed from one tetrahedron of a step meets no other tetrahedron of the step: a common
point of the two is a vertex of the first, and the interior of the octahedron contains no vertex. -/
theorem notMem_tetraRemoved_of_ne {n : ℕ} {w w' : Fin n → Fin 4} (hne : w ≠ w') {x : ℝ³}
    (hx : x ∈ tetraPiece w') : x ∉ tetraRemoved w := by
  intro h
  rw [mem_tetraRemoved_iff] at h
  obtain ⟨j, hj⟩ := exists_two_pow_mul_tetraCoord_eq hne
  have h1 := h.2 j
  rw [hj x h.1 hx j, ite_eq_left rfl] at h1
  linarith

end Menger1927
