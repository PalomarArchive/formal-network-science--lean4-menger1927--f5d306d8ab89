module

public import Menger1927.PartII.Defs

/-! # Barycentric coordinates and addresses for the tetrahedral curve

The tetrahedra of the steps of the construction of pp. 107-108 in the barycentric coordinates of
the first tetrahedron.

* `tetraCoord i x`: the barycentric coordinate of `x` at the vertex `tetraVertex i`;
  `mem_tetrahedron_iff`: the tetrahedron is the set of the points with nonnegative coordinates.
* `mem_tetraOctahedron_of_le`: a point of the tetrahedron with coordinates at most `1 / 2` lies in
  the inscribed octahedron.
* `tetraAddr w`: the least coordinates on the tetrahedron `tetraPiece w` of step `n`, multiplied by
  `2 ^ n`, which are natural numbers of sum `2 ^ n - 1`; `mem_tetraPiece_iff`: `x` lies in
  `tetraPiece w` if and only if its coordinates, multiplied by `2 ^ n`, are at least those numbers.
* `exists_two_pow_mul_tetraCoord_eq`: two tetrahedra of the same step have at most one common point,
  a vertex of each; `not_three_tetraPiece`: no point lies in three tetrahedra of the same step.
-/

@[expose] public section

open Set Topology
open scoped RealInnerProductSpace

local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)

namespace Menger1927

/-! ### Barycentric coordinates -/

/-- The inner products of the vertices of the tetrahedron. -/
theorem inner_tetraVertex (i j : Fin 4) :
    ⟪tetraVertex i, tetraVertex j⟫ = if i = j then 3 / 8 else -(1 / 8 : ℝ) := by
  have hc : (2 * √2)⁻¹ * (2 * √2)⁻¹ = (1 / 8 : ℝ) := by
    rw [← mul_inv, show 2 * √2 * (2 * √2) = 4 * (√2 * √2) by ring,
      Real.mul_self_sqrt (by norm_num)]
    norm_num
  simp only [tetraVertex, PiLp.inner_apply, Fin.sum_univ_three]
  generalize (2 * √2)⁻¹ = c at hc
  fin_cases i <;> fin_cases j <;> simp [-one_div, -mul_eq_mul_left_iff, -mul_eq_mul_right_iff] <;>
    first | linear_combination hc | linear_combination 3 * hc | linear_combination -hc

/-- The center of the tetrahedron is the origin. -/
theorem sum_tetraVertex : ∑ i, tetraVertex i = 0 := by
  ext k
  fin_cases k <;> simp [tetraVertex, Fin.sum_univ_four]

/-- The barycentric coordinate of the point `x` at the vertex `tetraVertex i`. -/
noncomputable def tetraCoord (i : Fin 4) (x : ℝ³) : ℝ :=
  1 / 4 + 2 * ⟪tetraVertex i, x⟫

theorem continuous_tetraCoord (i : Fin 4) : Continuous (tetraCoord i) := by
  unfold tetraCoord
  fun_prop

theorem tetraCoord_vertex (i j : Fin 4) :
    tetraCoord i (tetraVertex j) = if i = j then 1 else 0 := by
  rw [tetraCoord, inner_tetraVertex]
  split_ifs <;> norm_num

/-- The barycentric coordinates have sum `1`. -/
theorem sum_tetraCoord (x : ℝ³) : ∑ i, tetraCoord i x = 1 := by
  simp only [tetraCoord, Finset.sum_add_distrib, ← Finset.mul_sum, ← sum_inner, sum_tetraVertex,
    inner_zero_left, Finset.sum_const, Finset.card_univ, Fintype.card_fin]
  norm_num

/-- A point is the combination of the vertices with its barycentric coordinates as weights. -/
theorem sum_tetraCoord_smul (x : ℝ³) : ∑ i, tetraCoord i x • tetraVertex i = x := by
  have hc : (2 * √2)⁻¹ * (2 * √2)⁻¹ = (1 / 8 : ℝ) := by
    rw [← mul_inv, show 2 * √2 * (2 * √2) = 4 * (√2 * √2) by ring,
      Real.mul_self_sqrt (by norm_num)]
    norm_num
  simp only [tetraCoord, add_smul, Finset.sum_add_distrib, ← Finset.smul_sum, sum_tetraVertex,
    smul_zero, zero_add]
  ext k
  simp only [Fin.sum_univ_four, tetraVertex, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
    Matrix.cons_val, PiLp.inner_apply, Fin.sum_univ_three]
  generalize (2 * √2)⁻¹ = c at hc
  fin_cases k <;> simp
  · linear_combination (8 * x 0) * hc
  · linear_combination (8 * x 1) * hc
  · linear_combination (8 * x 2) * hc

/-- Points with the same barycentric coordinates are equal. -/
theorem eq_of_tetraCoord_eq {x y : ℝ³} (h : ∀ i, tetraCoord i x = tetraCoord i y) : x = y := by
  rw [← sum_tetraCoord_smul x, ← sum_tetraCoord_smul y]
  exact Finset.sum_congr rfl fun i _ => by rw [h i]

/-- Barycentric coordinates of an affine combination of two points. -/
theorem tetraCoord_combo (i : Fin 4) (x y : ℝ³) {a b : ℝ} (hab : a + b = 1) :
    tetraCoord i (a • x + b • y) = a * tetraCoord i x + b * tetraCoord i y := by
  simp only [tetraCoord, inner_add_right, real_inner_smul_right]
  linear_combination -(1 / 4 : ℝ) * hab

theorem tetraCoord_midpoint (i : Fin 4) (x y : ℝ³) :
    tetraCoord i (midpoint ℝ x y) = (tetraCoord i x + tetraCoord i y) / 2 := by
  rw [midpoint_eq_smul_add, smul_add, tetraCoord_combo i x y (by norm_num)]
  simp only [invOf_eq_inv]
  ring

/-- The tetrahedron is the set of the points with nonnegative barycentric coordinates. -/
theorem mem_tetrahedron_iff {x : ℝ³} : x ∈ tetrahedron ↔ ∀ i, 0 ≤ tetraCoord i x := by
  constructor
  · intro hx i
    have hconv : Convex ℝ {y : ℝ³ | 0 ≤ tetraCoord i y} := by
      intro y hy z hz a b ha hb hab
      simp only [mem_ofPred_eq] at hy hz ⊢
      rw [tetraCoord_combo i y z hab]
      positivity
    refine convexHull_min ?_ hconv hx
    rintro _ ⟨j, rfl⟩
    simp only [mem_ofPred_eq, tetraCoord_vertex]
    split_ifs <;> norm_num
  · intro hx
    rw [← sum_tetraCoord_smul x]
    exact (convex_convexHull ℝ _).sum_mem (fun i _ => hx i) (sum_tetraCoord x)
      fun i _ => subset_convexHull ℝ _ (mem_range_self i)

/-- A point of the tetrahedron all of whose barycentric coordinates are at most `1 / 2` lies in the
inscribed octahedron: it is a combination of the midpoints of the edges with nonnegative weights
that are written down. -/
theorem mem_tetraOctahedron_of_le {x : ℝ³} (h₀ : ∀ i, 0 ≤ tetraCoord i x)
    (h₁ : ∀ i, tetraCoord i x ≤ 1 / 2) : x ∈ tetraOctahedron := by
  have hsum := sum_tetraCoord x
  rw [Fin.sum_univ_four] at hsum
  have hx := sum_tetraCoord_smul x
  rw [Fin.sum_univ_four] at hx
  have a0 := h₀ 0; have a1 := h₀ 1; have a2 := h₀ 2; have a3 := h₀ 3
  have b0 := h₁ 0; have b1 := h₁ 1; have b2 := h₁ 2; have b3 := h₁ 3
  generalize tetraCoord 0 x = s0 at *
  generalize tetraCoord 1 x = s1 at *
  generalize tetraCoord 2 x = s2 at *
  generalize tetraCoord 3 x = s3 at *
  -- Six nonnegative weights of the midpoints, with the prescribed sums at the vertices.
  obtain ⟨p, hp0, hp1, hp⟩ : ∃ p, p ≤ s0 + s1 ∧ p ≤ s2 + s3 ∧ (p = s0 + s1 ∨ p = s2 + s3) := by
    rcases le_total (s0 + s1) (s2 + s3) with h | h
    exacts [⟨_, le_rfl, h, Or.inl rfl⟩, ⟨_, h, le_rfl, Or.inr rfl⟩]
  obtain ⟨q, hq0, hq1, hq⟩ : ∃ q, q ≤ s0 + s2 ∧ q ≤ s1 + s3 ∧ (q = s0 + s2 ∨ q = s1 + s3) := by
    rcases le_total (s0 + s2) (s1 + s3) with h | h
    exacts [⟨_, le_rfl, h, Or.inl rfl⟩, ⟨_, h, le_rfl, Or.inr rfl⟩]
  let w : Fin 6 → ℝ := ![s0 + s1 - p, s2 + s3 - p, s0 + s2 - q, s1 + s3 - q,
    s0 + s3 - 1 + p + q, s1 + s2 - 1 + p + q]
  let z : Fin 6 → ℝ³ := ![midpoint ℝ (tetraVertex 0) (tetraVertex 1),
    midpoint ℝ (tetraVertex 2) (tetraVertex 3), midpoint ℝ (tetraVertex 0) (tetraVertex 2),
    midpoint ℝ (tetraVertex 1) (tetraVertex 3), midpoint ℝ (tetraVertex 0) (tetraVertex 3),
    midpoint ℝ (tetraVertex 1) (tetraVertex 2)]
  have hw : ∀ i, 0 ≤ w i := by
    intro i
    fin_cases i <;> simp only [w, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Matrix.cons_val]
    · linarith
    · linarith
    · linarith
    · linarith
    · rcases hp with rfl | rfl <;> rcases hq with rfl | rfl <;> linarith
    · rcases hp with rfl | rfl <;> rcases hq with rfl | rfl <;> linarith
  have hw1 : ∑ i, w i = 1 := by
    simp only [w, Fin.sum_univ_six, Matrix.cons_val]
    linarith
  have hz : ∀ i, z i ∈ {y | ∃ i j, i ≠ j ∧ y = midpoint ℝ (tetraVertex i) (tetraVertex j)} := by
    intro i
    fin_cases i
    exacts [⟨0, 1, by decide, rfl⟩, ⟨2, 3, by decide, rfl⟩, ⟨0, 2, by decide, rfl⟩,
      ⟨1, 3, by decide, rfl⟩, ⟨0, 3, by decide, rfl⟩, ⟨1, 2, by decide, rfl⟩]
  have hxz : x = ∑ i, w i • z i := by
    simp only [w, z, Fin.sum_univ_six, Matrix.cons_val, midpoint_eq_smul_add, invOf_eq_inv]
    rw [← hx]
    have hs : s3 = 1 - s0 - s1 - s2 := by linarith
    subst hs
    module
  rw [hxz]
  exact (convex_convexHull ℝ _).sum_mem (fun i _ => hw i) hw1
    fun i _ => subset_convexHull ℝ _ (hz i)

/-! ### Addresses -/

/-- The least barycentric coordinates on the tetrahedron `tetraPiece w` of step `n`, multiplied by
`2 ^ n`: in binary, the digit of `tetraAddr w i` of weight `2 ^ (n - 1 - k)` is `1` exactly when
`w k = i`. -/
def tetraAddr : {n : ℕ} → (Fin n → Fin 4) → Fin 4 → ℕ
  | 0, _, _ => 0
  | n + 1, w, i =>
    2 * tetraAddr (fun k : Fin n => w k.castSucc) i + if w (Fin.last n) = i then 1 else 0

theorem tetraAddr_zero (w : Fin 0 → Fin 4) (i : Fin 4) : tetraAddr w i = 0 := rfl

theorem tetraAddr_succ {n : ℕ} (w : Fin (n + 1) → Fin 4) (i : Fin 4) :
    tetraAddr w i = 2 * tetraAddr (fun k : Fin n => w k.castSucc) i +
      if w (Fin.last n) = i then 1 else 0 := rfl

/-- `tetraAddr` as a sum over the letters of the address. -/
theorem tetraAddr_eq_sum {n : ℕ} (w : Fin n → Fin 4) (i : Fin 4) :
    (tetraAddr w i : ℝ) =
      2 ^ n * ∑ k : Fin n, (2 ^ ((k : ℕ) + 1) : ℝ)⁻¹ * if w k = i then 1 else 0 := by
  induction n with
  | zero => simp [tetraAddr_zero]
  | succ n ih =>
    rw [tetraAddr_succ, Fin.sum_univ_castSucc, Nat.cast_add, Nat.cast_mul, ih]
    simp only [Fin.val_castSucc, Fin.val_last, Nat.cast_ofNat, Nat.cast_ite, Nat.cast_one,
      Nat.cast_zero, mul_add]
    have h2 : (2 : ℝ) ^ (n + 1) ≠ 0 := by positivity
    rw [mul_inv_cancel_left₀ h2, pow_succ]
    ring

theorem sum_tetraAddr {n : ℕ} (w : Fin n → Fin 4) : ∑ i, tetraAddr w i + 1 = 2 ^ n := by
  induction n with
  | zero => simp [tetraAddr_zero]
  | succ n ih =>
    simp only [tetraAddr_succ, Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_ite_eq,
      Finset.mem_univ, ite_true]
    have := ih fun k : Fin n => w k.castSucc
    rw [pow_succ]
    omega

/-- An address is determined by `tetraAddr`: the parities give its last letter. -/
theorem tetraAddr_injective {n : ℕ} :
    Function.Injective (tetraAddr : (Fin n → Fin 4) → Fin 4 → ℕ) := by
  induction n with
  | zero => exact fun w w' _ => funext fun k => k.elim0
  | succ n ih =>
    intro w w' h
    have hlast : w (Fin.last n) = w' (Fin.last n) := by
      have h1 := congrFun h (w (Fin.last n))
      rw [tetraAddr_succ, tetraAddr_succ, ite_eq_left rfl] at h1
      by_contra hne
      rw [ite_eq_right (Ne.symm hne)] at h1
      omega
    have hinit : (fun k : Fin n => w k.castSucc) = fun k : Fin n => w' k.castSucc := by
      refine ih (funext fun i => ?_)
      have h1 := congrFun h i
      rw [tetraAddr_succ, tetraAddr_succ, hlast] at h1
      omega
    funext k
    refine Fin.lastCases hlast (fun k => congrFun hinit k) k

/-- The barycentric coordinates of the image of `y` in the tetrahedron with address `w`. -/
theorem tetraCoord_address {n : ℕ} (w : Fin n → Fin 4) (i : Fin 4) (y : ℝ³) :
    2 ^ n * tetraCoord i
        ((2 ^ n : ℝ)⁻¹ • y + ∑ k : Fin n, (2 ^ ((k : ℕ) + 1) : ℝ)⁻¹ • tetraVertex (w k)) =
      tetraCoord i y + tetraAddr w i := by
  have hgeom : ∑ k : Fin n, (2 ^ ((k : ℕ) + 1) : ℝ)⁻¹ = 1 - (2 ^ n : ℝ)⁻¹ := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Fin.sum_univ_castSucc]
      simp only [Fin.val_castSucc, Fin.val_last]
      rw [ih fun k => w k.castSucc, pow_succ, mul_inv]
      ring
  have h2 : (2 : ℝ) ^ n ≠ 0 := by positivity
  have hterm : ∀ k : Fin n, (2 ^ ((k : ℕ) + 1) : ℝ)⁻¹ * ⟪tetraVertex i, tetraVertex (w k)⟫ =
      1 / 2 * ((2 ^ ((k : ℕ) + 1) : ℝ)⁻¹ * if w k = i then 1 else 0) -
        1 / 8 * (2 ^ ((k : ℕ) + 1) : ℝ)⁻¹ := by
    intro k
    rw [inner_tetraVertex]
    rcases eq_or_ne (w k) i with h | h
    · rw [ite_eq_left h, ite_eq_left h.symm]; ring
    · rw [ite_eq_right h, ite_eq_right h.symm]; ring
  rw [tetraAddr_eq_sum, tetraCoord, tetraCoord, inner_add_right, real_inner_smul_right, inner_sum]
  simp only [real_inner_smul_right, hterm, Finset.sum_sub_distrib, ← Finset.mul_sum, hgeom]
  field_simp
  ring

/-- The tetrahedron with address `w` is given by lower bounds of the barycentric coordinates. -/
theorem mem_tetraPiece_iff {n : ℕ} {w : Fin n → Fin 4} {x : ℝ³} :
    x ∈ tetraPiece w ↔ ∀ i, (tetraAddr w i : ℝ) ≤ 2 ^ n * tetraCoord i x := by
  constructor
  · rintro ⟨y, hy, rfl⟩ i
    simp only [tetraCoord_address]
    linarith [mem_tetrahedron_iff.1 hy i]
  · intro h
    set v := ∑ k : Fin n, (2 ^ ((k : ℕ) + 1) : ℝ)⁻¹ • tetraVertex (w k) with hv
    have hx : (2 ^ n : ℝ)⁻¹ • ((2 ^ n : ℝ) • (x - v)) + v = x := by
      rw [smul_smul, inv_mul_cancel₀ (by positivity), one_smul, sub_add_cancel]
    refine ⟨(2 ^ n : ℝ) • (x - v), mem_tetrahedron_iff.2 fun i => ?_, hx⟩
    have hi := tetraCoord_address w i ((2 ^ n : ℝ) • (x - v))
    rw [← hv, hx] at hi
    linarith [h i]

/-! ### Common points of tetrahedra of the same step -/

/-- For two different tetrahedra of the same step there is a vertex of the first, at the corner `j`,
such that every common point of the two is that vertex: the coordinates of a common point are at
least the larger of the two lower bounds, which leaves no room beyond that vertex. -/
theorem exists_two_pow_mul_tetraCoord_eq {n : ℕ} {w w' : Fin n → Fin 4} (hne : w ≠ w') :
    ∃ j, ∀ x, x ∈ tetraPiece w → x ∈ tetraPiece w' →
      ∀ i, 2 ^ n * tetraCoord i x = tetraAddr w i + if i = j then 1 else 0 := by
  have hsum : ∀ u : Fin n → Fin 4, (∑ i, (tetraAddr u i : ℝ)) + 1 = 2 ^ n := fun u => by
    exact_mod_cast sum_tetraAddr u
  obtain ⟨j, hj⟩ : ∃ j, tetraAddr w j < tetraAddr w' j := by
    by_contra! hle
    refine hne (tetraAddr_injective (funext fun i => ?_))
    have heq := (Finset.sum_eq_sum_iff_of_le fun i _ => hle i).1
      (Nat.add_right_cancel ((sum_tetraAddr w').trans (sum_tetraAddr w).symm))
    exact (heq i (Finset.mem_univ i)).symm
  refine ⟨j, fun x hx hx' => ?_⟩
  rw [mem_tetraPiece_iff] at hx hx'
  have hjx : (tetraAddr w j : ℝ) + 1 ≤ 2 ^ n * tetraCoord j x :=
    le_trans (by exact_mod_cast hj) (hx' j)
  have hle : ∀ i ∈ Finset.univ, (tetraAddr w i : ℝ) + (if i = j then 1 else 0) ≤
      2 ^ n * tetraCoord i x := by
    intro i _
    split_ifs with h
    · rw [h]; exact hjx
    · rw [add_zero]; exact hx i
  have heq := (Finset.sum_eq_sum_iff_of_le hle).1 (by
    rw [Finset.sum_add_distrib, Finset.sum_ite_eq' Finset.univ j, ite_eq_left (Finset.mem_univ j),
      hsum, ← Finset.mul_sum, sum_tetraCoord, mul_one])
  exact fun i => (heq i (Finset.mem_univ i)).symm

/-- Two different tetrahedra of the same step have at most one common point. -/
theorem subsingleton_tetraPiece_inter {n : ℕ} {w w' : Fin n → Fin 4} (hne : w ≠ w') :
    (tetraPiece w ∩ tetraPiece w').Subsingleton := by
  obtain ⟨j, hj⟩ := exists_two_pow_mul_tetraCoord_eq hne
  rintro x ⟨hx, hx'⟩ y ⟨hy, hy'⟩
  refine eq_of_tetraCoord_eq fun i => ?_
  have h2 : (2 : ℝ) ^ n ≠ 0 := by positivity
  exact mul_left_cancel₀ h2 ((hj x hx hx' i).trans (hj y hy hy' i).symm)

/-- The combinatorial core of `not_three_tetraPiece`: three addresses with corners at the same point
have two equal corners. By parity, either the last letter of each address is its corner, and the
last letters can be dropped, or the three corners lie in the same set of two elements. -/
theorem exists_eq_of_tetraAddr_add {n : ℕ} (w₁ w₂ w₃ : Fin n → Fin 4) (j₁ j₂ j₃ : Fin 4)
    (h₂ : ∀ i, (tetraAddr w₁ i + if i = j₁ then 1 else 0) =
      tetraAddr w₂ i + if i = j₂ then 1 else 0)
    (h₃ : ∀ i, (tetraAddr w₁ i + if i = j₁ then 1 else 0) =
      tetraAddr w₃ i + if i = j₃ then 1 else 0) :
    j₁ = j₂ ∨ j₁ = j₃ ∨ j₂ = j₃ := by
  induction n with
  | zero =>
    have h := h₂ j₁
    simp only [tetraAddr_zero, ite_true] at h
    by_contra! hne
    rw [ite_eq_right hne.1] at h
    omega
  | succ n ih =>
    simp only [tetraAddr_succ] at h₂ h₃
    generalize hu₁ : tetraAddr (fun k : Fin n => w₁ k.castSucc) = u₁ at h₂ h₃
    generalize hu₂ : tetraAddr (fun k : Fin n => w₂ k.castSucc) = u₂ at h₂
    generalize hu₃ : tetraAddr (fun k : Fin n => w₃ k.castSucc) = u₃ at h₃
    generalize w₁ (Fin.last n) = a₁ at h₂ h₃
    generalize w₂ (Fin.last n) = a₂ at h₂
    generalize w₃ (Fin.last n) = a₃ at h₃
    by_cases h1 : a₁ = j₁
    · subst h1
      have h2 : a₂ = j₂ := by
        by_contra hne
        have := h₂ a₂
        rw [ite_eq_left rfl, ite_eq_right hne] at this
        split_ifs at this <;> omega
      have h3 : a₃ = j₃ := by
        by_contra hne
        have := h₃ a₃
        rw [ite_eq_left rfl, ite_eq_right hne] at this
        split_ifs at this <;> omega
      subst h2 h3
      refine ih (fun k => w₁ k.castSucc) (fun k => w₂ k.castSucc) (fun k => w₃ k.castSucc)
        (fun i => ?_) fun i => ?_
      · have := h₂ i
        rw [hu₁, hu₂]
        simp only [eq_comm (a := i)] at this ⊢
        split_ifs at this ⊢ <;> omega
      · have := h₃ i
        rw [hu₁, hu₃]
        simp only [eq_comm (a := i)] at this ⊢
        split_ifs at this ⊢ <;> omega
    · have h2 : j₂ = a₁ ∨ j₂ = j₁ := by
        by_contra! hne
        have h := h₂ j₂
        have h' := h₂ a₁
        have h'' := h₂ j₁
        rw [ite_eq_right hne.1.symm, ite_eq_right hne.2, ite_eq_left rfl] at h
        rw [ite_eq_left rfl, ite_eq_right h1, ite_eq_right hne.1.symm] at h'
        rw [ite_eq_right h1, ite_eq_left rfl, ite_eq_right hne.2.symm] at h''
        split_ifs at h h' h'' <;> omega
      have h3 : j₃ = a₁ ∨ j₃ = j₁ := by
        by_contra! hne
        have h' := h₃ a₁
        have h'' := h₃ j₁
        rw [ite_eq_left rfl, ite_eq_right h1, ite_eq_right hne.1.symm] at h'
        rw [ite_eq_right h1, ite_eq_left rfl, ite_eq_right hne.2.symm] at h''
        split_ifs at h' h'' <;> omega
      rcases h2 with h2 | h2
      · rcases h3 with h3 | h3
        · exact Or.inr (Or.inr (h2.trans h3.symm))
        · exact Or.inr (Or.inl h3.symm)
      · exact Or.inl h2.symm

/-- No point lies in three different tetrahedra of the same step. -/
theorem not_three_tetraPiece {n : ℕ} {w₁ w₂ w₃ : Fin n → Fin 4} (h₁₂ : w₁ ≠ w₂) (h₁₃ : w₁ ≠ w₃)
    (h₂₃ : w₂ ≠ w₃) {x : ℝ³} (h₁ : x ∈ tetraPiece w₁) (h₂ : x ∈ tetraPiece w₂)
    (h₃ : x ∈ tetraPiece w₃) : False := by
  obtain ⟨j₁, hj₁⟩ := exists_two_pow_mul_tetraCoord_eq h₁₂
  obtain ⟨j₂, hj₂⟩ := exists_two_pow_mul_tetraCoord_eq h₁₂.symm
  obtain ⟨j₃, hj₃⟩ := exists_two_pow_mul_tetraCoord_eq h₁₃.symm
  have e₁ := hj₁ x h₁ h₂
  have e₂ := hj₂ x h₂ h₁
  have e₃ := hj₃ x h₃ h₁
  have key : ∀ {u v : Fin n → Fin 4} {j k : Fin 4},
      (∀ i, 2 ^ n * tetraCoord i x = tetraAddr u i + if i = j then 1 else 0) →
      (∀ i, 2 ^ n * tetraCoord i x = tetraAddr v i + if i = k then 1 else 0) →
      ∀ i, (tetraAddr u i + if i = j then 1 else 0) = tetraAddr v i + if i = k then 1 else 0 := by
    intro u v j k hu hv i
    have h := (hu i).symm.trans (hv i)
    exact_mod_cast h
  have hinj : ∀ {u v : Fin n → Fin 4} {j : Fin 4},
      (∀ i, (tetraAddr u i + if i = j then 1 else 0) = tetraAddr v i + if i = j then 1 else 0) →
      u = v := fun h => tetraAddr_injective (funext fun i => Nat.add_right_cancel (h i))
  rcases exists_eq_of_tetraAddr_add w₁ w₂ w₃ j₁ j₂ j₃ (key e₁ e₂) (key e₁ e₃) with rfl | rfl | rfl
  · exact h₁₂ (hinj (key e₁ e₂))
  · exact h₁₃ (hinj (key e₁ e₃))
  · exact h₂₃ (hinj (key e₂ e₃))

end Menger1927
