module

public import ContinuumTheory.Curve.TernaryDigits
public import Menger1927.PartII.Defs
public import Mathlib.Analysis.Convex.Topology
public import Mathlib.Analysis.Normed.Module.Ball.Homeomorph
public import Mathlib.Topology.MetricSpace.Thickening

/-! # The squares removed to form the set `M` (p. 107)

Elementary geometry of the ternary squares, for the decomposition of the open unit square into the
points of `carpetM` and the closed squares removed to form it (`Menger1927.PartII.Carpet`).

* `box c e`: the closed rectangle `[c 0, e 0] × [c 1, e 1]`, and `isConnected_diff_box`: a convex
  set that reaches beyond the corners of a rectangle stays connected without it.
* `interior_cube_subset_openUnitSquare`: the interiors of the ternary squares lie in the open unit
  square.
* `innerSquare w`: the closed innermost ninth of the square with the address `w`, and
  `carpetRemovedSquares_pairwiseDisjoint`: the removed squares are pairwise disjoint.
* `exists_mem_ternaryCube`: a point of the open square outside the removed squares lies in a square
  of every step of the construction; `exists_mem_sUnion_dist_lt`: the removed squares are dense in
  the open square.
* `openUnitSquareHomeomorph`: the open unit square is homeomorphic to the plane.
-/

@[expose] public section

open Set Topology

local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)

namespace Menger1927.CarpetSquares

/-! ### Rectangles -/

/-- The closed rectangle `[c 0, e 0] × [c 1, e 1]`. -/
def box (c e : Fin 2 → ℝ) : Set ℝ² :=
  {x | ∀ i, c i ≤ x i ∧ x i ≤ e i}

theorem isCompact_box (c e : Fin 2 → ℝ) : IsCompact (box c e) := by
  have h : box c e = (EuclideanSpace.equiv (Fin 2) ℝ).toHomeomorph ⁻¹' Icc c e := by
    ext x
    exact ⟨fun h => ⟨fun i => (h i).1, fun i => (h i).2⟩, fun h i => ⟨h.1 i, h.2 i⟩⟩
  rw [h, Homeomorph.isCompact_preimage]
  exact isCompact_Icc

theorem isConnected_box {c e : Fin 2 → ℝ} (h : ∀ i, c i ≤ e i) : IsConnected (box c e) := by
  refine ⟨⟨WithLp.toLp 2 c, fun i => ⟨le_rfl, h i⟩⟩, Convex.isPreconnected ?_⟩
  intro x hx y hy a b ha hb hab i
  have hx' := hx i
  have hy' := hy i
  simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
  obtain rfl : b = 1 - a := by linarith
  constructor <;> nlinarith

/-- A convex set `U` that contains points beyond three of the corners of a rectangle stays connected
when the rectangle is removed: the rest is the union of the parts of `U` in four open half planes,
and in the order left, below, right, above each of them meets the next at one of these points. -/
theorem isConnected_diff_box {U : Set ℝ²} (hU : Convex ℝ U) {c e l u : Fin 2 → ℝ}
    (hl : ∀ i, l i < c i) (hu : ∀ i, e i < u i) (h₁ : !₂[l 0, l 1] ∈ U) (h₂ : !₂[u 0, l 1] ∈ U)
    (h₃ : !₂[u 0, u 1] ∈ U) : IsConnected (U \ box c e) := by
  have hlt : ∀ (i : Fin 2) (a : ℝ), Convex ℝ (U ∩ {x : ℝ² | x i < a}) := fun i a =>
    hU.inter (convex_halfSpace_lt (f := fun x : ℝ² => x i)
      ⟨fun _ _ => rfl, fun _ _ => rfl⟩ a)
  have hgt : ∀ (i : Fin 2) (a : ℝ), Convex ℝ (U ∩ {x : ℝ² | a < x i}) := fun i a =>
    hU.inter (convex_halfSpace_gt (f := fun x : ℝ² => x i)
      ⟨fun _ _ => rfl, fun _ _ => rfl⟩ a)
  have h : U \ box c e = ((U ∩ {x : ℝ² | x 0 < c 0} ∪ U ∩ {x : ℝ² | x 1 < c 1}) ∪
      U ∩ {x : ℝ² | e 0 < x 0}) ∪ U ∩ {x : ℝ² | e 1 < x 1} := by
    ext x
    simp only [box, mem_sdiff, mem_ofPred_eq, Fin.forall_fin_two, mem_union, mem_inter_iff]
    grind
  rw [h]
  refine ⟨⟨_, Or.inl (Or.inl (Or.inl ⟨h₁, hl 0⟩))⟩, ?_⟩
  have h₁₂ : IsPreconnected (U ∩ {x : ℝ² | x 0 < c 0} ∪ U ∩ {x : ℝ² | x 1 < c 1}) :=
    (hlt 0 _).isPreconnected.union' ⟨_, ⟨h₁, hl 0⟩, h₁, hl 1⟩ (hlt 1 _).isPreconnected
  have h₂₃ : IsPreconnected ((U ∩ {x : ℝ² | x 0 < c 0} ∪ U ∩ {x : ℝ² | x 1 < c 1}) ∪
      U ∩ {x : ℝ² | e 0 < x 0}) :=
    h₁₂.union' ⟨_, Or.inr ⟨h₂, hl 1⟩, h₂, hu 0⟩ (hgt 0 _).isPreconnected
  exact h₂₃.union' ⟨_, Or.inr ⟨h₃, hu 0⟩, h₃, hu 1⟩ (hgt 1 _).isPreconnected

theorem isConnected_compl_box (c e : Fin 2 → ℝ) : IsConnected (box c e)ᶜ := by
  rw [compl_eq_univ_sdiff]
  exact isConnected_diff_box convex_univ (l := fun i => c i - 1) (u := fun i => e i + 1)
    (fun i => by linarith) (fun i => by linarith) trivial trivial trivial

theorem convex_openUnitSquare : Convex ℝ openUnitSquare := by
  intro x hx y hy a b ha hb hab i
  have hx' := hx i
  have hy' := hy i
  simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
  obtain rfl : b = 1 - a := by linarith
  constructor
  · rcases ha.eq_or_lt with rfl | ha
    · linarith
    · nlinarith [mul_pos ha hx'.1, mul_nonneg hb hy'.1.le]
  · rcases ha.eq_or_lt with rfl | ha
    · linarith
    · nlinarith [mul_pos ha (sub_pos.2 hx'.2), mul_nonneg hb (sub_pos.2 hy'.2).le]

/-- The open unit square stays connected when a closed rectangle inside it is removed. -/
theorem isConnected_openUnitSquare_diff_box {c e : Fin 2 → ℝ} (hc : ∀ i, 0 < c i)
    (hce : ∀ i, c i ≤ e i) (he : ∀ i, e i < 1) : IsConnected (openUnitSquare \ box c e) := by
  have hc0 := hc 0
  have hc1 := hc 1
  have he0 := he 0
  have he1 := he 1
  have hce0 := hce 0
  have hce1 := hce 1
  refine isConnected_diff_box convex_openUnitSquare (l := fun i => c i / 2)
    (u := fun i => (e i + 1) / 2) (fun i => by linarith [hc i]) (fun i => by linarith [he i])
    ?_ ?_ ?_ <;>
  · refine Fin.forall_fin_two.2 ⟨?_, ?_⟩ <;> constructor <;>
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one] <;> linarith

theorem singleton_eq_box (x : ℝ²) : {x} = box x x := by
  ext y
  refine ⟨fun h i => by rw [mem_singleton_iff.1 h]; exact ⟨le_rfl, le_rfl⟩, fun h => ?_⟩
  ext i
  exact le_antisymm (h i).2 (h i).1

theorem dist_le_two_mul {x y : ℝ²} {δ : ℝ} (hδ : 0 ≤ δ) (h : ∀ i, |x i - y i| ≤ δ) :
    dist x y ≤ 2 * δ := by
  rw [EuclideanSpace.dist_eq, Fin.sum_univ_two, Real.dist_eq, Real.dist_eq]
  refine Real.sqrt_le_iff.2 ⟨by positivity, ?_⟩
  have h0 := pow_le_pow_left₀ (abs_nonneg _) (h 0) 2
  have h1 := pow_le_pow_left₀ (abs_nonneg _) (h 1) 2
  nlinarith

/-! ### The removed squares -/

/-- The interiors of the squares of the ternary subdivisions lie in the open unit square. -/
theorem interior_cube_subset_openUnitSquare {n : ℕ} (w : Fin n → Fin 2 → Fin 3) :
    interior (Ternary.cube w) ⊆ openUnitSquare := by
  have h : openUnitSquare = interior (Ternary.cube (Fin.elim0 : Fin 0 → Fin 2 → Fin 3)) := by
    simp [Ternary.interior_cube, Ternary.corner_zero, openUnitSquare]
  rw [h]
  refine interior_mono fun x hx i => ?_
  simpa [Ternary.corner_zero] using Ternary.mem_step_zero.1 (Ternary.step_antitone (D := univ)
    n.zero_le (Ternary.mem_step.2 ⟨w, fun _ => trivial, hx⟩)) i

/-- The closed innermost ninth of the square with the address `w`. -/
def innerSquare {n : ℕ} (w : Fin n → Fin 2 → Fin 3) : Set ℝ² :=
  ternaryCube (Fin.snoc (α := fun _ => Fin 2 → Fin 3) w (fun _ => 1))

theorem innerSquare_eq_box {n : ℕ} (w : Fin n → Fin 2 → Fin 3) :
    innerSquare w = box (fun i => ternaryCorner w i + (3 ^ (n + 1) : ℝ)⁻¹)
      (fun i => ternaryCorner w i + (3 ^ (n + 1) : ℝ)⁻¹ + (3 ^ (n + 1) : ℝ)⁻¹) := by
  ext x
  refine forall_congr' fun i => ?_
  rw [show ternaryCorner _ i = _ from Ternary.corner_init _ i, Fin.init_snoc, Fin.snoc_last,
    Fin.val_one, Nat.cast_one, one_mul]
  exact Iff.rfl

theorem innerSquare_subset_interior {n : ℕ} (w : Fin n → Fin 2 → Fin 3) :
    innerSquare w ⊆ interior (Ternary.cube w) := by
  rw [innerSquare_eq_box, Ternary.interior_cube, Ternary.inv_three_pow_succ n]
  intro x hx i
  have h : Ternary.corner w i + _ ≤ x i ∧ x i ≤ Ternary.corner w i + _ + _ := hx i
  have hp : (0 : ℝ) < (3 ^ (n + 1) : ℝ)⁻¹ := by positivity
  constructor <;> linarith

theorem innerSquare_subset_openUnitSquare {n : ℕ} (w : Fin n → Fin 2 → Fin 3) :
    innerSquare w ⊆ openUnitSquare :=
  (innerSquare_subset_interior w).trans (interior_cube_subset_openUnitSquare w)

theorem isCompact_innerSquare {n : ℕ} (w : Fin n → Fin 2 → Fin 3) : IsCompact (innerSquare w) := by
  rw [innerSquare_eq_box]
  exact isCompact_box _ _

theorem isConnected_innerSquare {n : ℕ} (w : Fin n → Fin 2 → Fin 3) :
    IsConnected (innerSquare w) := by
  rw [innerSquare_eq_box]
  exact isConnected_box fun i => le_add_of_nonneg_right (by positivity)

theorem isConnected_compl_innerSquare {n : ℕ} (w : Fin n → Fin 2 → Fin 3) :
    IsConnected (innerSquare w)ᶜ := by
  rw [innerSquare_eq_box]
  exact isConnected_compl_box _ _

theorem isConnected_openUnitSquare_diff_innerSquare {n : ℕ} (w : Fin n → Fin 2 → Fin 3) :
    IsConnected (openUnitSquare \ innerSquare w) := by
  have h := innerSquare_subset_openUnitSquare w
  rw [innerSquare_eq_box] at h ⊢
  have hle : ∀ i, ternaryCorner w i + (3 ^ (n + 1) : ℝ)⁻¹ ≤ _ + (3 ^ (n + 1) : ℝ)⁻¹ :=
    fun i => le_add_of_nonneg_right (by positivity)
  exact isConnected_openUnitSquare_diff_box
    (fun i => (@h (WithLp.toLp 2 _) (fun i => ⟨le_rfl, hle i⟩) i).1) hle
    fun i => (@h (WithLp.toLp 2 _) (fun i => ⟨hle i, le_rfl⟩) i).2

/-- Two points of a square of side `3⁻ⁿ` are at a distance of at most `2 / 3ⁿ`. -/
theorem dist_le_of_mem_ternaryCube {n : ℕ} {w : Fin n → Fin 2 → Fin 3} {x y : ℝ²}
    (hx : x ∈ ternaryCube w) (hy : y ∈ ternaryCube w) : dist x y ≤ 2 * (3 ^ n : ℝ)⁻¹ := by
  refine dist_le_two_mul (by positivity) fun i => abs_sub_le_iff.2 ?_
  have h₁ := hx i
  have h₂ := hy i
  constructor <;> linarith

theorem innerSquare_subset_ternaryCube {n : ℕ} (w : Fin n → Fin 2 → Fin 3) :
    innerSquare w ⊆ ternaryCube w :=
  (innerSquare_subset_interior w).trans interior_subset

/-- A square of a later step of the construction does not meet, in its interior, the innermost ninth
of a square of an earlier step. -/
theorem notMem_innerSquare_of_lt {n m : ℕ} (h : n < m) (w : Fin n → Fin 2 → Fin 3)
    {v : Fin m → Fin 2 → Fin 3} (hv : ∀ k, v k ∈ carpetDigits) {x : ℝ²}
    (hx : x ∈ interior (Ternary.cube v)) : x ∉ innerSquare w := by
  induction m with
  | zero => exact absurd h (Nat.not_lt_zero n)
  | succ m ih =>
    rcases Nat.lt_succ_iff_lt_or_eq.1 h with h' | rfl
    · exact ih h' (v := Fin.init v) (fun k => hv k.castSucc)
        (interior_mono (Ternary.cube_subset_cube_init v) hx)
    · refine disjoint_left.1 (Ternary.disjoint_interior_cube fun h => ?_) hx
      have hlast := hv (Fin.last n)
      rw [h, Fin.snoc_last] at hlast
      exact (Finset.mem_filter.1 hlast).2 rfl

/-- Two removed squares with a common point are equal. -/
theorem innerSquare_eq_of_mem {n m : ℕ} {w : Fin n → Fin 2 → Fin 3}
    {v : Fin m → Fin 2 → Fin 3} (hw : ∀ k, w k ∈ carpetDigits) (hv : ∀ k, v k ∈ carpetDigits)
    {x : ℝ²} (hxw : x ∈ innerSquare w) (hxv : x ∈ innerSquare v) :
    innerSquare w = innerSquare v := by
  rcases lt_trichotomy n m with h | rfl | h
  · exact absurd hxw (notMem_innerSquare_of_lt h w hv (innerSquare_subset_interior v hxv))
  · by_contra hne
    exact disjoint_left.1 (Ternary.disjoint_interior_cube fun h => hne (congrArg innerSquare h))
      (innerSquare_subset_interior w hxw) (innerSquare_subset_ternaryCube v hxv)
  · exact absurd hxv (notMem_innerSquare_of_lt h v hw (innerSquare_subset_interior w hxw))

theorem mem_carpetRemovedSquares {Q : Set ℝ²} : Q ∈ carpetRemovedSquares ↔
    ∃ (n : ℕ) (w : Fin n → Fin 2 → Fin 3), (∀ k, w k ∈ carpetDigits) ∧ Q = innerSquare w :=
  Iff.rfl

theorem countable_carpetRemovedSquares : carpetRemovedSquares.Countable := by
  refine (countable_range fun p : (n : ℕ) × (Fin n → Fin 2 → Fin 3) => innerSquare p.2).mono ?_
  rintro Q ⟨n, w, -, rfl⟩
  exact ⟨⟨n, w⟩, rfl⟩

/-- The removed squares are pairwise disjoint. -/
theorem carpetRemovedSquares_pairwiseDisjoint : carpetRemovedSquares.PairwiseDisjoint id := by
  rintro _ ⟨n, w, hw, rfl⟩ _ ⟨m, v, hv, rfl⟩ hne
  exact Set.disjoint_left.2 fun x hx hx' => hne (innerSquare_eq_of_mem hw hv hx hx')

/-- A point of the open unit square outside the removed squares lies in a square of every step of
the construction: of the nine subsquares of a square that contains it, it is not in the innermost
one, which is removed. -/
theorem exists_mem_ternaryCube {x : ℝ²} (hx : x ∈ carpetM) (n : ℕ) :
    ∃ w : Fin n → Fin 2 → Fin 3, (∀ k, w k ∈ carpetDigits) ∧ x ∈ ternaryCube w := by
  induction n with
  | zero =>
    refine ⟨Fin.elim0, fun k => k.elim0, fun i => ?_⟩
    have h := hx.1 i
    simp only [ternaryCorner, Finset.univ_eq_empty, Finset.sum_empty, pow_zero, inv_one, zero_add]
    exact ⟨h.1.le, h.2.le⟩
  | succ n ih =>
    obtain ⟨w, hw, hxw⟩ := ih
    obtain ⟨d, hd⟩ := Ternary.exists_mem_cube_snoc hxw
    refine ⟨Fin.snoc (α := fun _ => Fin 2 → Fin 3) w d, fun k => ?_, hd⟩
    induction k using Fin.lastCases with
    | last =>
      rw [Fin.snoc_last]
      refine Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_⟩
      rintro rfl
      exact hx.2 ⟨_, ⟨n, w, hw, rfl⟩, hd⟩
    | cast k =>
      simp_all

/-- There are removed squares near every point of the open unit square. -/
theorem exists_mem_sUnion_dist_lt {x : ℝ²} (hx : x ∈ openUnitSquare) {ε : ℝ} (hε : 0 < ε) :
    ∃ y ∈ ⋃₀ carpetRemovedSquares, dist y x < ε := by
  by_cases hxM : x ∈ ⋃₀ carpetRemovedSquares
  · exact ⟨x, hxM, by rwa [dist_self]⟩
  obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one (half_pos hε) (by norm_num : (3⁻¹ : ℝ) < 1)
  obtain ⟨w, hw, hxw⟩ := exists_mem_ternaryCube ⟨hx, hxM⟩ n
  obtain ⟨y, hy⟩ := (isConnected_innerSquare w).nonempty
  refine ⟨y, ⟨_, ⟨n, w, hw, rfl⟩, hy⟩, ?_⟩
  refine (dist_le_of_mem_ternaryCube (innerSquare_subset_ternaryCube w hy) hxw).trans_lt ?_
  rw [inv_pow] at hn
  linarith

/-! ### The open unit square and the plane -/

theorem isOpen_openUnitSquare : IsOpen openUnitSquare := by
  simp only [openUnitSquare, ofPred_forall]
  refine isOpen_iInter_of_finite fun i => ?_
  have h : Continuous fun x : ℝ² => x i := by fun_prop
  exact (isOpen_lt continuous_const h).inter (isOpen_lt h continuous_const)

/-- The open unit square is homeomorphic to the plane: it is the open ball with centre `(1/2, 1/2)`
and radius `1/2` of the supremum norm, and an open ball of a normed space is homeomorphic to the
space. -/
noncomputable def openUnitSquareHomeomorph : openUnitSquare ≃ₜ ℝ² :=
  let e := (EuclideanSpace.equiv (Fin 2) ℝ).toHomeomorph
  let b := OpenPartialHomeomorph.univBall (fun _ : Fin 2 => (1 / 2 : ℝ)) (1 / 2)
  have hb : ∀ x : ℝ², x ∈ openUnitSquare ↔ e x ∈ b.target := fun x => by
    rw [OpenPartialHomeomorph.univBall_target _ (by norm_num), ball_pi _ (by norm_num)]
    simp only [mem_univ_pi, Real.ball_eq_Ioo]
    refine forall_congr' fun i => ?_
    rw [sub_self, add_halves]
    exact Iff.rfl
  (e.subtype hb).trans (b.toHomeomorphSourceTarget.symm.trans
    ((Homeomorph.setCongr (OpenPartialHomeomorph.univBall_source _ _)).trans
      ((Homeomorph.Set.univ _).trans e.symm)))

end Menger1927.CarpetSquares
