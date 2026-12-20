module

public import ContinuumTheory
public import ContinuumTheory.TopologicalGraph.Union
public import Mathlib.Analysis.SpecialFunctions.Complex.Circle
public import Mathlib.Analysis.SpecialFunctions.Pow.Continuity

/-! # Menger's spiral (p. 99)

The curve of the first example of p. 99: the segment `[-1, 1]` of the real axis of `ℂ` together
with the logarithmic spiral `t ↦ exp((-1 + i) t)`, `t ≥ 0`, and its limit point `0`.

The point of parameter `t` of the spiral has modulus `exp(-t)`; it lies on the real axis exactly
when `t` is a multiple of `π`, at the points `± exp(-kπ)` of the segment.

* `Menger1927.isArc_spiral`: the spiral is an arc from `1` to `0`, the image of `[0, 1]` under
  `r ↦ r ^ (1 - i)`.
* `Menger1927.isRegularPoint_spiralCurve_of_ne_zero`: away from `0`, the curve agrees, outside a
  small disc about `0`, with the segment and an initial piece of the spiral, which form the space of
  an arc graph; so every point other than `0` is regular.
* `Menger1927.hasOrder_spiralCurve_zero`: the point `0` has order `2`. A disc about `0` of radius
  `exp(-2kπ)` meets the curve in an open set whose frontier lies in `{± exp(-2kπ)}`, and the two
  halves of the segment form a leg of two arcs at `0`.
* `Menger1927.isRegularCurve_spiralCurve`: the curve is a regular curve.
* `Menger1927.not_exists_isArc_inter_spiral_eq`: an arc of the curve ending in `0` and meeting the
  spiral only in `0` would lie, apart from `0`, on the segment; its real parts would fill the
  interval between `0` and its other end, which contains a point of the spiral.
-/

@[expose] public section

open Set Topology Real

namespace Menger1927

/-- The segment `[-1, 1]` of the real axis. -/
def spiralSegment : Set ℂ :=
  (↑) '' Icc (-1 : ℝ) 1

/-- The spiral `exp((-1 + i) t)`, `t ≥ 0`, with its limit point `0`: it starts at `1` and winds
around `0`. -/
noncomputable def spiral : Set ℂ :=
  insert 0 (range fun t : Ici (0 : ℝ) => Complex.exp ((-1 + Complex.I) * ((t : ℝ) : ℂ)))

/-- Menger's curve of p. 99, made of a segment and a spiral winding around its midpoint `0`. -/
noncomputable def spiralCurve : Set ℂ :=
  spiralSegment ∪ spiral

namespace Spiral

/-! ### Arcs given by maps of intervals -/

/-- The image of a nondegenerate interval under a map continuous and injective on it is an arc
between the images of the end points. -/
theorem isArc_image_Icc {X : Type*} [TopologicalSpace X] [T2Space X] {f : ℝ → X} {a b : ℝ}
    (hab : a < b) (hf : ContinuousOn f (Icc a b)) (hinj : InjOn f (Icc a b)) :
    IsArc (f '' Icc a b) (f a) (f b) := by
  have hmem : ∀ t : unitInterval, a + (t : ℝ) * (b - a) ∈ Icc a b := fun t => by
    have h0 := t.2.1
    have h1 := t.2.2
    constructor <;> nlinarith
  let γ : Path (f a) (f b) :=
    { toFun := fun t => f (a + (t : ℝ) * (b - a))
      continuous_toFun := hf.comp_continuous (by fun_prop) hmem
      source' := by simp
      target' := by simp }
  have hγ : Function.Injective γ := by
    intro s t hst
    have h := hinj (hmem s) (hmem t) hst
    have hba : b - a ≠ 0 := sub_ne_zero.mpr hab.ne'
    exact Subtype.ext (mul_right_cancel₀ hba (by linarith))
  have hrange : range γ = f '' Icc a b := by
    apply Subset.antisymm
    · rintro _ ⟨t, rfl⟩
      exact mem_image_of_mem f (hmem t)
    · rintro _ ⟨x, hx, rfl⟩
      refine ⟨⟨(x - a) / (b - a), div_nonneg (by linarith [hx.1]) (by linarith), ?_⟩, ?_⟩
      · rw [div_le_one (by linarith)]
        linarith [hx.2]
      · change f (a + (x - a) / (b - a) * (b - a)) = f x
        rw [div_mul_cancel₀ _ (by linarith : b - a ≠ 0)]
        congr 1
        ring
  rw [← hrange]
  exact γ.isArc_range hγ

/-- An arc is an ordinary curve. -/
theorem isOrdinaryCurve_of_isArc {X : Type*} [TopologicalSpace X] {A : Set X} {a b : X}
    (h : IsArc A a b) : IsOrdinaryCurve A :=
  ⟨1, fun _ => A, fun _ => a, fun _ => b, fun _ => h, (iUnion_const A).symm,
    fun i j hij => absurd (Subsingleton.elim i j) hij⟩

/-- The segment from `a` to `b` of the real axis is an arc. -/
theorem isArc_ofReal_Icc {a b : ℝ} (hab : a < b) :
    IsArc (((↑) : ℝ → ℂ) '' Icc a b) (a : ℂ) (b : ℂ) :=
  isArc_image_Icc hab Complex.continuous_ofReal.continuousOn Complex.ofReal_injective.injOn

theorem isArc_spiralSegment : IsArc spiralSegment (-1) 1 := by
  simpa [spiralSegment] using isArc_ofReal_Icc (a := -1) (b := 1) (by norm_num)

/-! ### The points of the spiral -/

/-- The point of parameter `t` of the spiral. -/
noncomputable def pt (t : ℝ) : ℂ :=
  Complex.exp ((-1 + Complex.I) * (t : ℂ))

theorem pt_re (t : ℝ) : (pt t).re = Real.exp (-t) * Real.cos t := by
  simp [pt, Complex.exp_re]

theorem pt_im (t : ℝ) : (pt t).im = Real.exp (-t) * Real.sin t := by
  simp [pt, Complex.exp_im]

theorem norm_pt (t : ℝ) : ‖pt t‖ = Real.exp (-t) := by
  simp [pt, Complex.norm_exp]

theorem continuous_pt : Continuous pt := by
  unfold pt
  fun_prop

theorem pt_injective : Function.Injective pt := fun s t h => by
  have h' := congrArg norm h
  rw [norm_pt, norm_pt] at h'
  exact neg_inj.mp (Real.exp_injective h')

theorem pt_zero : pt 0 = 1 := by
  simp [pt]

theorem mem_spiral_iff {z : ℂ} : z ∈ spiral ↔ z = 0 ∨ ∃ t, 0 ≤ t ∧ pt t = z := by
  simp only [spiral, mem_insert_iff, mem_range, Subtype.exists, mem_Ici, pt, exists_prop]

/-- The spiral meets the real axis at `exp(-2nπ)`. -/
theorem pt_nat_mul_two_pi (n : ℕ) : pt (n * (2 * π)) = (Real.exp (-(n * (2 * π))) : ℂ) := by
  have hs : Real.sin (n * (2 * π)) = 0 := Real.sin_eq_zero_iff.2 ⟨2 * n, by push_cast; ring⟩
  apply Complex.ext
  · rw [pt_re, Real.cos_nat_mul_two_pi, mul_one, Complex.ofReal_re]
  · rw [pt_im, hs, mul_zero, Complex.ofReal_im]

/-- The spiral meets the real axis at `-exp(-(2n + 1)π)`. -/
theorem pt_nat_mul_two_pi_add_pi (n : ℕ) :
    pt (n * (2 * π) + π) = -(Real.exp (-(n * (2 * π) + π)) : ℂ) := by
  have hs : Real.sin (n * (2 * π) + π) = 0 :=
    Real.sin_eq_zero_iff.2 ⟨2 * n + 1, by push_cast; ring⟩
  apply Complex.ext
  · rw [pt_re, Real.cos_add_pi, Real.cos_nat_mul_two_pi, Complex.neg_re, Complex.ofReal_re]
    ring
  · rw [pt_im, hs, mul_zero, Complex.neg_im, Complex.ofReal_im, neg_zero]

/-- The points `exp(-2nπ)` come arbitrarily close to `0`. -/
theorem exists_nat_exp_lt {ε : ℝ} (hε : 0 < ε) : ∃ n : ℕ, Real.exp (-(n * (2 * π))) < ε := by
  obtain ⟨n, hn⟩ := exists_nat_gt (-Real.log ε)
  refine ⟨n, ?_⟩
  have hn0 : (0 : ℝ) ≤ n := n.cast_nonneg
  calc Real.exp (-(n * (2 * π))) ≤ Real.exp (-n) :=
        Real.exp_le_exp.2 (by nlinarith [Real.two_le_pi])
    _ < Real.exp (Real.log ε) := Real.exp_lt_exp.2 (by linarith)
    _ = ε := Real.exp_log hε

/-! ### The spiral as an arc -/

/-- The spiral parametrized by the modulus: `r ↦ r ^ (1 - i)`. -/
noncomputable def rad (r : ℝ) : ℂ :=
  (r : ℂ) ^ (1 - Complex.I)

theorem continuous_rad : Continuous rad :=
  Complex.continuous_ofReal_cpow_const (by simp)

theorem rad_eq_pt {r : ℝ} (hr : 0 < r) : rad r = pt (-Real.log r) := by
  rw [rad, pt, Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.2 hr.ne'),
    ← Complex.ofReal_log hr.le]
  congr 1
  push_cast
  ring

theorem rad_zero : rad 0 = 0 := by
  have h : (1 - Complex.I) ≠ 0 := fun h => by
    simpa using congrArg Complex.re h
  rw [rad, Complex.ofReal_zero, Complex.zero_cpow h]

theorem rad_one : rad 1 = 1 := by
  rw [rad, Complex.ofReal_one, Complex.one_cpow]

theorem norm_rad {r : ℝ} (hr : 0 ≤ r) : ‖rad r‖ = r := by
  rcases hr.eq_or_lt with rfl | hr
  · rw [rad_zero, norm_zero]
  · rw [rad, Complex.norm_cpow_eq_rpow_re_of_pos hr]
    simp

theorem spiral_eq_image_rad : spiral = rad '' Icc 0 1 := by
  ext z
  rw [mem_spiral_iff]
  constructor
  · rintro (rfl | ⟨t, ht, rfl⟩)
    · exact ⟨0, ⟨le_rfl, zero_le_one⟩, rad_zero⟩
    · refine ⟨Real.exp (-t), ⟨(Real.exp_pos _).le, Real.exp_le_one_iff.2 (by linarith)⟩, ?_⟩
      rw [rad_eq_pt (Real.exp_pos _), Real.log_exp, neg_neg]
  · rintro ⟨r, ⟨hr0, hr1⟩, rfl⟩
    rcases hr0.eq_or_lt with rfl | hr0
    · exact Or.inl rad_zero
    · exact Or.inr ⟨-Real.log r, neg_nonneg.2 (Real.log_nonpos hr0.le hr1), (rad_eq_pt hr0).symm⟩

end Spiral

open Spiral

/-- The spiral is an arc from `1` to `0`. -/
theorem isArc_spiral : IsArc spiral 1 0 := by
  have h := isArc_image_Icc (f := rad) zero_lt_one continuous_rad.continuousOn
    fun r hr s hs hrs => by
      rw [← norm_rad hr.1, ← norm_rad hs.1, hrs]
  rw [rad_zero, rad_one] at h
  rw [spiral_eq_image_rad]
  exact h.symm

theorem spiralSegment_subset_spiralCurve : spiralSegment ⊆ spiralCurve :=
  subset_union_left

theorem spiral_subset_spiralCurve : spiral ⊆ spiralCurve :=
  subset_union_right

/-! ### The points other than `0` -/

namespace Spiral

/-- The segment meets an initial piece of the spiral in finitely many points, those of parameter a
multiple of `π`. -/
theorem finite_spiralSegment_inter (T : ℝ) : (spiralSegment ∩ pt '' Icc 0 T).Finite := by
  refine ((Set.finite_Icc (0 : ℤ) ⌊T / π⌋).image fun n : ℤ => pt (n * π)).subset ?_
  rintro z ⟨⟨y, -, rfl⟩, t, ⟨ht0, htT⟩, hzt⟩
  have him : (pt t).im = 0 := by
    rw [hzt, Complex.ofReal_im]
  rw [pt_im] at him
  have hsin : Real.sin t = 0 := (mul_eq_zero.1 him).resolve_left (Real.exp_pos _).ne'
  obtain ⟨n, rfl⟩ := Real.sin_eq_zero_iff.1 hsin
  refine ⟨n, ⟨?_, ?_⟩, hzt⟩
  · have : (0 : ℝ) ≤ n := by nlinarith [Real.pi_pos]
    exact_mod_cast this
  · rw [Int.le_floor, le_div_iff₀ Real.pi_pos]
    exact htT

/-- Some `T > 0` with `exp(-T) < ε`. -/
theorem exists_pos_exp_neg_lt {ε : ℝ} (hε : 0 < ε) : ∃ T > 0, Real.exp (-T) < ε := by
  refine ⟨|Real.log ε| + 1, by positivity, ?_⟩
  calc Real.exp (-(|Real.log ε| + 1)) < Real.exp (Real.log ε) :=
        Real.exp_lt_exp.2 (by linarith [neg_abs_le (Real.log ε)])
    _ = ε := Real.exp_log hε

end Spiral

/-- Every point of the curve other than `0` is regular. Outside the disc of radius `exp(-T)` about
`0`, the curve agrees with the segment together with the piece of the spiral of parameter in
`[0, T]`; these two arcs meet in finitely many points, so their union is the space of an arc graph,
all of whose points are regular. -/
theorem isRegularPoint_spiralCurve_of_ne_zero (x : spiralCurve) (hx : (x : ℂ) ≠ 0) :
    IsRegularPoint x := by
  obtain ⟨x, hxK⟩ := x
  have hxpos : 0 < ‖x‖ := norm_pos_iff.2 hx
  obtain ⟨T, hT0, hTx⟩ := exists_pos_exp_neg_lt hxpos
  have hP : IsArc (pt '' Icc 0 T) (pt 0) (pt T) :=
    isArc_image_Icc hT0 continuous_pt.continuousOn pt_injective.injOn
  have hfin := finite_spiralSegment_inter T
  obtain ⟨Γ₁, h₁, hV₁⟩ :=
    (isOrdinaryCurve_of_isArc isArc_spiralSegment).exists_arcGraph hfin inter_subset_left
  obtain ⟨Γ₂, h₂, hV₂⟩ := (isOrdinaryCurve_of_isArc hP).exists_arcGraph hfin inter_subset_right
  obtain ⟨Γ, hΓ, -⟩ := ArcGraph.exists_union Γ₁ Γ₂ (by
    rw [h₁, h₂]
    exact subset_inter hV₁ hV₂)
  rw [h₁, h₂] at hΓ
  set W : Set ℂ := {z | Real.exp (-T) < ‖z‖} with hWdef
  have hW : IsOpen W := isOpen_lt continuous_const continuous_norm
  have hxW : x ∈ W := hTx
  have hK : spiralCurve ∩ W = Γ.space ∩ W := by
    rw [hΓ]
    ext z
    simp only [spiralCurve, mem_inter_iff, mem_union, hWdef, mem_ofPred_eq]
    constructor
    · rintro ⟨hz | hz, hzW⟩
      · exact ⟨Or.inl hz, hzW⟩
      · refine ⟨Or.inr ?_, hzW⟩
        rcases mem_spiral_iff.1 hz with rfl | ⟨t, ht, rfl⟩
        · rw [norm_zero] at hzW
          exact absurd hzW (not_lt.2 (Real.exp_pos _).le)
        · rw [norm_pt] at hzW
          exact ⟨t, ⟨ht, by linarith [Real.exp_lt_exp.1 hzW]⟩, rfl⟩
    · rintro ⟨hz | ⟨t, ht, rfl⟩, hzW⟩
      · exact ⟨Or.inl hz, hzW⟩
      · exact ⟨Or.inr (mem_spiral_iff.2 (Or.inr ⟨t, ht.1, rfl⟩)), hzW⟩
  have hx' : x ∈ Γ.space := by
    have h : x ∈ spiralCurve ∩ W := ⟨hxK, hxW⟩
    rw [hK] at h
    exact h.1
  exact (isRegularPoint_iff_of_inter_eq hW hxW hK hxK hx').2 (Γ.isRegularPoint ⟨x, hx'⟩)

/-! ### The point `0` -/

/-- The points of the curve of modulus `exp(-2nπ)` are `± exp(-2nπ)`. -/
theorem Spiral.mem_pair_of_norm_eq {z : ℂ} (hz : z ∈ spiralCurve) (n : ℕ)
    (hnorm : ‖z‖ = Real.exp (-(n * (2 * π)))) :
    z ∈ ({(Real.exp (-(n * (2 * π))) : ℂ), -(Real.exp (-(n * (2 * π))) : ℂ)} : Set ℂ) := by
  set ρ := Real.exp (-(n * (2 * π))) with hρ
  rcases hz with ⟨y, -, rfl⟩ | hz
  · rw [Complex.norm_real, Real.norm_eq_abs] at hnorm
    rcases (abs_eq (Real.exp_pos _).le).1 hnorm with rfl | rfl
    · exact Or.inl rfl
    · exact Or.inr (Complex.ofReal_neg _)
  · rcases mem_spiral_iff.1 hz with rfl | ⟨t, -, rfl⟩
    · rw [norm_zero] at hnorm
      exact absurd hnorm (Real.exp_pos _).ne
    · rw [norm_pt] at hnorm
      have ht : t = n * (2 * π) := neg_inj.mp (Real.exp_injective hnorm)
      rw [ht, pt_nat_mul_two_pi]
      exact Or.inl rfl

/-- The point `0` is of order at most `2`: the disc of radius `exp(-2nπ)` about `0` meets the curve
in an open set whose frontier lies in `{± exp(-2nπ)}`. -/
theorem orderLE_spiralCurve_zero (h : (0 : ℂ) ∈ spiralCurve) :
    OrderLE (⟨0, h⟩ : spiralCurve) 2 := by
  intro U hU
  obtain ⟨u, hu, huU⟩ := (mem_nhds_subtype spiralCurve _ U).1 hU
  obtain ⟨ε, hε, hεu⟩ := Metric.mem_nhds_iff.1 hu
  obtain ⟨n, hn⟩ := exists_nat_exp_lt hε
  set ρ := Real.exp (-(n * (2 * π))) with hρdef
  have hρ : 0 < ρ := Real.exp_pos _
  refine ⟨Subtype.val ⁻¹' Metric.ball 0 ρ, Metric.isOpen_ball.preimage continuous_subtypeVal,
    Metric.mem_ball_self hρ, fun z hz => huU (hεu (Metric.ball_subset_ball hn.le hz)), ?_⟩
  have hfr : frontier (Subtype.val ⁻¹' Metric.ball (0 : ℂ) ρ : Set spiralCurve) ⊆
      Subtype.val ⁻¹' ({(ρ : ℂ), -(ρ : ℂ)} : Set ℂ) := by
    refine (continuous_subtypeVal.frontier_preimage_subset _).trans ?_
    rw [frontier_ball 0 hρ.ne']
    rintro ⟨z, hz⟩ hzs
    rw [mem_preimage, mem_sphere_iff_norm, sub_zero] at hzs
    exact Spiral.mem_pair_of_norm_eq hz n hzs
  calc (frontier (Subtype.val ⁻¹' Metric.ball (0 : ℂ) ρ : Set spiralCurve)).encard
      ≤ (Subtype.val ⁻¹' ({(ρ : ℂ), -(ρ : ℂ)} : Set ℂ) : Set spiralCurve).encard :=
        encard_le_encard hfr
    _ ≤ ({(ρ : ℂ), -(ρ : ℂ)} : Set ℂ).encard := by
        rw [← Subtype.val_injective.encard_image]
        exact encard_le_encard (image_preimage_subset _ _)
    _ ≤ 2 := by
        refine (encard_insert_le _ _).trans ?_
        rw [encard_singleton]
        rfl

/-- The two halves of the segment are two arcs ending in `0` and meeting only in `0`. -/
theorem isLeg_spiralSegment_halves :
    IsLeg (0 : ℂ) ![(↑) '' Icc (-1 : ℝ) 0, (↑) '' Icc (0 : ℝ) 1] := by
  have key : ((↑) '' Icc (-1 : ℝ) 0 : Set ℂ) ∩ (↑) '' Icc (0 : ℝ) 1 = {0} := by
    rw [← image_inter Complex.ofReal_injective,
      Icc_inter_Icc_eq_singleton (by norm_num) (by norm_num), image_singleton, Complex.ofReal_zero]
  refine ⟨fun i => ?_, fun i j hij => ?_⟩
  · fin_cases i
    · exact ⟨-1, by simpa using isArc_ofReal_Icc (a := -1) (b := 0) (by norm_num)⟩
    · exact ⟨1, by simpa using (isArc_ofReal_Icc (a := 0) (b := 1) (by norm_num)).symm⟩
  · fin_cases i <;> fin_cases j
    · exact absurd rfl hij
    · simpa using key
    · simpa [inter_comm] using key
    · exact absurd rfl hij

/-- The point `0` has order `2` in the curve: it has order at most `2`, and the two halves of the
segment are a leg of two arcs at `0`, which a point of order at most `1` does not have. -/
theorem hasOrder_spiralCurve_zero (h : (0 : ℂ) ∈ spiralCurve) :
    HasOrder (⟨0, h⟩ : spiralCurve) 2 := by
  refine ⟨orderLE_spiralCurve_zero h, fun m hm hord => ?_⟩
  have h1 : OrderLE (⟨0, h⟩ : spiralCurve) 1 := fun U hU => by
    obtain ⟨V, hV, h0V, hVU, hc⟩ := hord U hU
    exact ⟨V, hV, h0V, hVU, hc.trans (by exact_mod_cast (by omega : m ≤ 1))⟩
  apply h1.not_exists_leg
  obtain ⟨harc, hdisj⟩ := isLeg_spiralSegment_halves
  have hsub : ∀ i, (![(↑) '' Icc (-1 : ℝ) 0, (↑) '' Icc (0 : ℝ) 1] : Fin 2 → Set ℂ) i ⊆
      spiralCurve := by
    intro i
    refine Subset.trans ?_ spiralSegment_subset_spiralCurve
    fin_cases i
    · exact image_mono (Icc_subset_Icc le_rfl (by norm_num))
    · exact image_mono (Icc_subset_Icc (by norm_num) le_rfl)
  refine ⟨fun i => Subtype.val ⁻¹' ((![(↑) '' Icc (-1 : ℝ) 0, (↑) '' Icc (0 : ℝ) 1] :
    Fin 2 → Set ℂ) i), fun i => ?_, fun i j hij => ?_⟩
  · obtain ⟨q, hq⟩ := harc i
    exact ⟨_, hq.preimage_val (hsub i)⟩
  · change Subtype.val ⁻¹' _ ∩ Subtype.val ⁻¹' _ = _
    rw [← preimage_inter, hdisj hij]
    ext ⟨z, hz⟩
    simp [Subtype.ext_iff]

/-- Menger's curve of p. 99 is a regular curve. -/
theorem isRegularCurve_spiralCurve : IsRegularCurve spiralCurve := by
  have hS := isArc_spiralSegment
  have hA := isArc_spiral
  have : CompactSpace spiralCurve :=
    isCompact_iff_compactSpace.1 (hS.isCompact.union hA.isCompact)
  have : ConnectedSpace spiralCurve :=
    isConnected_iff_connectedSpace.1
      (IsConnected.union ⟨1, hS.right_mem, hA.left_mem⟩ hS.isConnected hA.isConnected)
  refine isRegularCurve_of_forall_isRegularPoint fun x => ?_
  by_cases hx : (x : ℂ) = 0
  · obtain ⟨x, hxK⟩ := x
    change x = 0 at hx
    subst hx
    exact (orderLE_spiralCurve_zero hxK).isRegularPoint
  · exact isRegularPoint_spiralCurve_of_ne_zero x hx

/-- No arc of the curve ending in `0` meets the spiral only in `0`. Such an arc lies, apart from
`0`, on the segment, so the real parts of its points fill the interval between `0` and the real part
of its other end, which contains a point `± exp(-kπ)` of the spiral; the point of the arc with that
real part is that point of the spiral. -/
theorem not_exists_isArc_inter_spiral_eq :
    ¬ ∃ A ⊆ spiralCurve, ∃ a : ℂ, IsArc A a 0 ∧ A ∩ spiral = {0} := by
  rintro ⟨A, hAK, a, hA, hAs⟩
  have hoff : ∀ z ∈ A, z ≠ 0 → z ∉ spiral := fun z hz hz0 hzs => hz0 (by
    have h : z ∈ A ∩ spiral := ⟨hz, hzs⟩
    rwa [hAs] at h)
  have hreal : ∀ z ∈ A, z ≠ 0 → (z.re : ℂ) = z := by
    intro z hz hz0
    rcases hAK hz with ⟨y, -, rfl⟩ | hzs
    · rw [Complex.ofReal_re]
    · exact absurd hzs (hoff z hz hz0)
  have ha0 : a ≠ 0 := hA.ne
  have haA := hA.left_mem
  have hI : IsPreconnected (Complex.re '' A) :=
    hA.isConnected.isPreconnected.image _ Complex.continuous_re.continuousOn
  have h0 : (0 : ℝ) ∈ Complex.re '' A := ⟨0, hA.right_mem, Complex.zero_re⟩
  have ha : a.re ∈ Complex.re '' A := ⟨a, haA, rfl⟩
  have hare : a.re ≠ 0 := fun h => ha0 (by rw [← hreal a haA ha0, h, Complex.ofReal_zero])
  -- A point `c ≠ 0` of the spiral on the real axis, between `0` and `a.re`.
  obtain ⟨c, hc0, hcI, hcs⟩ : ∃ c : ℝ, c ≠ 0 ∧ c ∈ Complex.re '' A ∧ (c : ℂ) ∈ spiral := by
    rcases hare.lt_or_gt with hneg | hpos
    · obtain ⟨n, hn⟩ := exists_nat_exp_lt (neg_pos.2 hneg)
      have hlt : Real.exp (-(n * (2 * π) + π)) < Real.exp (-(n * (2 * π))) :=
        Real.exp_lt_exp.2 (by linarith [Real.pi_pos])
      have hpos' := Real.exp_pos (-(n * (2 * π) + π))
      refine ⟨-Real.exp (-(n * (2 * π) + π)), by linarith, hI.Icc_subset ha h0
        ⟨by linarith, by linarith⟩, ?_⟩
      rw [mem_spiral_iff]
      refine Or.inr ⟨n * (2 * π) + π, by positivity, ?_⟩
      rw [pt_nat_mul_two_pi_add_pi, Complex.ofReal_neg]
    · obtain ⟨n, hn⟩ := exists_nat_exp_lt hpos
      have hpos' := Real.exp_pos (-(n * (2 * π)))
      refine ⟨Real.exp (-(n * (2 * π))), by linarith, hI.Icc_subset h0 ha
        ⟨by linarith, by linarith⟩, ?_⟩
      rw [mem_spiral_iff]
      exact Or.inr ⟨n * (2 * π), by positivity, pt_nat_mul_two_pi n⟩
  obtain ⟨z, hzA, hzc⟩ := hcI
  have hz0 : z ≠ 0 := by
    rintro rfl
    exact hc0 (by rw [← hzc, Complex.zero_re])
  exact hoff z hzA hz0 (by rw [← hreal z hzA hz0, hzc]; exact hcs)

end Menger1927
