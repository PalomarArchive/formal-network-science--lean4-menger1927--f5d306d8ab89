module

public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.Topology.UniformSpace.UniformApproximation
public import Mathlib.Topology.Order.ProjIcc
public import Mathlib.Tactic.IntervalCases

/-! # A function without strict crossings, for the counterexample to the remark of p. 115

The counterexample to the remark of p. 115 is built from a continuous function
`g : [0, 1] → [0, 1]`, with `g 0 = 0` and `g 1 = 1`, that crosses no value strictly: around each
point `x`, apart from the points `a / 3^m`, there are arbitrarily short intervals `[s, t]` with
`g s = g t`.

* `exists_crossing_function`: there is a continuous `g : ℝ → ℝ`, equal to `0` up to `0` and to `1`
  from `1` on, with `g x = 2/3 g (3x) - 1/3 g (3x - 1) + 2/3 g (3x - 2)`. On the thirds of `[0, 1]`
  its graph is made of three smaller copies of itself, which lead from `0` up to `2/3`, down to
  `1/3` and up to `1` (it is a function of the family of H. Okamoto, *A remark on continuous,
  nowhere differentiable functions*, Proc. Japan Acad. Ser. A 81 (2005), 47-50, with parameter
  `2/3`).
* `CrossingPair n s t`: the pairs `(1/6, 2/3)` and `(1/3, 5/6)`, and their images in the intervals
  `[a / 3^n, (a + 1) / 3^n]` of `[0, 1]`. They have length `1 / (2 · 3^n)`, no two of them have a
  point in common, and `g s = g t` is of the form `b / 3^(n + 1)`.
* `exists_crossingPair`: a point of `(0, 1)` not of the form `a / 3^m` lies between the points of
  pairs of arbitrarily high level `n`.
-/

@[expose] public section

open Set Filter Topology

namespace Menger1927.TypeExample

/-! ### The function -/

/-- One step of the construction: three smaller copies of the graph of `g`. -/
noncomputable def crossingStep (g : ℝ → ℝ) (x : ℝ) : ℝ :=
  2 / 3 * g (3 * x) - 1 / 3 * g (3 * x - 1) + 2 / 3 * g (3 * x - 2)

/-- The properties of the approximations of the function: continuous, `0` up to `0`, `1` from `1`
on, and with values in `[0, 1]`. -/
structure IsCrossingApprox (g : ℝ → ℝ) : Prop where
  continuous : Continuous g
  zero : ∀ x ≤ 0, g x = 0
  one : ∀ x, 1 ≤ x → g x = 1
  nonneg : ∀ x, 0 ≤ g x
  le_one : ∀ x, g x ≤ 1

theorem crossingStep_of_le {g : ℝ → ℝ} (hg : IsCrossingApprox g) {x : ℝ} (hx : x ≤ 1 / 3) :
    crossingStep g x = 2 / 3 * g (3 * x) := by
  rw [crossingStep, hg.zero (3 * x - 1) (by linarith), hg.zero (3 * x - 2) (by linarith)]
  ring

theorem crossingStep_of_mem {g : ℝ → ℝ} (hg : IsCrossingApprox g) {x : ℝ} (hx : 1 / 3 ≤ x)
    (hx' : x ≤ 2 / 3) : crossingStep g x = 2 / 3 - 1 / 3 * g (3 * x - 1) := by
  rw [crossingStep, hg.one (3 * x) (by linarith), hg.zero (3 * x - 2) (by linarith)]
  ring

theorem crossingStep_of_ge {g : ℝ → ℝ} (hg : IsCrossingApprox g) {x : ℝ} (hx : 2 / 3 ≤ x) :
    crossingStep g x = 1 / 3 + 2 / 3 * g (3 * x - 2) := by
  rw [crossingStep, hg.one (3 * x) (by linarith), hg.one (3 * x - 1) (by linarith)]
  ring

theorem IsCrossingApprox.step {g : ℝ → ℝ} (hg : IsCrossingApprox g) :
    IsCrossingApprox (crossingStep g) := by
  have hc := hg.continuous
  have hbounds : ∀ x, 0 ≤ crossingStep g x ∧ crossingStep g x ≤ 1 := by
    intro x
    rcases le_total x (1 / 3) with h | h
    · rw [crossingStep_of_le hg h]
      constructor <;> linarith [hg.nonneg (3 * x), hg.le_one (3 * x)]
    rcases le_total x (2 / 3) with h' | h'
    · rw [crossingStep_of_mem hg h h']
      constructor <;> linarith [hg.nonneg (3 * x - 1), hg.le_one (3 * x - 1)]
    · rw [crossingStep_of_ge hg h']
      constructor <;> linarith [hg.nonneg (3 * x - 2), hg.le_one (3 * x - 2)]
  refine ⟨?_, fun x hx => ?_, fun x hx => ?_, fun x => (hbounds x).1, fun x => (hbounds x).2⟩
  · unfold crossingStep
    fun_prop
  · rw [crossingStep_of_le hg (by linarith), hg.zero _ (by linarith), mul_zero]
  · rw [crossingStep_of_ge hg (by linarith), hg.one _ (by linarith)]
    norm_num

/-- One step brings two approximations closer by the factor `2/3`. -/
theorem abs_crossingStep_sub_le {g h : ℝ → ℝ} (hg : IsCrossingApprox g) (hh : IsCrossingApprox h)
    {c : ℝ} (hc : ∀ x, |g x - h x| ≤ c) (x : ℝ) :
    |crossingStep g x - crossingStep h x| ≤ 2 / 3 * c := by
  have hc0 : 0 ≤ c := (abs_nonneg _).trans (hc 0)
  rcases le_total x (1 / 3) with hx | hx
  · rw [crossingStep_of_le hg hx, crossingStep_of_le hh hx, ← mul_sub, abs_mul,
      abs_of_pos (by norm_num : (0 : ℝ) < 2 / 3)]
    exact mul_le_mul_of_nonneg_left (hc _) (by norm_num)
  rcases le_total x (2 / 3) with hx' | hx'
  · rw [crossingStep_of_mem hg hx hx', crossingStep_of_mem hh hx hx']
    have := abs_le.1 (hc (3 * x - 1))
    exact abs_le.2 ⟨by linarith, by linarith⟩
  · rw [crossingStep_of_ge hg hx', crossingStep_of_ge hh hx']
    have := abs_le.1 (hc (3 * x - 2))
    exact abs_le.2 ⟨by linarith, by linarith⟩

/-- There is a continuous function `g`, equal to `0` up to `0` and to `1` from `1` on, whose graph
over `[0, 1]` is made of three smaller copies of itself: the uniform limit of the iterates of
`crossingStep`. -/
theorem exists_crossing_function :
    ∃ g : ℝ → ℝ, IsCrossingApprox g ∧ ∀ x, g x = crossingStep g x := by
  let G : ℕ → ℝ → ℝ := fun n => crossingStep^[n] fun x => max 0 (min 1 x)
  have hG0 : IsCrossingApprox (G 0) := by
    refine ⟨by simp only [G, Function.iterate_zero, id]; fun_prop, fun x hx => ?_, fun x hx => ?_,
      fun x => le_max_left _ _, fun x => max_le zero_le_one (min_le_left _ _)⟩
    · exact max_eq_left ((min_le_right _ _).trans hx)
    · simp only [G, Function.iterate_zero, id, min_eq_left hx]
      norm_num
  have hGs : ∀ n, G (n + 1) = crossingStep (G n) := fun n => Function.iterate_succ_apply' _ _ _
  have hG : ∀ n, IsCrossingApprox (G n) := fun n => by
    induction n with
    | zero => exact hG0
    | succ n ih => exact hGs n ▸ ih.step
  have hdist : ∀ n x, |G n x - G (n + 1) x| ≤ 1 * (2 / 3) ^ n := by
    intro n
    induction n with
    | zero =>
      intro x
      have h₁ := (hG 0).nonneg x
      have h₂ := (hG 0).le_one x
      have h₃ := (hG 1).nonneg x
      have h₄ := (hG 1).le_one x
      rw [pow_zero, mul_one]
      exact abs_le.2 ⟨by linarith, by linarith⟩
    | succ n ih =>
      intro x
      rw [hGs n, hGs (n + 1)]
      refine (abs_crossingStep_sub_le (hG n) (hG (n + 1)) ih x).trans_eq ?_
      ring
  have hlim : ∀ x, ∃ y, Tendsto (fun n => G n x) atTop (𝓝 y) := fun x =>
    cauchySeq_tendsto_of_complete
      (cauchySeq_of_le_geometric (2 / 3) 1 (by norm_num) fun n => hdist n x)
  choose g hg using hlim
  have hunif : TendstoUniformly G g atTop := by
    rw [Metric.tendstoUniformly_iff]
    intro ε hε
    have h0 : Tendsto (fun n : ℕ => 1 * (2 / 3 : ℝ) ^ n / (1 - 2 / 3)) atTop (𝓝 0) := by
      have := ((tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ 2 / 3)
        (by norm_num)).const_mul 1).div_const (1 - 2 / 3 : ℝ)
      simpa using this
    filter_upwards [h0.eventually_lt_const hε] with n hn x
    rw [dist_comm]
    exact (dist_le_of_le_geometric_of_tendsto (2 / 3) 1 (by norm_num) (fun n => hdist n x)
      (hg x) n).trans_lt hn
  refine ⟨g, ⟨hunif.continuous (Frequently.of_forall fun n => (hG n).continuous), fun x hx => ?_,
    fun x hx => ?_, fun x => ?_, fun x => ?_⟩, fun x => ?_⟩
  · exact tendsto_nhds_unique (hg x) (by simp [(hG _).zero x hx])
  · exact tendsto_nhds_unique (hg x) (by simp [(hG _).one x hx])
  · exact ge_of_tendsto' (hg x) fun n => (hG n).nonneg x
  · exact le_of_tendsto' (hg x) fun n => (hG n).le_one x
  · refine tendsto_nhds_unique ((tendsto_add_atTop_iff_nat 1).2 (hg x)) ?_
    simp only [hGs, crossingStep]
    exact (((hg _).const_mul _).sub ((hg _).const_mul _)).add ((hg _).const_mul _)

/-! ### Values at the points `a / 3^m`, and small values -/

section Values

variable {g : ℝ → ℝ} (hg : IsCrossingApprox g) (hgs : ∀ x, g x = crossingStep g x)

include hg hgs

/-- The value of `g` at a point `a / 3^m` is of the form `b / 3^m`. -/
theorem exists_crossing_value (m : ℕ) (a : ℤ) : ∃ b : ℤ, g (a / 3 ^ m) = b / 3 ^ m := by
  induction m generalizing a with
  | zero =>
    rcases le_or_gt a 0 with ha | ha
    · exact ⟨0, by rw [hg.zero _ (by simpa using by exact_mod_cast ha)]; simp⟩
    · refine ⟨1, ?_⟩
      rw [hg.one _ (by simpa using by exact_mod_cast ha)]
      simp
  | succ m ih =>
    have h3 : (3 : ℝ) ^ m ≠ 0 := by positivity
    have e₁ : 3 * ((a : ℝ) / 3 ^ (m + 1)) = a / 3 ^ m := by
      rw [pow_succ]
      field_simp
    have e₂ : (a : ℝ) / 3 ^ m - 1 = ((a - 3 ^ m : ℤ) : ℝ) / 3 ^ m := by
      push_cast
      field_simp
    have e₃ : (a : ℝ) / 3 ^ m - 2 = ((a - 2 * 3 ^ m : ℤ) : ℝ) / 3 ^ m := by
      push_cast
      field_simp
    obtain ⟨b₁, hb₁⟩ := ih a
    obtain ⟨b₂, hb₂⟩ := ih (a - 3 ^ m)
    obtain ⟨b₃, hb₃⟩ := ih (a - 2 * 3 ^ m)
    refine ⟨2 * b₁ - b₂ + 2 * b₃, ?_⟩
    rw [hgs, crossingStep, e₁, e₂, e₃, hb₁, hb₂, hb₃, pow_succ]
    push_cast
    field_simp

theorem crossing_half : g (1 / 2) = 1 / 2 := by
  have h := hgs (1 / 2)
  rw [crossingStep_of_mem hg (by norm_num) (by norm_num)] at h
  norm_num at h
  linarith

/-- Values below `1/3 (2/3)^k` are taken below `(1/3)^k` only. -/
theorem lt_of_crossing_lt (k : ℕ) : ∀ x, g x < 1 / 3 * (2 / 3) ^ k → x < (1 / 3) ^ k := by
  induction k with
  | zero =>
    intro x hx
    by_contra hcon
    rw [hg.one x (by simpa using hcon)] at hx
    norm_num at hx
  | succ k ih =>
    intro x hx
    have hp : (2 / 3 : ℝ) ^ k ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
    have hx3 : g x < 1 / 3 := by
      refine hx.trans_le ?_
      rw [pow_succ]
      linarith
    have hlt : x < 1 / 3 := by
      by_contra hcon
      rw [hgs] at hx3
      rcases le_total x (2 / 3) with h | h
      · rw [crossingStep_of_mem hg (not_lt.1 hcon) h] at hx3
        linarith [hg.le_one (3 * x - 1)]
      · rw [crossingStep_of_ge hg h] at hx3
        linarith [hg.nonneg (3 * x - 2)]
    rw [hgs, crossingStep_of_le hg hlt.le, pow_succ] at hx
    have := ih (3 * x) (by linarith)
    rw [pow_succ]
    linarith

end Values

/-! ### The pairs -/

/-- The pairs of level `n`: `(1/6, 2/3)` and `(1/3, 5/6)` for `n = 0`, and the images of the pairs
of level `n` under the similarities of `[0, 1]` onto its thirds for `n + 1`. -/
inductive CrossingPair : ℕ → ℝ → ℝ → Prop
  | left : CrossingPair 0 (1 / 6) (2 / 3)
  | right : CrossingPair 0 (1 / 3) (5 / 6)
  | step {n : ℕ} {s t : ℝ} (i : ℕ) (hi : i < 3) (h : CrossingPair n s t) :
      CrossingPair (n + 1) ((s + i) / 3) ((t + i) / 3)

namespace CrossingPair

variable {n m : ℕ} {s t s' t' : ℝ}

theorem mem_Ioo (h : CrossingPair n s t) : s ∈ Ioo 0 1 ∧ t ∈ Ioo 0 1 := by
  induction h with
  | left => constructor <;> constructor <;> norm_num
  | right => constructor <;> constructor <;> norm_num
  | step i hi _ ih =>
    have hi' : (i : ℝ) ≤ 2 := by exact_mod_cast (by omega : i ≤ 2)
    have h0 : (0 : ℝ) ≤ i := Nat.cast_nonneg i
    obtain ⟨⟨h₁, h₂⟩, h₃, h₄⟩ := ih
    refine ⟨⟨?_, ?_⟩, ?_, ?_⟩ <;> linarith

theorem sub_eq (h : CrossingPair n s t) : t - s = 1 / 2 * (1 / 3) ^ n := by
  induction h with
  | left => norm_num
  | right => norm_num
  | step i hi _ ih =>
    rw [pow_succ]
    linarith

theorem lt (h : CrossingPair n s t) : s < t := by
  have := h.sub_eq
  have h3 : (0 : ℝ) < 1 / 2 * (1 / 3) ^ n := by positivity
  linarith

theorem ne_half (h : CrossingPair n s t) : s ≠ 1 / 2 ∧ t ≠ 1 / 2 := by
  induction h with
  | left => norm_num
  | right => norm_num
  | @step n s t i hi h ih =>
    obtain ⟨⟨h₁, h₂⟩, h₃, h₄⟩ := h.mem_Ioo
    constructor
    · intro he
      interval_cases i <;> push_cast at he
      · linarith
      · exact ih.1 (by linarith)
      · linarith
    · intro he
      interval_cases i <;> push_cast at he
      · linarith
      · exact ih.2 (by linarith)
      · linarith

/-- Two points of `(0, 1)` with the same image under two of the similarities onto the thirds are
equal, and so are the similarities. -/
theorem _root_.Menger1927.TypeExample.eq_of_third_eq {x y : ℝ} (hx : x ∈ Ioo (0 : ℝ) 1)
    (hy : y ∈ Ioo (0 : ℝ) 1) {i j : ℕ} (h : (x + i) / 3 = (y + j) / 3) : i = j ∧ x = y := by
  have h' : x + i = y + j := by linarith
  have h₁ : (i : ℝ) < j + 1 := by linarith [hx.1, hy.2]
  have h₂ : (j : ℝ) < i + 1 := by linarith [hx.2, hy.1]
  have h₃ : i < j + 1 := by exact_mod_cast h₁
  have h₄ : j < i + 1 := by exact_mod_cast h₂
  obtain rfl : i = j := by omega
  exact ⟨rfl, by linarith⟩

/-- A point `1/6`, `1/3`, `2/3` or `5/6` is not a point of a pair of positive level. -/
theorem _root_.Menger1927.TypeExample.third_ne {x : ℝ} (hx : x ∈ Ioo (0 : ℝ) 1) (hx2 : x ≠ 1 / 2)
    {i : ℕ} (hi : i < 3) :
    (x + i) / 3 ≠ 1 / 6 ∧ (x + i) / 3 ≠ 1 / 3 ∧ (x + i) / 3 ≠ 2 / 3 ∧ (x + i) / 3 ≠ 5 / 6 := by
  obtain ⟨h₁, h₂⟩ := hx
  refine ⟨fun h => ?_, fun h => ?_, fun h => ?_, fun h => ?_⟩ <;>
    interval_cases i <;> push_cast at h <;> first | linarith | exact hx2 (by linarith)

/-- No two of the pairs have a point in common. -/
theorem unique (h : CrossingPair n s t) (h' : CrossingPair m s' t') :
    (s = s' → t = t') ∧ (t = t' → s = s') ∧ s ≠ t' ∧ t ≠ s' := by
  induction h generalizing m s' t' with
  | left =>
    cases h' with
    | left => norm_num
    | right => norm_num
    | step i hi h' =>
      have h₁ := third_ne h'.mem_Ioo.1 h'.ne_half.1 hi
      have h₂ := third_ne h'.mem_Ioo.2 h'.ne_half.2 hi
      exact ⟨fun h => absurd h.symm h₁.1, fun h => absurd h.symm h₂.2.2.1, h₂.1.symm,
        h₁.2.2.1.symm⟩
  | right =>
    cases h' with
    | left => norm_num
    | right => norm_num
    | step i hi h' =>
      have h₁ := third_ne h'.mem_Ioo.1 h'.ne_half.1 hi
      have h₂ := third_ne h'.mem_Ioo.2 h'.ne_half.2 hi
      exact ⟨fun h => absurd h.symm h₁.2.1, fun h => absurd h.symm h₂.2.2.2, h₂.2.1.symm,
        h₁.2.2.2.symm⟩
  | step i hi h ih =>
    cases h' with
    | left =>
      have h₁ := third_ne h.mem_Ioo.1 h.ne_half.1 hi
      have h₂ := third_ne h.mem_Ioo.2 h.ne_half.2 hi
      exact ⟨fun h => absurd h h₁.1, fun h => absurd h h₂.2.2.1, h₁.2.2.1, h₂.1⟩
    | right =>
      have h₁ := third_ne h.mem_Ioo.1 h.ne_half.1 hi
      have h₂ := third_ne h.mem_Ioo.2 h.ne_half.2 hi
      exact ⟨fun h => absurd h h₁.2.1, fun h => absurd h h₂.2.2.2, h₁.2.2.2, h₂.2.1⟩
    | step j hj h' =>
      have key := ih h'
      refine ⟨fun he => ?_, fun he => ?_, fun he => ?_, fun he => ?_⟩
      · obtain ⟨rfl, he'⟩ := eq_of_third_eq h.mem_Ioo.1 h'.mem_Ioo.1 he
        rw [key.1 he']
      · obtain ⟨rfl, he'⟩ := eq_of_third_eq h.mem_Ioo.2 h'.mem_Ioo.2 he
        rw [key.2.1 he']
      · exact key.2.2.1 (eq_of_third_eq h.mem_Ioo.1 h'.mem_Ioo.2 he).2
      · exact key.2.2.2 (eq_of_third_eq h.mem_Ioo.2 h'.mem_Ioo.1 he).2

theorem finite_level (n : ℕ) : {p : ℝ × ℝ | CrossingPair n p.1 p.2}.Finite := by
  induction n with
  | zero =>
    refine (toFinite {((1 / 6 : ℝ), (2 / 3 : ℝ)), ((1 / 3 : ℝ), (5 / 6 : ℝ))}).subset ?_
    rintro ⟨s, t⟩ h
    cases h with
    | left => exact Or.inl rfl
    | right => exact Or.inr rfl
  | succ n ih =>
    refine ((finite_lt_nat 3).biUnion fun i _ =>
      ih.image fun p : ℝ × ℝ => ((p.1 + i) / 3, (p.2 + i) / 3)).subset ?_
    rintro ⟨s, t⟩ h
    cases h with
    | @step _ s t i hi h => exact mem_biUnion (x := i) hi ⟨(s, t), h, rfl⟩

/-- The two points of a pair of level `n` have the same value, of the form `b / 3^(n + 1)`. -/
theorem value {g : ℝ → ℝ} (hg : IsCrossingApprox g) (hgs : ∀ x, g x = crossingStep g x)
    (h : CrossingPair n s t) : g s = g t ∧ ∃ b : ℤ, g s = b / 3 ^ (n + 1) := by
  have hhalf := crossing_half hg hgs
  induction h with
  | left =>
    have h₁ : g (1 / 6) = 1 / 3 := by
      rw [hgs, crossingStep_of_le hg (by norm_num)]
      norm_num
      rw [hhalf]
      norm_num
    have h₂ : g (2 / 3) = 1 / 3 := by
      rw [hgs, crossingStep_of_ge hg le_rfl, hg.zero _ (by norm_num)]
      norm_num
    exact ⟨h₁.trans h₂.symm, 1, by rw [h₁]; norm_num⟩
  | right =>
    have h₁ : g (1 / 3) = 2 / 3 := by
      rw [hgs, crossingStep_of_le hg le_rfl, hg.one _ (by norm_num)]
      norm_num
    have h₂ : g (5 / 6) = 2 / 3 := by
      rw [hgs, crossingStep_of_ge hg (by norm_num)]
      norm_num
      rw [hhalf]
      norm_num
    exact ⟨h₁.trans h₂.symm, 2, by rw [h₁]; norm_num⟩
  | @step n s t i hi h ih =>
    obtain ⟨⟨h₁, h₂⟩, h₃, h₄⟩ := h.mem_Ioo
    obtain ⟨heq, b, hb⟩ := ih
    have e₀ : ∀ x : ℝ, 0 < x → x < 1 → g ((x + (0 : ℕ)) / 3) = 2 / 3 * g x := fun x hx0 hx1 => by
      rw [hgs, crossingStep_of_le hg (by push_cast; linarith)]
      push_cast
      ring_nf
    have e₁ : ∀ x : ℝ, 0 < x → x < 1 → g ((x + (1 : ℕ)) / 3) = 2 / 3 - 1 / 3 * g x :=
      fun x hx0 hx1 => by
        rw [hgs, crossingStep_of_mem hg (by push_cast; linarith) (by push_cast; linarith)]
        push_cast
        ring_nf
    have e₂ : ∀ x : ℝ, 0 < x → x < 1 → g ((x + (2 : ℕ)) / 3) = 1 / 3 + 2 / 3 * g x :=
      fun x hx0 hx1 => by
        rw [hgs, crossingStep_of_ge hg (by push_cast; linarith)]
        push_cast
        ring_nf
    have h3 : (3 : ℝ) ^ (n + 1) ≠ 0 := by positivity
    interval_cases i
    · rw [e₀ s h₁ h₂, e₀ t h₃ h₄, ← heq, hb]
      refine ⟨rfl, 2 * b, ?_⟩
      rw [pow_succ _ (n + 1)]
      push_cast
      field_simp
    · rw [e₁ s h₁ h₂, e₁ t h₃ h₄, ← heq, hb]
      refine ⟨rfl, 2 * 3 ^ (n + 1) - b, ?_⟩
      rw [pow_succ _ (n + 1)]
      push_cast
      field_simp
    · rw [e₂ s h₁ h₂, e₂ t h₃ h₄, ← heq, hb]
      refine ⟨rfl, 3 ^ (n + 1) + 2 * b, ?_⟩
      rw [pow_succ _ (n + 1)]
      push_cast
      field_simp

end CrossingPair

/-- A point of `(0, 1)` lies between the points of a pair: it is brought into `(1/6, 5/6)` by the
similarities that enlarge the first or the last third of `[0, 1]`. -/
theorem exists_crossingPair_zero (k : ℕ) : ∀ x ∈ Ioo (0 : ℝ) 1, 1 / 6 < 3 ^ k * x →
    1 / 6 < 3 ^ k * (1 - x) → ∃ m s t, CrossingPair m s t ∧ s < x ∧ x < t := by
  induction k with
  | zero =>
    rintro x - h₁ h₂
    rw [pow_zero, one_mul] at h₁ h₂
    rcases lt_or_ge x (2 / 3) with h | h
    · exact ⟨0, _, _, .left, h₁, h⟩
    · exact ⟨0, _, _, .right, by linarith, by linarith⟩
  | succ k ih =>
    rintro x ⟨hx0, hx1⟩ h₁ h₂
    rw [pow_succ] at h₁ h₂
    have h1k : (1 : ℝ) ≤ 3 ^ k := one_le_pow₀ (by norm_num)
    by_cases hlow : x ≤ 1 / 6
    · obtain ⟨m, s, t, h, hs, ht⟩ := ih (3 * x) ⟨by linarith, by linarith⟩ (by linarith)
        (by nlinarith)
      exact ⟨m + 1, _, _, h.step 0 (by norm_num), by push_cast; linarith, by push_cast; linarith⟩
    by_cases hhigh : 5 / 6 ≤ x
    · obtain ⟨m, s, t, h, hs, ht⟩ := ih (3 * x - 2) ⟨by linarith, by linarith⟩ (by nlinarith)
        (by linarith)
      exact ⟨m + 1, _, _, h.step 2 (by norm_num), by push_cast; linarith, by push_cast; linarith⟩
    rcases lt_or_ge x (2 / 3) with h | h
    · exact ⟨0, _, _, .left, not_le.1 hlow, h⟩
    · exact ⟨0, _, _, .right, by linarith, not_le.1 hhigh⟩

/-- A point of `(0, 1)` that is not of the form `a / 3^m` lies between the points of pairs of
arbitrarily high level. -/
theorem exists_crossingPair (n : ℕ) : ∀ x ∈ Ioo (0 : ℝ) 1, (∀ (m : ℕ) (a : ℤ), x ≠ a / 3 ^ m) →
    ∃ m ≥ n, ∃ s t, CrossingPair m s t ∧ s < x ∧ x < t := by
  induction n with
  | zero =>
    intro x hx _
    obtain ⟨k, hk⟩ := pow_unbounded_of_one_lt (max (1 / (6 * x)) (1 / (6 * (1 - x))))
      (by norm_num : (1 : ℝ) < 3)
    have hx' : 0 < 1 - x := by linarith [hx.2]
    have h₁ := (div_lt_iff₀ (by linarith [hx.1] : 0 < 6 * x)).1 ((le_max_left _ _).trans_lt hk)
    have h₂ := (div_lt_iff₀ (by linarith : 0 < 6 * (1 - x))).1 ((le_max_right _ _).trans_lt hk)
    obtain ⟨m, s, t, h⟩ := exists_crossingPair_zero k x hx (by linarith) (by linarith)
    exact ⟨m, Nat.zero_le m, s, t, h⟩
  | succ n ih =>
    intro x hx hx3
    have h13 : x ≠ 1 / 3 := by simpa using hx3 1 1
    have h23 : x ≠ 2 / 3 := by simpa using hx3 1 2
    obtain ⟨i, hi, hix⟩ : ∃ i : ℕ, i < 3 ∧ 3 * x - i ∈ Ioo (0 : ℝ) 1 := by
      obtain ⟨hx0, hx1⟩ := hx
      rcases lt_or_gt_of_ne h13 with h | h
      · exact ⟨0, by norm_num, by push_cast; constructor <;> linarith⟩
      rcases lt_or_gt_of_ne h23 with h' | h'
      · exact ⟨1, by norm_num, by push_cast; constructor <;> linarith⟩
      · exact ⟨2, by norm_num, by push_cast; constructor <;> linarith⟩
    obtain ⟨m, hm, s, t, h, hs, ht⟩ := ih (3 * x - i) hix fun m a ha => by
      refine hx3 (m + 1) (a + i * 3 ^ m) ?_
      have h3 : (3 : ℝ) ^ m ≠ 0 := by positivity
      rw [pow_succ]
      push_cast
      rw [sub_eq_iff_eq_add] at ha
      field_simp at ha ⊢
      linarith
    exact ⟨m + 1, by omega, _, _, h.step i hi, by linarith, by linarith⟩

end Menger1927.TypeExample
