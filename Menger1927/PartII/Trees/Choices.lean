module

public import Menger1927.PartII.Defs
public import Mathlib.LinearAlgebra.AffineSpace.FiniteDimensional

/-! # Part II (pp. 108-109): the choices that make the trees `B_n`

The paper takes a countable dense subset `T` of a segment `S`, a set `T'` on a parallel segment that
contains none of its accumulation points, orders the lines `g_k` that join a point of `T` and a
point of `T'` in a sequence, and determines successively, for `k = 1, 2, …`, a segment `S_k` on
`g_k` and a triangle `D_k` small enough for the conditions 1) to 3) of p. 109 ("Dabei soll `D_k` so
klein bestimmt werden, dass …"). The paper does not say why small enough triangles exist; this
module does.

* `exists_isMSet`: for all sets `T` and `T'` as in the paper, the segments `S_k` and the triangles
  `D_k` can be determined successively, inside a set `D` whose interior contains the inner points
  of `S`, and with diameters below a given bound.
* `exists_dense_subset_openSegment` and `exists_parallel_set`: sets `T` and `T'` exist, for every
  `n = 3, 4, …, ω`.
* `exists_isTreeSystem_of_ne`: the sets `m_n(S_w, D_w)` can be determined step by step.

The points of the plane are written `a + s (b - a) + h (c - a)`, for the segment `S = [a, b]` and a
point `c` of the parallel line. The triangle `D_k` at the point `t` of `T` is, in the coordinates
`(s, h)`, a `treeSector`: the points below a height `x` between the lines that join `t` to the
points at a distance `δ` before and behind `t'_k` on the parallel line. That `T'` contains none of
its accumulation points is what allows a `δ > 0` for which the sectors at the same point `t` meet
only in `t`; for these sectors, the height `x` is taken small enough to avoid the triangles `D_m`,
`m < k`, at other points of `T`.
-/

@[expose] public section

open Set Topology Filter

local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)

namespace Menger1927

/-! ### Successive choices -/

/-- Successive choices: if for every `k` and every earlier choice there is a value related to it,
and the relation at `k` depends only on the values chosen before `k`, there is a sequence of values
each of which is related to the earlier ones. -/
theorem exists_seq_of_forall_exists {α : Type*} [Inhabited α] {R : ℕ → (ℕ → α) → α → Prop}
    (h : ∀ k f, ∃ x, R k f x)
    (hloc : ∀ k f g x, (∀ m < k, f m = g m) → R k f x → R k g x) :
    ∃ f : ℕ → α, ∀ k, R k f (f k) := by
  classical
  choose G hG using h
  let F : (k : ℕ) → ((m : ℕ) → m < k → α) → α :=
    fun k ih => G k fun m => if hm : m < k then ih m hm else default
  let f : ℕ → α := fun k => Nat.lt_wfRel.wf.fix F k
  have hf : ∀ k, f k = G k fun m => if m < k then f m else default := by
    intro k
    have h1 : f k = F k fun m _ => f m := Nat.lt_wfRel.wf.fix_eq F k
    rw [h1]
    simp only [F, dite_eq_ite]
  refine ⟨f, fun k => ?_⟩
  have h2 := hG k fun m => if m < k then f m else default
  rw [← hf k] at h2
  exact hloc k _ _ _ (fun m hm => ite_eq_left hm) h2

/-! ### Sectors in the coordinate plane -/

/-- The triangle with the vertex `(q, 0)` whose other vertices are at height `x`, on the lines from
`(q, 0)` to `(σ - δ, 1)` and `(σ + δ, 1)`. -/
def treeSector (q σ δ x : ℝ) : Set (ℝ × ℝ) :=
  {p | 0 ≤ p.2 ∧ p.2 ≤ x ∧ |p.1 - (q + p.2 * (σ - q))| ≤ p.2 * δ}

theorem isClosed_treeSector (q σ δ x : ℝ) : IsClosed (treeSector q σ δ x) := by
  have h1 : IsClosed {p : ℝ × ℝ | 0 ≤ p.2} := isClosed_le continuous_const continuous_snd
  have h2 : IsClosed {p : ℝ × ℝ | p.2 ≤ x} := isClosed_le continuous_snd continuous_const
  have h3 : IsClosed {p : ℝ × ℝ | |p.1 - (q + p.2 * (σ - q))| ≤ p.2 * δ} :=
    isClosed_le (by fun_prop) (by fun_prop)
  exact h1.inter (h2.inter h3)

/-- The point of height `0` of a sector is its vertex. -/
theorem eq_of_mem_treeSector {q σ δ x : ℝ} {p : ℝ × ℝ} (hp : p ∈ treeSector q σ δ x)
    (h0 : p.2 = 0) : p = (q, 0) := by
  have h1 := hp.2.2
  rw [h0, zero_mul, zero_mul, add_zero, abs_nonpos_iff, sub_eq_zero] at h1
  exact Prod.ext h1 h0

theorem vertex_mem_treeSector {q σ δ x : ℝ} (hx : 0 ≤ x) : (q, 0) ∈ treeSector q σ δ x := by
  refine ⟨le_rfl, hx, ?_⟩
  simp only [zero_mul, add_zero, sub_self, abs_zero, le_refl]

theorem convex_treeSector (q σ δ x : ℝ) : Convex ℝ (treeSector q σ δ x) := by
  rintro ⟨s, h⟩ ⟨h0, h1, h2⟩ ⟨s', h'⟩ ⟨h0', h1', h2'⟩ a b ha hb hab
  simp only [abs_le] at h0 h1 h2 h0' h1' h2'
  obtain rfl : b = 1 - a := by linarith
  simp only [treeSector, mem_ofPred_eq, Prod.smul_mk, Prod.mk_add_mk, smul_eq_mul, abs_le]
  refine ⟨?_, ?_, ?_, ?_⟩
  · positivity
  · nlinarith [mul_le_mul_of_nonneg_left h1 ha, mul_le_mul_of_nonneg_left h1' hb]
  · nlinarith [mul_le_mul_of_nonneg_left h2.1 ha, mul_le_mul_of_nonneg_left h2'.1 hb]
  · nlinarith [mul_le_mul_of_nonneg_left h2.2 ha, mul_le_mul_of_nonneg_left h2'.2 hb]

/-- A sector is the convex hull of its three vertices. -/
theorem treeSector_eq_convexHull {q σ δ x : ℝ} (hδ : 0 < δ) (hx : 0 < x) :
    treeSector q σ δ x = convexHull ℝ
      {(q, 0), (q + x * (σ - q - δ), x), (q + x * (σ - q + δ), x)} := by
  refine Subset.antisymm ?_ (convexHull_min ?_ (convex_treeSector q σ δ x))
  · rintro ⟨s, h⟩ ⟨h0, h1, h2⟩
    simp only [abs_le] at h0 h1 h2
    set m := s - (q + h * (σ - q)) with hm
    have hxδ : 0 < x * δ := mul_pos hx hδ
    have key := (convex_convexHull ℝ
      ({(q, 0), (q + x * (σ - q - δ), x), (q + x * (σ - q + δ), x)} : Set (ℝ × ℝ))).sum_mem
      (t := Finset.univ) (w := ![1 - h / x, (h * δ - m) / (2 * (x * δ)),
        (h * δ + m) / (2 * (x * δ))])
      (z := ![(q, 0), (q + x * (σ - q - δ), x), (q + x * (σ - q + δ), x)]) ?_ ?_ ?_
    · rw [Fin.sum_univ_three] at key
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Prod.smul_mk,
        Prod.mk_add_mk, smul_eq_mul] at key
      convert key using 1
      refine Prod.ext ?_ ?_
      · simp only
        field_simp
        rw [hm]
        ring
      · simp only
        field_simp
        ring
    · intro i _
      fin_cases i
      · simp only [Fin.zero_eta, Matrix.cons_val_zero, sub_nonneg]
        exact (div_le_one hx).mpr h1
      · simp only [Fin.mk_one, Matrix.cons_val_one, Matrix.cons_val_zero]
        exact div_nonneg (by linarith) (by positivity)
      · simp only [Fin.reduceFinMk, Matrix.cons_val]
        exact div_nonneg (by linarith) (by positivity)
    · rw [Fin.sum_univ_three]
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
      field_simp
      ring
    · intro i _
      refine subset_convexHull ℝ _ ?_
      fin_cases i <;> simp
  · rintro p (rfl | rfl | rfl)
    · exact vertex_mem_treeSector hx.le
    · refine ⟨hx.le, le_rfl, ?_⟩
      have : q + x * (σ - q - δ) - (q + x * (σ - q)) = -(x * δ) := by ring
      simp only [this, abs_neg, abs_of_pos (mul_pos hx hδ), le_refl]
    · refine ⟨hx.le, le_rfl, ?_⟩
      have : q + x * (σ - q + δ) - (q + x * (σ - q)) = x * δ := by ring
      simp only [this, abs_of_pos (mul_pos hx hδ), le_refl]

/-- The vertices of a sector are not on a line. -/
theorem affineIndependent_treeSector {q σ δ x : ℝ} (hδ : 0 < δ) (hx : 0 < x) :
    AffineIndependent ℝ
      ![((q, 0) : ℝ × ℝ), (q + x * (σ - q - δ), x), (q + x * (σ - q + δ), x)] := by
  rw [affineIndependent_iff_not_collinear_set, collinear_iff_of_mem (mem_insert _ _)]
  rintro ⟨⟨v₁, v₂⟩, hv⟩
  obtain ⟨r, hr⟩ := hv (q + x * (σ - q - δ), x) (by simp)
  obtain ⟨r', hr'⟩ := hv (q + x * (σ - q + δ), x) (by simp)
  simp only [vadd_eq_add, Prod.smul_mk, Prod.mk_add_mk, smul_eq_mul, Prod.mk.injEq,
    add_zero] at hr hr'
  have hv₂ : v₂ ≠ 0 := by
    rintro rfl
    rw [mul_zero] at hr
    exact hx.ne' hr.2
  have hrr : r = r' := mul_right_cancel₀ hv₂ (hr.2.symm.trans hr'.2)
  subst hrr
  have : x * δ = 0 := by linarith [hr.1, hr'.1]
  exact (mul_pos hx hδ).ne' this

/-- Sectors of small height are small. -/
theorem exists_treeSector_subset {q σ δ : ℝ} {N : Set (ℝ × ℝ)} (hN : N ∈ 𝓝 ((q, 0) : ℝ × ℝ)) :
    ∃ x > 0, treeSector q σ δ x ⊆ N := by
  obtain ⟨r, hr, hrN⟩ := Metric.mem_nhds_iff.mp hN
  set M := |σ - q| + |δ| + 1 with hM
  have hM1 : 1 ≤ M := by
    have := abs_nonneg (σ - q)
    have := abs_nonneg δ
    linarith
  have hM0 : 0 < M := by linarith
  refine ⟨r / (2 * M), by positivity, ?_⟩
  rintro ⟨s, h⟩ ⟨h0, h1, h2⟩
  simp only at h0 h1 h2
  refine hrN ?_
  have h3 : h * M ≤ r / 2 := by
    calc h * M ≤ r / (2 * M) * M := mul_le_mul_of_nonneg_right h1 hM0.le
      _ = r / 2 := by field_simp
  have h4 : |s - q| ≤ h * M := by
    calc |s - q| = |(s - (q + h * (σ - q))) + h * (σ - q)| := by ring_nf
      _ ≤ |s - (q + h * (σ - q))| + |h * (σ - q)| := abs_add_le _ _
      _ ≤ h * |δ| + h * |σ - q| := by
        rw [abs_mul, abs_of_nonneg h0]
        exact add_le_add (h2.trans (mul_le_mul_of_nonneg_left (le_abs_self δ) h0)) le_rfl
      _ ≤ h * M := by rw [hM]; nlinarith
  rw [Metric.mem_ball, Prod.dist_eq, max_lt_iff, Real.dist_eq, Real.dist_eq, sub_zero,
    abs_of_nonneg h0]
  constructor
  · linarith
  · nlinarith

/-! ### Coordinates in the plane -/

/-- For a point `c` outside the line through `a` and `b`, the pairs `(s, h)` are coordinates of the
plane through `a + s (b - a) + h (c - a)`. -/
theorem exists_planeCoordinates {a b c : ℝ²} (hab : a ≠ b) (hc : c ∉ line[ℝ, a, b]) :
    ∃ E : (ℝ × ℝ) ≃L[ℝ] ℝ², ∀ p, E p = p.1 • (b - a) + p.2 • (c - a) := by
  let L : (ℝ × ℝ) →ₗ[ℝ] ℝ² :=
    (LinearMap.toSpanSingleton ℝ ℝ² (b - a)).coprod (LinearMap.toSpanSingleton ℝ ℝ² (c - a))
  have hL : ∀ p, L p = p.1 • (b - a) + p.2 • (c - a) := fun p => by
    simp only [L, LinearMap.coprod_apply, LinearMap.toSpanSingleton_apply]
  have hinj : Function.Injective L := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    rintro ⟨s, h⟩ hsh
    rw [hL] at hsh
    simp only at hsh
    have h0 : h = 0 := by
      by_contra h0
      refine hc ?_
      have h1 : c = AffineMap.lineMap a b (-(h⁻¹ * s)) := by
        rw [AffineMap.lineMap_apply_module']
        have h2 : c - a = -(h⁻¹ * s) • (b - a) := by
          have h3 : h • (c - a) = -(s • (b - a)) := (neg_eq_of_add_eq_zero_right hsh).symm
          rw [← inv_smul_smul₀ h0 (c - a), h3, smul_neg, smul_smul, neg_smul]
        rw [← h2, sub_add_cancel]
      rw [h1]
      exact AffineMap.lineMap_mem_affineSpan_pair _ _ _
    subst h0
    rw [zero_smul, add_zero, smul_eq_zero, sub_eq_zero] at hsh
    exact Prod.ext (hsh.resolve_right hab.symm) rfl
  have hdim : Module.finrank ℝ (ℝ × ℝ) = Module.finrank ℝ ℝ² := by
    rw [Module.finrank_prod, Module.finrank_self, finrank_euclideanSpace, Fintype.card_fin]
  exact ⟨(L.linearEquivOfInjective hinj hdim).toContinuousLinearEquiv, fun p => by
    simp only [LinearEquiv.coe_toContinuousLinearEquiv', LinearMap.linearEquivOfInjective_apply,
      hL]⟩

/-! ### One set `m_n(S, D)` -/

/-- (pp. 108-109) One set `m_n(S, D)`. Let `T` be a countable dense subset of the segment
`S = [a, b]`, consisting of inner points, and `T'` a set of `n - 2` points on a parallel segment
`[c, c']` that contains none of its accumulation points; and let the interior of `D` contain the
inner points of `S`. Then the lines `g_k` that join the points of `T` and of `T'` can be ordered in
a sequence, and segments `S_k` on `g_k` and triangles `D_k` can be determined successively so that
they satisfy the conditions of the paper, and with diameters less than a given `ε > 0`.

For `t' ∈ T'` there is a `δ > 0` such that the other points of `T'` are at a distance at least
`3 δ`, measured by the coordinate along the parallel line; `D_k` lies between the lines from `t_k`
to the points at the distance `δ` on both sides of `t'_k`, so that it meets the triangles at the
same point `t_k` only in `t_k`, however small they are. When the triangles `D_m`, `m < k`, are
determined, those at other points of `T` meet `S` only in these points, so that `t_k` has a
neighbourhood that is disjoint from them and lies in `D`; `D_k` is taken inside it. -/
theorem exists_isMSet {n : ℕ∞} {a b c c' : ℝ²} {T T' D : Set ℝ²} (hab : a ≠ b)
    (hT : T ⊆ openSegment ℝ a b) (hTc : T.Countable) (hTd : segment ℝ a b ⊆ closure T)
    (hc : c ∉ line[ℝ, a, b]) (hcc' : ∃ r : ℝ, c' - c = r • (b - a)) (hT' : T' ⊆ segment ℝ c c')
    (hacc : ∀ y ∈ T', ¬ AccPt y (𝓟 T')) (hcard : T'.encard + 2 = n) (hT'c : T'.Countable)
    (hT'n : T'.Nonempty) (hD : openSegment ℝ a b ⊆ interior D) {ε : ℝ} (hε : 0 < ε) :
    ∃ (t t' e : ℕ → ℝ²) (Δ : ℕ → Set ℝ²), IsMSet n a b D T T' t t' e Δ ∧
      ∀ k, Metric.diam (Δ k) < ε := by
  obtain ⟨E, hE⟩ := exists_planeCoordinates hab hc
  -- The coordinates, as an affine map and as a homeomorphism.
  let φ : ℝ × ℝ →ᵃ[ℝ] ℝ² := E.toLinearEquiv.toLinearMap.toAffineMap + AffineMap.const ℝ _ a
  let Φ : ℝ × ℝ ≃ₜ ℝ² := E.toHomeomorph.trans (Homeomorph.addRight a)
  have hφ : ∀ p, φ p = p.1 • (b - a) + p.2 • (c - a) + a := fun p => by
    rw [← hE p]
    rfl
  have hΦ : ∀ p, Φ p = φ p := fun p => rfl
  have hφi : Function.Injective φ := Φ.injective
  have hφc : Continuous φ := Φ.continuous
  -- The coordinates of the points of `T` and of `T'`.
  have hq : ∀ y : T, ∃ q : ℝ, φ (q, 0) = y := by
    rintro ⟨y, hy⟩
    have := hT hy
    rw [openSegment_eq_image'] at this
    obtain ⟨q, -, rfl⟩ := this
    exact ⟨q, by rw [hφ, zero_smul, add_zero, add_comm]⟩
  obtain ⟨r, hr⟩ := hcc'
  have hσ : ∀ y : T', ∃ σ : ℝ, φ (σ, 1) = y := by
    rintro ⟨y, hy⟩
    have := hT' hy
    rw [segment_eq_image'] at this
    obtain ⟨θ, -, rfl⟩ := this
    refine ⟨θ * r, ?_⟩
    change φ (θ * r, 1) = c + θ • (c' - c)
    rw [hφ, one_smul, hr, smul_smul, add_assoc, sub_add_cancel, add_comm]
  choose q hq using hq
  choose σ hσ using hσ
  -- The points of `T'` are isolated in it.
  have hδ : ∀ y : T', ∃ δ > 0, ∀ y' : T', y' ≠ y → 3 * δ ≤ |σ y' - σ y| := by
    intro y
    have h1 := hacc y y.2
    rw [accPt_iff_nhds] at h1
    push Not at h1
    obtain ⟨U, hU, hUy⟩ := h1
    have h2 : (fun s : ℝ => φ (s, 1)) ⁻¹' U ∈ 𝓝 (σ y) :=
      (hφc.comp (by fun_prop : Continuous fun s : ℝ => ((s, 1) : ℝ × ℝ))).continuousAt
        |>.preimage_mem_nhds (by rw [Function.comp_apply, hσ y]; exact hU)
    obtain ⟨ρ, hρ, hρU⟩ := Metric.mem_nhds_iff.mp h2
    refine ⟨ρ / 3, by positivity, fun y' hy' => ?_⟩
    rw [mul_div_cancel₀ ρ (three_ne_zero)]
    by_contra hlt
    rw [not_le, ← Real.dist_eq] at hlt
    have h3 := hρU hlt
    rw [mem_preimage, hσ y'] at h3
    exact hy' (Subtype.ext (hUy y' ⟨h3, y'.2⟩))
  choose δ hδ0 hδ using hδ
  -- The lines `g_k`, in a sequence.
  have hTinf : T.Infinite := by
    intro hfin
    rw [hfin.isClosed.closure_eq] at hTd
    have h1 : (segment ℝ a b).Finite := hfin.subset hTd
    rw [segment_eq_image'] at h1
    refine (Icc_infinite (zero_lt_one (α := ℝ))) (h1.of_finite_image fun s _ s' _ hs => ?_)
    have h2 := add_left_cancel hs
    exact smul_left_injective ℝ (sub_ne_zero.mpr hab.symm) h2
  have := hTc.to_subtype
  have := hT'c.to_subtype
  have := hTinf.to_subtype
  have := hT'n.to_subtype
  obtain ⟨hden⟩ := nonempty_denumerable (T × T')
  let g : ℕ ≃ T × T' := (Denumerable.eqv (T × T')).symm
  set t : ℕ → ℝ² := fun k => (g k).1 with ht
  set t' : ℕ → ℝ² := fun k => (g k).2 with ht'
  have htφ : ∀ k, φ (q (g k).1, 0) = t k := fun k => hq _
  have ht'φ : ∀ k, φ (σ (g k).2, 1) = t' k := fun k => hσ _
  have htS : ∀ k, t k ∈ openSegment ℝ a b := fun k => hT (g k).1.2
  -- The triangle at `t k` of height `x`.
  let Δ : ℕ → ℝ → Set ℝ² := fun k x => φ '' treeSector (q (g k).1) (σ (g k).2) (δ (g k).2) x
  have hΔcl : ∀ k x, IsClosed (Δ k x) := fun k x =>
    Φ.isClosedMap _ (isClosed_treeSector _ _ _ _)
  have hΔS : ∀ k x, Δ k x ∩ segment ℝ a b ⊆ {t k} := by
    rintro k x _ ⟨⟨p, hp, rfl⟩, hpS⟩
    rw [segment_eq_image'] at hpS
    obtain ⟨s, -, hs⟩ := hpS
    have h1 : φ (s, 0) = φ p := by
      rw [← hs, hφ, zero_smul, add_zero, add_comm]
    have h2 : p.2 = 0 := by rw [← hφi h1]
    rw [mem_singleton_iff, eq_of_mem_treeSector hp h2, htφ]
  -- One step: the earlier triangles being determined, a small enough triangle at `t k` avoids
  -- those at other points and lies in `D`.
  have hstep : ∀ (k : ℕ) (f : ℕ → ℝ), ∃ x : ℝ, 0 < x ∧
      Δ k x ⊆ Metric.closedBall (t k) (min ε (1 / ((k : ℝ) + 1)) / 3) ∧ Δ k x ⊆ D ∧
      ∀ m < k, t m ≠ t k → Disjoint (Δ k x) (Δ m (f m)) := by
    intro k f
    have hk : (0 : ℝ) < min ε (1 / ((k : ℝ) + 1)) / 3 := by positivity
    have hN : Metric.closedBall (t k) (min ε (1 / ((k : ℝ) + 1)) / 3) ∩ interior D ∩
        ⋂ m ∈ {m | m < k ∧ t m ≠ t k}, (Δ m (f m))ᶜ ∈ 𝓝 (t k) := by
      refine inter_mem (inter_mem (Metric.closedBall_mem_nhds _ hk)
        (isOpen_interior.mem_nhds (hD (htS k)))) ?_
      have hfin : {m | m < k ∧ t m ≠ t k}.Finite :=
        (finite_lt_nat k).subset fun m (hm : m < k ∧ t m ≠ t k) => hm.1
      refine (biInter_mem hfin).mpr fun m hm => ?_
      refine (hΔcl m (f m)).isOpen_compl.mem_nhds fun h1 => hm.2 ?_
      exact (hΔS m (f m) ⟨h1, openSegment_subset_segment ℝ a b (htS k)⟩).symm
    obtain ⟨x, hx, hxN⟩ := exists_treeSector_subset (σ := σ (g k).2) (δ := δ (g k).2)
      (hφc.continuousAt.preimage_mem_nhds (by rw [htφ]; exact hN))
    have hxN' := image_subset_iff.mpr hxN
    refine ⟨x, hx, fun y hy => (hxN' hy).1.1, fun y hy => interior_subset (hxN' hy).1.2,
      fun m hm hmk => disjoint_left.mpr fun y hy hy' => ?_⟩
    exact mem_iInter₂.mp (hxN' hy).2 m ⟨hm, hmk⟩ hy'
  obtain ⟨x, hx⟩ := exists_seq_of_forall_exists hstep fun k f f' x hff' ⟨h1, h2, h3, h4⟩ =>
    ⟨h1, h2, h3, fun m hm hmk => hff' m hm ▸ h4 m hm hmk⟩
  have hx0 : ∀ k, 0 < x k := fun k => (hx k).1
  have hdiam : ∀ k, Metric.diam (Δ k (x k)) < min ε (1 / ((k : ℝ) + 1)) := fun k => by
    have hk : (0 : ℝ) < min ε (1 / ((k : ℝ) + 1)) := by positivity
    calc Metric.diam (Δ k (x k)) ≤ 2 * (min ε (1 / ((k : ℝ) + 1)) / 3) :=
          Metric.diam_le_of_subset_closedBall (by positivity) (hx k).2.1
      _ < min ε (1 / ((k : ℝ) + 1)) := by linarith
  -- The segment `S_k` ends at half the height of the triangle.
  have he : ∀ k (θ : ℝ),
      t k + θ • (φ (q (g k).1 + x k / 2 * (σ (g k).2 - q (g k).1), x k / 2) - t k) =
        φ (q (g k).1 + θ * (x k / 2) * (σ (g k).2 - q (g k).1), θ * (x k / 2)) := by
    intro k θ
    rw [← htφ, hφ, hφ, hφ]
    simp only
    module
  refine ⟨t, t', fun k => φ (q (g k).1 + x k / 2 * (σ (g k).2 - q (g k).1), x k / 2),
    fun k => Δ k (x k), ?_, fun k => (hdiam k).trans_le (min_le_left _ _)⟩
  have hmem : ∀ k, t k ∈ Δ k (x k) := fun k =>
    ⟨_, vertex_mem_treeSector (hx0 k).le, htφ k⟩
  exact {
    subset_openSegment := hT
    countable := hTc
    segment_subset_closure := hTd
    parallel := ⟨c, c', hc, ⟨r, hr⟩, hT'⟩
    not_accPt := hacc
    encard_add_two := hcard
    mem_T := fun k => (g k).1.2
    mem_T' := fun k => (g k).2.2
    existsUnique := fun y hy y' hy' => by
      refine ⟨g.symm (⟨y, hy⟩, ⟨y', hy'⟩), ?_, fun k hk => ?_⟩
      · simp only [ht, ht', Equiv.apply_symm_apply, and_self]
      · rw [Equiv.eq_symm_apply]
        exact Prod.ext (Subtype.ext hk.1) (Subtype.ext hk.2)
    ne := fun k hk => by
      rw [← htφ] at hk
      have := congrArg Prod.snd (hφi hk)
      simp only at this
      linarith [hx0 k]
    mem_line := fun k => by
      have h1 : φ (q (g k).1 + x k / 2 * (σ (g k).2 - q (g k).1), x k / 2) =
          AffineMap.lineMap (t k) (t' k) (x k / 2) := by
        rw [AffineMap.lineMap_apply_module', ← htφ, ← ht'φ, hφ, hφ, hφ]
        simp only
        module
      rw [h1]
      exact AffineMap.lineMap_mem_affineSpan_pair _ _ _
    isTriangle := fun k => by
      refine ⟨φ (q (g k).1 + x k * (σ (g k).2 - q (g k).1 - δ (g k).2), x k),
        φ (q (g k).1 + x k * (σ (g k).2 - q (g k).1 + δ (g k).2), x k), ?_, ?_⟩
      rotate_left
      · have h1 := treeSector_eq_convexHull (q := q (g k).1) (σ := σ (g k).2) (hδ0 (g k).2) (hx0 k)
        have h2 : Δ k (x k) = φ '' _ := congrArg (φ '' ·) h1
        rw [h2, AffineMap.image_convexHull, image_insert_eq, image_insert_eq, image_singleton, htφ]
      · have h1 := (affineIndependent_treeSector (q := q (g k).1) (σ := σ (g k).2)
          (hδ0 (g k).2) (hx0 k)).map' φ hφi
        convert h1 using 1
        funext i
        fin_cases i
        · exact (htφ k).symm
        · rfl
        · rfl
    diff_subset_interior := fun k => by
      rintro y ⟨hy, hyt⟩
      rw [segment_eq_image'] at hy
      obtain ⟨θ, ⟨h0, h1⟩, rfl⟩ := hy
      have hθ : 0 < θ := lt_of_le_of_ne h0 fun hθ => hyt (by
        simp only [← hθ, zero_smul, add_zero, mem_singleton_iff])
      simp only [he]
      have hopen : IsOpen {p : ℝ × ℝ | 0 < p.2 ∧ p.2 < x k ∧
          |p.1 - (q (g k).1 + p.2 * (σ (g k).2 - q (g k).1))| < p.2 * δ (g k).2} := by
        have h1 : IsOpen {p : ℝ × ℝ | 0 < p.2} := isOpen_lt continuous_const continuous_snd
        have h2 : IsOpen {p : ℝ × ℝ | p.2 < x k} := isOpen_lt continuous_snd continuous_const
        have h3 : IsOpen {p : ℝ × ℝ |
            |p.1 - (q (g k).1 + p.2 * (σ (g k).2 - q (g k).1))| < p.2 * δ (g k).2} :=
          isOpen_lt (by fun_prop) (by fun_prop)
        exact h1.inter (h2.inter h3)
      refine interior_maximal (image_mono ?_) (Φ.isOpenMap _ hopen) (mem_image_of_mem _ ?_)
      · exact fun p hp => ⟨hp.1.le, hp.2.1.le, hp.2.2.le⟩
      · have hxk := hx0 k
        have h2 : 0 < θ * (x k / 2) := by positivity
        refine ⟨h2, by nlinarith, ?_⟩
        simp only [sub_self, abs_zero]
        exact mul_pos h2 (hδ0 _)
    diam_lt := fun k => (hdiam k).trans_le (min_le_right _ _)
    inter_subset := fun k m hmk => by
      by_cases hkm : t m = t k
      · rintro _ ⟨⟨p, hp, rfl⟩, ⟨p', hp', hpp'⟩⟩
        obtain rfl := hφi hpp'
        have hgk : (g m).1 = (g k).1 := Subtype.ext hkm
        have hne : (g m).2 ≠ (g k).2 := fun h2 => hmk.ne (g.injective (Prod.ext hgk h2))
        have h1 := hp.2.2
        have h2 := hp'.2.2
        rw [hgk] at h2
        have h3 := hδ _ _ hne
        have h4 := hδ _ _ hne.symm
        rw [abs_sub_comm] at h4
        have h5 : p'.2 = 0 := by
          by_contra h0
          have hpos : 0 < p'.2 := lt_of_le_of_ne hp.1 (Ne.symm h0)
          have h6 : p'.2 * |σ (g m).2 - σ (g k).2| ≤ p'.2 * (δ (g k).2 + δ (g m).2) := by
            rw [← abs_of_pos hpos, ← abs_mul, abs_of_pos hpos]
            calc |p'.2 * (σ (g m).2 - σ (g k).2)|
                = |(p'.1 - (q (g k).1 + p'.2 * (σ (g k).2 - q (g k).1))) -
                    (p'.1 - (q (g k).1 + p'.2 * (σ (g m).2 - q (g k).1)))| := by ring_nf
              _ ≤ _ := abs_sub _ _
              _ ≤ p'.2 * (δ (g k).2 + δ (g m).2) := by rw [mul_add]; exact add_le_add h1 h2
          have h7 := le_of_mul_le_mul_left h6 hpos
          linarith [hδ0 (g k).2, hδ0 (g m).2]
        rw [mem_singleton_iff, eq_of_mem_treeSector hp h5, htφ]
      · rintro y ⟨hy, hy'⟩
        exact absurd hy' (disjoint_left.mp ((hx k).2.2.2 m hmk hkm) hy)
    subset := fun k => (hx k).2.2.1
    inter_segment := fun k => Subset.antisymm (hΔS k (x k)) (singleton_subset_iff.mpr
      ⟨hmem k, openSegment_subset_segment ℝ a b (htS k)⟩) }

/-! ### The sets `T` and `T'` -/

/-- A segment has a countable dense subset of inner points. -/
theorem exists_dense_subset_openSegment (a b : ℝ²) :
    ∃ T ⊆ openSegment ℝ a b, T.Countable ∧ segment ℝ a b ⊆ closure T := by
  obtain ⟨T, hTc, hT, hTd⟩ := TopologicalSpace.exists_countable_dense_subset (openSegment ℝ a b)
  refine ⟨T, hT, hTc, ?_⟩
  rw [← closure_openSegment]
  exact closure_minimal hTd isClosed_closure

/-- Outside every line through two points of the plane there is a point. -/
theorem exists_notMem_line (a b : ℝ²) : ∃ c : ℝ², c ∉ line[ℝ, a, b] := by
  by_contra h
  push Not at h
  have h1 : line[ℝ, a, b] = ⊤ := by
    rw [eq_top_iff]
    exact fun c _ => h c
  have h2 := finrank_vectorSpan_insert_le_set ℝ ({b} : Set ℝ²) a
  rw [vectorSpan_singleton, finrank_bot, zero_add, ← direction_affineSpan, h1,
    AffineSubspace.direction_top, finrank_top, finrank_euclideanSpace, Fintype.card_fin] at h2
  omega

/-- For every `n = 3, 4, …, ω` there is a set `T'` of `n - 2` points on a segment parallel to
`[a, b]`, on another line, that contains none of its accumulation points: the points at the
distances `1, 1/2, 1/4, …` along the parallel line, as many as needed. -/
theorem exists_parallel_set {n : ℕ∞} (hn : 3 ≤ n) {a b : ℝ²} (hab : a ≠ b) :
    ∃ (c c' : ℝ²) (T' : Set ℝ²), c ∉ line[ℝ, a, b] ∧ (∃ r : ℝ, c' - c = r • (b - a)) ∧
      T' ⊆ segment ℝ c c' ∧ (∀ y ∈ T', ¬ AccPt y (𝓟 T')) ∧ T'.encard + 2 = n ∧ T'.Countable ∧
      T'.Nonempty := by
  obtain ⟨c, hc⟩ := exists_notMem_line a b
  obtain ⟨N, hN⟩ : ∃ N : Set ℕ, N.encard + 2 = n := by
    obtain ⟨m, rfl⟩ : ∃ m : ℕ∞, n = m + 2 :=
      ⟨n - 2, (tsub_add_cancel_of_le (le_trans (by norm_num) hn)).symm⟩
    obtain ⟨N, -, hN⟩ := exists_subset_encard_eq (s := (univ : Set ℕ)) (k := m)
      (by rw [encard_univ, ENat.card_eq_top_of_infinite]; exact le_top)
    exact ⟨N, by rw [hN]⟩
  have hu : b - a ≠ 0 := sub_ne_zero.mpr hab.symm
  let f : ℕ → ℝ² := fun j => c + ((1 / 2 : ℝ) ^ j) • (b - a)
  -- The points stay apart from each one of them.
  have hdist : ∀ i j, i ≠ j → (1 / 2 : ℝ) ^ j / 2 * ‖b - a‖ ≤ dist (f i) (f j) := by
    intro i j hij
    simp only [f]
    rw [dist_add_left, dist_eq_norm, ← sub_smul, norm_smul, Real.norm_eq_abs]
    refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
    have hj : (0 : ℝ) < (1 / 2) ^ j := by positivity
    rcases lt_or_gt_of_ne hij with h1 | h1
    · have h2 : (1 / 2 : ℝ) ^ j ≤ (1 / 2) ^ (i + 1) :=
        pow_le_pow_of_le_one (by norm_num) (by norm_num) h1
      rw [pow_succ] at h2
      refine le_trans ?_ (le_abs_self _)
      linarith
    · have h2 : (1 / 2 : ℝ) ^ i ≤ (1 / 2) ^ (j + 1) :=
        pow_le_pow_of_le_one (by norm_num) (by norm_num) h1
      rw [pow_succ] at h2
      refine le_trans ?_ (neg_le_abs _)
      linarith
  have hfi : Function.Injective f := fun i j hij => by
    by_contra hne
    have h1 := hdist i j hne
    rw [hij, dist_self] at h1
    have : 0 < (1 / 2 : ℝ) ^ j / 2 * ‖b - a‖ := by positivity
    linarith
  refine ⟨c, c + (b - a), f '' N, hc, ⟨1, by rw [one_smul, add_sub_cancel_left]⟩, ?_, ?_, ?_,
    N.to_countable.image f, ?_⟩
  · rintro _ ⟨j, -, rfl⟩
    rw [segment_eq_image']
    exact ⟨(1 / 2) ^ j, ⟨by positivity, pow_le_one₀ (by norm_num) (by norm_num)⟩,
      by simp only [f, add_sub_cancel_left]⟩
  · rintro _ ⟨j, -, rfl⟩ hacc
    rw [accPt_iff_nhds] at hacc
    obtain ⟨_, ⟨hy, ⟨i, -, rfl⟩⟩, hne⟩ := hacc (Metric.ball (f j) ((1 / 2 : ℝ) ^ j / 2 * ‖b - a‖))
      (Metric.ball_mem_nhds _ (by positivity))
    exact absurd (hdist i j fun hij => hne (hij ▸ rfl)) (not_le.mpr hy)
  · rw [hfi.encard_image, hN]
  · refine Set.Nonempty.image f (ne_empty_iff_nonempty.mp fun h0 => ?_)
    rw [h0, encard_empty, zero_add] at hN
    rw [← hN] at hn
    exact absurd hn (by norm_num)

/-! ### All the sets `m_n(S_w, D_w)` -/

/-- (pp. 108-109) The choices that make `B_n` exist: the sets `m_n(S_w, D_w)` are determined step by
step, those of the step `k + 1` with triangles of diameter less than `1 / (k + 1)`. -/
theorem exists_isTreeSystem_of_ne {n : ℕ∞} (hn : 3 ≤ n) {a b : ℝ²} (hab : a ≠ b) :
    ∃ (x y : List ℕ → ℝ²) (Δ : List ℕ → Set ℝ²) (T T' : List ℕ → Set ℝ²) (t' : List ℕ → ℝ²),
      IsTreeSystem n x y Δ T T' t' ∧ x [] = a ∧ y [] = b := by
  -- A segment with a set whose interior contains the inner points of the segment.
  let State := {s : ℝ² × ℝ² × Set ℝ² // s.1 ≠ s.2.1 ∧ openSegment ℝ s.1 s.2.1 ⊆ interior s.2.2}
  have hstep : ∀ (s : State) (l : ℕ), ∃ (T T' : Set ℝ²) (t t' e : ℕ → ℝ²) (Δ : ℕ → Set ℝ²),
      IsMSet n s.1.1 s.1.2.1 s.1.2.2 T T' t t' e Δ ∧
        ∀ k, Metric.diam (Δ k) < 1 / ((l : ℝ) + 1) := by
    rintro ⟨⟨a, b, D⟩, hab, hD⟩ l
    obtain ⟨T, hT, hTc, hTd⟩ := exists_dense_subset_openSegment a b
    obtain ⟨c, c', T', hc, hcc', hT', hacc, hcard, hT'c, hT'n⟩ := exists_parallel_set hn hab
    obtain ⟨t, t', e, Δ, h1, h2⟩ := exists_isMSet hab hT hTc hTd hc hcc' hT' hacc hcard hT'c hT'n hD
      (ε := 1 / ((l : ℝ) + 1)) (by positivity)
    exact ⟨T, T', t, t', e, Δ, h1, h2⟩
  choose T T' t t' e Δ hM hd using hstep
  have hchild : ∀ (s : State) (l k : ℕ), t s l k ≠ e s l k ∧
      openSegment ℝ (t s l k) (e s l k) ⊆ interior (Δ s l k) := by
    intro s l k
    refine ⟨((hM s l).ne k).symm, fun y hy => (hM s l).diff_subset_interior k
      ⟨openSegment_subset_segment _ _ _ hy, fun hyt => ?_⟩⟩
    rw [mem_singleton_iff] at hyt
    rw [hyt, left_mem_openSegment_iff] at hy
    exact (hM s l).ne k hy.symm
  let child : State → ℕ → ℕ → State := fun s l k =>
    ⟨(t s l k, e s l k, Δ s l k), hchild s l k⟩
  let S : List ℕ → State := fun w => List.rec
    ⟨(a, b, univ), hab, by rw [interior_univ]; exact subset_univ _⟩
    (fun k w s => child s w.length k) w
  have hS : ∀ k w, S (k :: w) = child (S w) w.length k := fun k w => rfl
  refine ⟨fun w => (S w).1.1, fun w => (S w).1.2.1, fun w => (S w).1.2.2,
    fun w => T (S w) w.length, fun w => T' (S w) w.length,
    fun w => List.casesOn w a fun k w => t' (S w) w.length k, ⟨hab, fun w => ?_, ?_⟩, rfl, rfl⟩
  · have h1 : (if w = [] then univ else (S w).1.2.2) = (S w).1.2.2 := by
      rcases w with - | ⟨k, w⟩
      · rfl
      · exact ite_eq_right (List.cons_ne_nil k w)
    simp only [h1]
    exact hM (S w) w.length
  · intro ε hε
    obtain ⟨K, hK⟩ := exists_nat_one_div_lt hε
    refine ⟨K + 1, fun w hw hKw => ?_⟩
    rcases w with - | ⟨k, w⟩
    · exact absurd rfl hw
    · rw [List.length_cons] at hKw
      refine (hd (S w) w.length k).trans_le (le_trans ?_ hK.le)
      have : (K : ℝ) ≤ w.length := by exact_mod_cast Nat.le_of_succ_le_succ hKw
      exact one_div_le_one_div_of_le (by positivity) (by linarith)

end Menger1927
