module

public import ContinuumTheory
public import Mathlib.Analysis.Complex.Basic

/-! # Part I, the example of p. 99 on decreasing sequences of regular curves

A decreasing sequence of regular curves of the plane `ℂ`, all of order `n` at `0`, whose
intersection is a curve of order `n - 1` at `0` (`I:brouwer`). The curve `brouwerCurve n j` is a
star of segments from `0`: the segments from `0` to `1 + (k + 1) i` for `k < n - 1`, and the segment
`[0, 1 / (j + 1)]` of the real axis, which shrinks to `0` as `j` grows. Their intersection is the
star of the `n - 1` fixed segments.

* `slopeSegment s r`: the segment from `0` to `r (1 + s i)`, an arc (`isArc_slopeSegment`).
* `isRegularCurve_and_hasOrder_of_eq_iUnion`: a star of finitely many such segments of distinct
  slopes is a regular curve, and `0` has in it the order of the number of segments.
* `brouwerCurve`, `antitone_brouwerCurve`, `iInter_brouwerCurve`, and the properties of
  `brouwer_example`.
-/

@[expose] public section

open Set Topology Complex

namespace Menger1927

/-- The segment of the plane from `0` to `r (1 + s i)`: the points `z` of the line
`Im z = s Re z` with `0 ≤ Re z ≤ r`. -/
def slopeSegment (s r : ℝ) : Set ℂ :=
  {z | 0 ≤ z.re ∧ z.re ≤ r ∧ z.im = s * z.re}

theorem zero_mem_slopeSegment (s : ℝ) {r : ℝ} (hr : 0 ≤ r) : (0 : ℂ) ∈ slopeSegment s r :=
  ⟨by simp, by simpa using hr, by simp⟩

theorem slopeSegment_mono (s : ℝ) {r r' : ℝ} (h : r ≤ r') : slopeSegment s r ⊆ slopeSegment s r' :=
  fun _ hz => ⟨hz.1, hz.2.1.trans h, hz.2.2⟩

/-- Segments of distinct slopes meet only in `0`. -/
theorem slopeSegment_inter_subset {s s' r r' : ℝ} (hs : s ≠ s') :
    slopeSegment s r ∩ slopeSegment s' r' ⊆ {0} := by
  rintro z ⟨⟨-, -, h⟩, ⟨-, -, h'⟩⟩
  have hre : z.re = 0 := by
    have hm : (s - s') * z.re = 0 := by linear_combination h' - h
    exact (mul_eq_zero.mp hm).resolve_left (sub_ne_zero.mpr hs)
  exact Complex.ext (by simp [hre]) (by simp [h, hre])

/-- The segment from `0` to `r (1 + s i)`, for `r > 0`, is an arc: the path `t ↦ t r (1 + s i)` is
injective. -/
theorem isArc_slopeSegment (s : ℝ) {r : ℝ} (hr : 0 < r) :
    IsArc (slopeSegment s r) 0 ((r : ℂ) * (1 + (s : ℂ) * I)) := by
  set e : ℂ := (r : ℂ) * (1 + (s : ℂ) * I) with he
  have he0 : e ≠ 0 := by
    intro h
    have h' := congrArg Complex.re h
    simp [he] at h'
    exact hr.ne' h'
  let γ : Path (0 : ℂ) e :=
    { toFun := fun t => ((t : ℝ) : ℂ) * e
      continuous_toFun := by fun_prop
      source' := by simp
      target' := by simp }
  have hγ : ∀ t, γ t = ((t : ℝ) : ℂ) * e := fun t => rfl
  have hinj : Function.Injective γ := by
    intro t t' htt'
    rw [hγ, hγ] at htt'
    exact Subtype.ext (Complex.ofReal_injective (mul_right_cancel₀ he0 htt'))
  have hrange : range γ = slopeSegment s r := by
    ext z
    constructor
    · rintro ⟨t, rfl⟩
      have ht0 : (0 : ℝ) ≤ t := t.2.1
      have ht1 : (t : ℝ) ≤ 1 := t.2.2
      refine ⟨?_, ?_, ?_⟩ <;> simp only [hγ, he, mul_re, mul_im, ofReal_re, ofReal_im, add_re,
        add_im, one_re, one_im, I_re, I_im] <;> nlinarith
    · rintro ⟨h0, h1, him⟩
      refine ⟨⟨z.re / r, div_nonneg h0 hr.le, (div_le_one hr).mpr h1⟩, ?_⟩
      rw [hγ]
      apply Complex.ext
      · simp [he]
        field_simp
      · simp [he, him]
        field_simp
  rw [← hrange]
  exact γ.isArc_range hinj

/-- A star of finitely many segments from `0` of distinct slopes, at least one, is a regular curve
(an ordinary curve), and `0` has in it the order of the number of segments. -/
theorem isRegularCurve_and_hasOrder_of_eq_iUnion {ι : Type*} [Fintype ι] [Nonempty ι]
    {s r : ι → ℝ} (hs : Function.Injective s) (hr : ∀ i, 0 < r i) {T : Set ℂ}
    (hT : T = ⋃ i, slopeSegment (s i) (r i)) :
    IsRegularCurve T ∧ ∀ h : (0 : ℂ) ∈ T, HasOrder (⟨0, h⟩ : T) (Fintype.card ι) := by
  subst hT
  set A : ι → Set ℂ := fun i => slopeSegment (s i) (r i) with hA
  set b : ι → ℂ := fun i => (r i : ℂ) * (1 + (s i : ℂ) * I) with hb
  have harc : ∀ i, IsArc (A i) 0 (b i) := fun i => isArc_slopeSegment (s i) (hr i)
  have hinter : ∀ i j, i ≠ j → A i ∩ A j ⊆ {0} := fun i j hij =>
    slopeSegment_inter_subset (hs.ne hij)
  refine ⟨?_, fun h => hasOrder_of_isArc_star h harc (fun i => subset_iUnion A i) ?_ ?_⟩
  · have hc : IsCompact (⋃ i, A i) := isCompact_iUnion fun i => (harc i).isCompact
    obtain ⟨i₀⟩ := ‹Nonempty ι›
    have hconn : IsConnected (⋃ i, A i) :=
      ⟨⟨0, mem_iUnion.mpr ⟨i₀, (harc i₀).left_mem⟩⟩,
        isPreconnected_iUnion ⟨0, mem_iInter.mpr fun i => (harc i).left_mem⟩
          fun i => (harc i).isConnected.isPreconnected⟩
    have : CompactSpace (⋃ i, A i) := isCompact_iff_compactSpace.mp hc
    have : ConnectedSpace (⋃ i, A i) := isConnected_iff_connectedSpace.mp hconn
    -- The star is an ordinary curve, so the space of an arc graph, all of whose points are
    -- regular.
    have hord : IsOrdinaryCurve (⋃ i, A i) := by
      let e := Fintype.equivFin ι
      refine ⟨Fintype.card ι, fun k => A (e.symm k), fun _ => 0, fun k => b (e.symm k),
        fun k => harc _, (e.symm.surjective.iUnion_comp A).symm, ?_⟩
      intro k l hkl z hz
      rw [mem_singleton_iff.mp (hinter _ _ (e.symm.injective.ne hkl) hz)]
      exact ⟨Or.inl rfl, Or.inl rfl⟩
    obtain ⟨Γ, hΓ, -⟩ := hord.exists_arcGraph (F := ∅) finite_empty (empty_subset _)
    refine isRegularCurve_of_forall_isRegularPoint fun x => ?_
    have hx : (x : ℂ) ∈ Γ.space := by rw [hΓ]; exact x.2
    exact (isRegularPoint_iff_of_inter_eq isOpen_univ (mem_univ _) (by rw [hΓ]) hx x.2).mp
      (Γ.isRegularPoint ⟨x, hx⟩)
  · intro i j hij
    exact (hinter i j hij).trans (by simp)
  · exact Filter.Eventually.of_forall fun y hy => Or.inr (mem_iUnion.mp hy)

/-- The curves of the example: the segments from `0` on the lines `Im z = (k + 1) Re z`,
`k < n - 1`, with `0 ≤ Re z ≤ 1`, and the segment `[0, 1 / (j + 1)]` of the real axis. -/
noncomputable def brouwerCurve (n j : ℕ) : Set ℂ :=
  slopeSegment 0 (1 / (j + 1)) ∪ ⋃ k : Fin (n - 1), slopeSegment ((k : ℕ) + 1) 1

theorem zero_mem_brouwerCurve (n j : ℕ) : (0 : ℂ) ∈ brouwerCurve n j :=
  Or.inl (zero_mem_slopeSegment 0 (by positivity))

theorem antitone_brouwerCurve (n : ℕ) : Antitone (brouwerCurve n) := by
  intro j j' hjj'
  refine union_subset_union_left _ (slopeSegment_mono 0 ?_)
  gcongr

/-- The curve `brouwerCurve n j` is a star of segments of distinct slopes, indexed by
`Option (Fin (n - 1))`, the segment on the real axis being indexed by `none`. -/
theorem brouwerCurve_eq_iUnion (n j : ℕ) :
    brouwerCurve n j = ⋃ i : Option (Fin (n - 1)),
      slopeSegment (i.elim 0 fun k => (k : ℕ) + 1) (i.elim (1 / (j + 1)) fun _ => 1) := by
  rw [iUnion_option]
  rfl

theorem injective_brouwerSlope (n : ℕ) :
    Function.Injective fun i : Option (Fin (n - 1)) => i.elim (0 : ℝ) fun k => (k : ℕ) + 1 := by
  rintro (_ | k) (_ | l) h
  · rfl
  · have : (0 : ℝ) < (l : ℕ) + 1 := by positivity
    simp only [Option.elim] at h
    linarith
  · have : (0 : ℝ) < (k : ℕ) + 1 := by positivity
    simp only [Option.elim] at h
    linarith
  · simp only [Option.elim, add_left_inj, Nat.cast_inj, Fin.val_inj] at h
    rw [h]

theorem isRegularCurve_and_hasOrder_brouwerCurve {n : ℕ} (hn : 2 ≤ n) (j : ℕ) :
    IsRegularCurve (brouwerCurve n j) ∧
      ∀ h : (0 : ℂ) ∈ brouwerCurve n j, HasOrder (⟨0, h⟩ : brouwerCurve n j) n := by
  have h := isRegularCurve_and_hasOrder_of_eq_iUnion (injective_brouwerSlope n)
    (fun i => by cases i <;> simp only [Option.elim] <;> positivity) (brouwerCurve_eq_iUnion n j)
  rw [Fintype.card_option, Fintype.card_fin, Nat.sub_add_cancel (by omega)] at h
  exact h

theorem isRegularCurve_brouwerCurve {n : ℕ} (hn : 2 ≤ n) (j : ℕ) :
    IsRegularCurve (brouwerCurve n j) :=
  (isRegularCurve_and_hasOrder_brouwerCurve hn j).1

theorem hasOrder_brouwerCurve {n : ℕ} (hn : 2 ≤ n) (j : ℕ) (h : (0 : ℂ) ∈ brouwerCurve n j) :
    HasOrder (⟨0, h⟩ : brouwerCurve n j) n :=
  (isRegularCurve_and_hasOrder_brouwerCurve hn j).2 h

/-- The intersection of the curves is the star of the `n - 1` segments that do not shrink: a point
of the segment of the real axis other than `0` is missing from the curves of large index. -/
theorem iInter_brouwerCurve {n : ℕ} (hn : 2 ≤ n) :
    ⋂ j, brouwerCurve n j = ⋃ k : Fin (n - 1), slopeSegment ((k : ℕ) + 1) 1 := by
  apply Subset.antisymm
  · intro z hz
    rw [mem_iInter] at hz
    by_cases h : z ∈ ⋃ k : Fin (n - 1), slopeSegment ((k : ℕ) + 1) 1
    · exact h
    have h0 : ∀ j : ℕ, z ∈ slopeSegment 0 (1 / (j + 1)) := fun j => (hz j).resolve_right h
    have hre : z.re = 0 := by
      refine le_antisymm ?_ (h0 0).1
      by_contra hpos
      obtain ⟨j, hj⟩ := exists_nat_one_div_lt (not_le.mp hpos)
      exact absurd (h0 j).2.1 (not_le.mpr hj)
    have hz0 : z = 0 := Complex.ext hre (by rw [(h0 0).2.2, hre]; simp)
    rw [hz0]
    exact mem_iUnion.mpr ⟨⟨0, by omega⟩, zero_mem_slopeSegment _ zero_le_one⟩
  · intro z hz
    exact mem_iInter.mpr fun j => Or.inr hz

theorem isRegularCurve_and_hasOrder_iInter_brouwerCurve {n : ℕ} (hn : 2 ≤ n) :
    IsRegularCurve (⋂ j, brouwerCurve n j) ∧
      ∀ h : (0 : ℂ) ∈ ⋂ j, brouwerCurve n j,
        HasOrder (⟨0, h⟩ : ↥(⋂ j, brouwerCurve n j)) (n - 1) := by
  have : Nonempty (Fin (n - 1)) := ⟨⟨0, by omega⟩⟩
  have h := isRegularCurve_and_hasOrder_of_eq_iUnion (s := fun k : Fin (n - 1) => (k : ℕ) + 1)
    (r := fun _ => 1) (fun k l hkl => Fin.ext (by simpa using hkl)) (fun _ => one_pos)
    (iInter_brouwerCurve hn)
  rw [Fintype.card_fin] at h
  exact h

theorem isCurve_iInter_brouwerCurve {n : ℕ} (hn : 2 ≤ n) : IsCurve (⋂ j, brouwerCurve n j) :=
  (isRegularCurve_and_hasOrder_iInter_brouwerCurve hn).1.1

theorem orderLE_iInter_brouwerCurve {n : ℕ} (hn : 2 ≤ n) (h : (0 : ℂ) ∈ ⋂ j, brouwerCurve n j) :
    OrderLE (⟨0, h⟩ : ↥(⋂ j, brouwerCurve n j)) (n - 1) :=
  ((isRegularCurve_and_hasOrder_iInter_brouwerCurve hn).2 h).1

end Menger1927
