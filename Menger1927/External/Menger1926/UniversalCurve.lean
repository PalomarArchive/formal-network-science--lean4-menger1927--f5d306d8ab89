module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Topology.InductiveDimension.Functions
public import DimensionTheory.Covering.Inductive
public import DimensionTheory.Embedding.MengerSponge

/-! # Menger 1926: the universal curve contains every compact one-dimensional space

K. Menger, *Allgemeine Räume und Cartesische Räume*, erste Mitteilung, Proc. Akad. Amsterdam 29
(1926), p. 476, and zweite Mitteilung, ibid. (June 1926), as Menger 1927 cites them on p. 106
(footnote 1): every compact one-dimensional space is homeomorphic to a subset of the universal
curve of `ℝ³` (now called the Menger sponge).

The zweite Mitteilung (p. 1125) builds the universal curve from the unit cube, divided into `27`
subcubes of side `1 / 3`: "Sodann tilgen wir (nebst ihren Oberflächen) den innersten dieser Würfel
(d.h. jenen, dessen Oberfläche zu der des Einheitswürfels fremd ist) und die sechs Würfel, welche
mit dem innersten eine Fläche gemein haben. Zu jedem der zwanzig nicht getilgten Würfel nehmen wir
seine Begrenzung, soweit sie getilgt wurde, wieder hinzu und wiederholen in ihm denselben Vorgang".
The definitions here describe the cubes kept rather than those removed: a subcube, with lower
corner `d / 3` for `d ∈ {0, 1, 2}³`, is kept when at most one coordinate of `d` is `1`
(`edgeDigits`). The two descriptions agree. The innermost subcube has the digits `(1, 1, 1)`, and
the six that share a face with it have two coordinates equal to `1` and the third equal to `0` or
`2`; these seven are the subcubes with at least two coordinates equal to `1`. The subcubes kept are
those that meet an edge of the cube, the description of Menger 1927, p. 106
(`Menger1927.spongeDigits_iff`).

Menger's proof constructs, in the space and in the cube, homologous finite systems of neighbourhoods
(*homologe finite Umgebungssysteme*) whose members have at most zero-dimensional intersections, and
obtains the homeomorphism from a lemma on the kernels of such systems (erste Mitteilung,
pp. 477-481; zweite Mitteilung, p. 1126). The proof here is another, shorter one. The embedding is
that of the package DimensionTheory for compact metric spaces of covering dimension at most `1`, by
the theorem of G. Nöbeling (1931), into the points of the unit cube of which, at every level, at
most one coordinate lies in the open middle thirds
(`HasCoveringDimensionLE.exists_isEmbedding_mengerCurve`). Such a point lies in the universal curve
(`mengerCurve_subset_universalCurve`): the ternary digits of its coordinates can be chosen so that
the digit `1` occurs at a level only if the coordinate lies in the open middle thirds of that level.
-/

@[expose] public section

open Set Topology

namespace External.Menger1926

/-- The digits `d ∈ {0, 1, 2}³` of the subcubes that meet an edge of the cube: those with at most
one coordinate equal to `1`. -/
def edgeDigits : Finset (Fin 3 → Fin 3) :=
  Finset.univ.filter fun d => (Finset.univ.filter fun i => d i = 1).card ≤ 1

/-- The coordinate `i` of the lower corner of the cube with address `w` in the `n`-th ternary
subdivision of the unit cube: `∑_{k < n} w k i / 3^(k+1)`. -/
noncomputable def corner {n : ℕ} (w : Fin n → Fin 3 → Fin 3) (i : Fin 3) : ℝ :=
  ∑ k : Fin n, ((w k i : ℕ) : ℝ) / 3 ^ ((k : ℕ) + 1)

/-- The closed cube of side `3⁻ⁿ` with address `w`. -/
def cube {n : ℕ} (w : Fin n → Fin 3 → Fin 3) : Set (EuclideanSpace ℝ (Fin 3)) :=
  {x | ∀ i, corner w i ≤ x i ∧ x i ≤ corner w i + (3 ^ n : ℝ)⁻¹}

/-- The cubes kept at the `n`-th step. -/
def cubes (n : ℕ) : Set (Set (EuclideanSpace ℝ (Fin 3))) :=
  {C | ∃ w : Fin n → Fin 3 → Fin 3, (∀ k, w k ∈ edgeDigits) ∧ C = cube w}

/-- The universal curve: the intersection over `n ≥ 1` of the unions of the cubes kept at the
`n`-th step. -/
def universalCurve : Set (EuclideanSpace ℝ (Fin 3)) :=
  ⋂ n : ℕ, ⋃₀ cubes (n + 1)

/-- The first `n` ternary digits of a number `t` of `[0, 1]`, chosen so that the digit `k` is `1`
only if `t` lies in the open middle thirds of level `k`: an end point of a middle third is put in
the neighbouring third. The number with these digits is `m / 3 ^ n` for some `m < 3 ^ n`. -/
theorem exists_ternary_digits {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) (n : ℕ) :
    ∃ w : Fin n → Fin 3, ∑ k : Fin n, ((w k : ℕ) : ℝ) / 3 ^ ((k : ℕ) + 1) ≤ t ∧
      t ≤ ∑ k : Fin n, ((w k : ℕ) : ℝ) / 3 ^ ((k : ℕ) + 1) + (3 ^ n : ℝ)⁻¹ ∧
      (∀ k, w k = 1 → t ∈ middleThirds k) ∧
      ∃ m : ℕ, m < 3 ^ n ∧ ∑ k : Fin n, ((w k : ℕ) : ℝ) / 3 ^ ((k : ℕ) + 1) = m / 3 ^ n := by
  induction n with
  | zero =>
    refine ⟨Fin.elim0, ?_, ?_, fun k ↦ k.elim0, 0, by simp, by simp⟩
    · simpa using ht.1
    · simpa using ht.2
  | succ n ih =>
    obtain ⟨w, h₁, h₂, hw, m, hm, hsum⟩ := ih
    have h3 : (0 : ℝ) < 3 ^ (n + 1) := pow_pos three_pos _
    have hinv : (3 ^ n : ℝ)⁻¹ = 3 / 3 ^ (n + 1) := by
      rw [pow_succ', ← div_div, div_self three_ne_zero, one_div]
    have hdiv : (m : ℝ) / 3 ^ n = 3 * m / 3 ^ (n + 1) := by
      rw [pow_succ', mul_div_mul_left _ _ three_ne_zero]
    rw [hsum, hdiv] at h₁
    rw [hsum, hdiv, hinv, ← add_div] at h₂
    -- the digit `d` is admissible as soon as `t` lies in the third with the number `d`
    have key : ∀ d : Fin 3, (3 * m + (d : ℕ) : ℝ) / 3 ^ (n + 1) ≤ t →
        t ≤ (3 * m + (d : ℕ) + 1 : ℝ) / 3 ^ (n + 1) → (d = 1 → t ∈ middleThirds n) →
        ∃ w : Fin (n + 1) → Fin 3, ∑ k, ((w k : ℕ) : ℝ) / 3 ^ ((k : ℕ) + 1) ≤ t ∧
          t ≤ ∑ k, ((w k : ℕ) : ℝ) / 3 ^ ((k : ℕ) + 1) + (3 ^ (n + 1) : ℝ)⁻¹ ∧
          (∀ k, w k = 1 → t ∈ middleThirds k) ∧ ∃ m : ℕ, m < 3 ^ (n + 1) ∧
            ∑ k, ((w k : ℕ) : ℝ) / 3 ^ ((k : ℕ) + 1) = m / 3 ^ (n + 1) := by
      intro d hd₁ hd₂ hd
      have hs : ∑ k : Fin (n + 1), (((Fin.snoc w d : Fin (n + 1) → Fin 3) k : ℕ) : ℝ) /
          3 ^ ((k : ℕ) + 1) = (3 * m + (d : ℕ) : ℝ) / 3 ^ (n + 1) := by
        rw [Fin.sum_univ_castSucc]
        simp only [Fin.snoc_castSucc, Fin.snoc_last, Fin.val_castSucc, Fin.val_last]
        rw [hsum, hdiv, ← add_div]
      refine ⟨Fin.snoc w d, hs ▸ hd₁, ?_, fun k ↦ ?_, 3 * m + d, ?_, ?_⟩
      · rw [hs, inv_eq_one_div, ← add_div]
        exact hd₂
      · induction k using Fin.lastCases with
        | last =>
          rw [Fin.snoc_last, Fin.val_last]
          exact hd
        | cast k =>
          rw [Fin.snoc_castSucc, Fin.val_castSucc]
          exact hw k
      · have := d.2
        rw [pow_succ']
        lia
      · rw [hs]
        push_cast
        rfl
    by_cases ht₁ : t ≤ (3 * m + 1 : ℝ) / 3 ^ (n + 1)
    · refine key 0 ?_ ?_ fun h ↦ absurd h (by decide)
      · simpa using h₁
      · simpa using ht₁
    · by_cases ht₂ : (3 * m + 2 : ℝ) / 3 ^ (n + 1) ≤ t
      · refine key 2 ?_ ?_ fun h ↦ absurd h (by decide)
        · simpa using ht₂
        · refine h₂.trans_eq ?_
          congr 1
          norm_num
          ring
      · refine key 1 ?_ ?_ fun _ ↦ mem_iUnion.2 ⟨⟨m, hm⟩, not_le.1 ht₁, not_le.1 ht₂⟩
        · simpa using (not_le.1 ht₁).le
        · refine (not_le.1 ht₂).le.trans_eq ?_
          congr 1
          norm_num
          ring

/-- The points of the unit cube of which, at every level, at most one coordinate lies in the open
middle thirds belong to the universal curve. -/
theorem mengerCurve_subset_universalCurve : mengerCurve ⊆ universalCurve := by
  rintro x ⟨hx, hxn⟩
  refine mem_iInter.2 fun n ↦ ?_
  choose w h₁ h₂ hw _ using fun i ↦ exists_ternary_digits (hx i) (n + 1)
  refine ⟨cube fun k i ↦ w i k, ⟨fun k i ↦ w i k, fun k ↦ ?_, rfl⟩, fun i ↦ ⟨h₁ i, h₂ i⟩⟩
  refine Finset.mem_filter.2 ⟨Finset.mem_univ _, Finset.card_le_one.2 fun i hi j hj ↦ ?_⟩
  by_contra hij
  exact hxn k i j hij (hw i k (Finset.mem_filter.1 hi).2) (hw j k (Finset.mem_filter.1 hj).2)

/-- **Theorem** (`II:menger1926`, p. 106; Menger 1926). Every compact one-dimensional metric space
is homeomorphic to a subset of the universal curve. One-dimensional is small inductive dimension
`1`. Such a space has covering dimension at most `1`, and the embedding is the one that G. Nöbeling
(1931) and W. Hurewicz (1933) obtain in `ℝ³`, followed by an increasing function of each
coordinate, in place of Menger's homologous systems of neighbourhoods. -/
theorem exists_isEmbedding_universalCurve (Y : Type) [MetricSpace Y] [CompactSpace Y]
    (hY : smallInductiveDimension Y = 1) : ∃ f : Y → universalCurve, IsEmbedding f := by
  have h : HasSmallInductiveDimensionLT Y (1 + 1) := smallInductiveDimension_le_iff.1 hY.le
  obtain ⟨f, hf⟩ := h.hasCoveringDimensionLE.exists_isEmbedding_mengerCurve
  exact ⟨_, (IsEmbedding.inclusion mengerCurve_subset_universalCurve).comp hf⟩

end External.Menger1926
