module

public import ContinuumTheory.Continuum.NestedIntersection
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

* `carpet_universal` is the theorem: the carpet is a plane curve (`isCompact_carpet`,
  `isConnected_carpet`, `interior_carpet`), and it contains a topological image of every plane
  curve.

The embedding is Sierpiński's. For a plane curve `K` he divides a square around `K` by lines
parallel to its sides, first into nine rectangles, then each of these into nine, and so on, so that
the innermost rectangle of each division misses `K`; the increasing correspondence between these
lines and those of the carpet's squares, in each of the two coordinates, extends to a homeomorphism
of the plane, which maps `K` into the carpet. He asks that the interior of the innermost rectangle
miss `K`, and here the closed rectangle does. The construction of the lines and of the homeomorphism
is `exists_orderIso_forall_exists_notMem_middle` of the package ContinuumTheory, which uses of `K`
only that it is compact and without interior points; a point of the unit square that lies in none of
the closed innermost squares is in the carpet (`mem_carpet_of_forall_exists_notMem`).

That the carpet is a plane curve is evident to Sierpiński. The set left at the `n`-th step is
connected by induction on `n`: it consists of eight copies of the set of the step before, reduced
to a third and placed in a ring, and two neighbours in the ring share a corner. The carpet is the
intersection of these compact connected sets. It has no interior points, since each of its points is
a limit of centres of removed squares.
-/

@[expose] public section

open Set Topology

namespace External.Sierpinski1916

/-- The digits `d ∈ {0, 1, 2}²` of the subsquares kept at each step: all but `(1, 1)`. -/
def keptDigits : Finset (Fin 2 → Fin 3) :=
  Finset.univ.filter fun d => d ≠ fun _ => 1

/-- The coordinate `i` of the lower corner of the square with address `w` in the `n`-th ternary
subdivision of the unit square: `∑_{k < n} w k i / 3^(k+1)`. -/
noncomputable def corner {n : ℕ} (w : Fin n → Fin 2 → Fin 3) (i : Fin 2) : ℝ :=
  ∑ k : Fin n, ((w k i : ℕ) : ℝ) / 3 ^ ((k : ℕ) + 1)

/-- The closed square of side `3⁻ⁿ` with address `w`. -/
def square {n : ℕ} (w : Fin n → Fin 2 → Fin 3) : Set (EuclideanSpace ℝ (Fin 2)) :=
  {x | ∀ i, corner w i ≤ x i ∧ x i ≤ corner w i + (3 ^ n : ℝ)⁻¹}

/-- The squares kept at the `n`-th step. -/
def squares (n : ℕ) : Set (Set (EuclideanSpace ℝ (Fin 2))) :=
  {C | ∃ w : Fin n → Fin 2 → Fin 3, (∀ k, w k ∈ keptDigits) ∧ C = square w}

/-- Sierpiński's curve: the intersection over `n ≥ 1` of the unions of the squares kept at the
`n`-th step. -/
def carpet : Set (EuclideanSpace ℝ (Fin 2)) :=
  ⋂ n : ℕ, ⋃₀ squares (n + 1)

/-! ### The squares -/

/-- The corner of a square of step `n + 1`, from the square of step `n` that contains it. -/
theorem corner_succ {n : ℕ} (w : Fin (n + 1) → Fin 2 → Fin 3) (i : Fin 2) :
    corner w i = corner (Fin.init w) i + ((w (Fin.last n) i : ℕ) : ℝ) / 3 ^ (n + 1) := by
  simp only [corner, Fin.sum_univ_castSucc, Fin.val_castSucc, Fin.val_last, Fin.init]

/-- The corner of a square of step `n + 1`, from the corner of its copy in the unit square. -/
theorem corner_succ' {n : ℕ} (w : Fin (n + 1) → Fin 2 → Fin 3) (i : Fin 2) :
    corner w i = (corner (Fin.tail w) i + ((w 0 i : ℕ) : ℝ)) / 3 := by
  simp only [corner, Fin.sum_univ_succ, Fin.val_zero, Fin.val_succ, Fin.tail, zero_add, pow_one]
  rw [add_comm, add_div, Finset.sum_div]
  congr 1
  exact Finset.sum_congr rfl fun k _ => by rw [pow_succ _ ((k : ℕ) + 1), div_div]

/-- The coordinates of the corners of the squares of step `n` are multiples of `3⁻ⁿ`. -/
theorem exists_corner_eq {n : ℕ} (w : Fin n → Fin 2 → Fin 3) (i : Fin 2) :
    ∃ k : ℕ, corner w i = k / 3 ^ n := by
  induction n with
  | zero => exact ⟨0, by simp only [corner, Finset.univ_eq_empty, Finset.sum_empty, Nat.cast_zero,
      zero_div]⟩
  | succ n ih =>
    obtain ⟨k, hk⟩ := ih (Fin.init w)
    refine ⟨3 * k + (w (Fin.last n) i : ℕ), ?_⟩
    rw [corner_succ, hk]
    push_cast
    rw [add_div, pow_succ' (3 : ℝ) n, mul_div_mul_left _ _ three_ne_zero]

/-- The only square of step `0` is the unit square. -/
theorem mem_square_zero (w : Fin 0 → Fin 2 → Fin 3) (x : EuclideanSpace ℝ (Fin 2)) :
    x ∈ square w ↔ ∀ i, x i ∈ Icc 0 1 := by
  simp only [square, corner, Finset.univ_eq_empty, Finset.sum_empty, pow_zero, inv_one, zero_add,
    mem_ofPred_eq, mem_Icc]

theorem isCompact_square {n : ℕ} (w : Fin n → Fin 2 → Fin 3) : IsCompact (square w) := by
  have h : square w = PiLp.homeomorph 2 (fun _ : Fin 2 => ℝ) ⁻¹'
      univ.pi fun i => Icc (corner w i) (corner w i + (3 ^ n : ℝ)⁻¹) := by
    ext x
    exact ⟨fun hx i _ => hx i, fun hx i => hx i (mem_univ i)⟩
  rw [h, Homeomorph.isCompact_preimage]
  exact isCompact_univ_pi fun _ => isCompact_Icc

/-- The set left at the `n`-th step is compact. -/
theorem isCompact_sUnion_squares (n : ℕ) : IsCompact (⋃₀ squares n) := by
  refine Set.Finite.isCompact_sUnion ((finite_range (square (n := n))).subset ?_) ?_
  · rintro _ ⟨w, -, rfl⟩
    exact mem_range_self w
  · rintro _ ⟨w, -, rfl⟩
    exact isCompact_square w

/-- Each step leaves a subset of what the step before left. -/
theorem sUnion_squares_succ_subset (n : ℕ) : ⋃₀ squares (n + 1) ⊆ ⋃₀ squares n := by
  rintro x ⟨_, ⟨w, hw, rfl⟩, hx⟩
  refine ⟨_, ⟨Fin.init w, fun k => hw k.castSucc, rfl⟩, fun i => ?_⟩
  have h := hx i
  have h₃ : (3 ^ n : ℝ)⁻¹ = 3 / 3 ^ (n + 1) := by
    rw [pow_succ', ← div_div, div_self three_ne_zero, one_div]
  have hd : ((w (Fin.last n) i : ℕ) : ℝ) ≤ 2 := by
    exact_mod_cast Nat.lt_succ_iff.1 (w (Fin.last n) i).2
  rw [corner_succ] at h
  rw [h₃]
  have hpos : (0 : ℝ) < 3 ^ (n + 1) := by positivity
  constructor
  · exact (le_add_of_nonneg_right (by positivity)).trans h.1
  · refine h.2.trans ?_
    rw [add_assoc, ← one_div, ← add_div]
    gcongr
    linarith

theorem carpet_subset_sUnion_squares (n : ℕ) : carpet ⊆ ⋃₀ squares n := fun _ hx =>
  sUnion_squares_succ_subset n (mem_iInter.1 hx n)

/-- The carpet is compact. -/
theorem isCompact_carpet : IsCompact carpet :=
  (isCompact_sUnion_squares 1).of_isClosed_subset
    (isClosed_iInter fun n => (isCompact_sUnion_squares (n + 1)).isClosed) (iInter_subset _ 0)

/-! ### The carpet is connected -/

/-- The map that reduces the unit square to its subsquare with digits `d`. -/
noncomputable def reduce (d : Fin 2 → Fin 3) (x : EuclideanSpace ℝ (Fin 2)) :
    EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 fun i => (x i + ((d i : ℕ) : ℝ)) / 3

theorem reduce_apply (d : Fin 2 → Fin 3) (x : EuclideanSpace ℝ (Fin 2)) (i : Fin 2) :
    reduce d x i = (x i + ((d i : ℕ) : ℝ)) / 3 := rfl

theorem continuous_reduce (d : Fin 2 → Fin 3) : Continuous (reduce d) := by
  unfold reduce
  fun_prop

/-- The set left at the step `n + 1` is made of the reduced copies of the set left at the
step `n`. -/
theorem sUnion_squares_succ (n : ℕ) :
    ⋃₀ squares (n + 1) = ⋃ d ∈ keptDigits, reduce d '' ⋃₀ squares n := by
  have h₃ : (3 ^ (n + 1) : ℝ)⁻¹ = (3 ^ n : ℝ)⁻¹ / 3 := by
    rw [pow_succ, mul_inv, div_eq_mul_inv]
  ext x
  constructor
  · rintro ⟨_, ⟨w, hw, rfl⟩, hx⟩
    refine mem_iUnion₂.2 ⟨w 0, hw 0, WithLp.toLp 2 fun i => 3 * x i - ((w 0 i : ℕ) : ℝ),
      ⟨_, ⟨Fin.tail w, fun k => hw k.succ, rfl⟩, fun i => ?_⟩, ?_⟩
    · have h := hx i
      rw [corner_succ', h₃] at h
      constructor <;> simp only [] <;> linarith [h.1, h.2]
    · ext i
      rw [reduce_apply]
      simp only []
      ring
  · intro hx
    obtain ⟨d, hd, y, ⟨_, ⟨w, hw, rfl⟩, hy⟩, rfl⟩ := mem_iUnion₂.1 hx
    refine ⟨_, ⟨Fin.cons d w, fun k => ?_, rfl⟩, fun i => ?_⟩
    · refine Fin.cases ?_ (fun k => ?_) k
      · exact hd
      · exact hw k
    · rw [corner_succ', Fin.tail_cons, Fin.cons_zero, reduce_apply, h₃]
      constructor <;> linarith [(hy i).1, (hy i).2]

/-- The kept digits, in the order in which their squares form a ring; the last one is repeated. -/
def ringDigits : ℕ → Fin 2 → Fin 3
  | 0 => ![0, 0]
  | 1 => ![1, 0]
  | 2 => ![2, 0]
  | 3 => ![2, 1]
  | 4 => ![2, 2]
  | 5 => ![1, 2]
  | 6 => ![0, 2]
  | _ => ![0, 1]

theorem exists_ringDigits_eq {d : Fin 2 → Fin 3} (hd : d ∈ keptDigits) : ∃ k, ringDigits k = d := by
  have key : ∀ a b : Fin 3, ¬(a = 1 ∧ b = 1) →
      ∃ k : Fin 8, ringDigits k 0 = a ∧ ringDigits k 1 = b := by decide
  obtain ⟨k, h₀, h₁⟩ := key (d 0) (d 1) fun h => (Finset.mem_filter.1 hd).2 (by
    funext i; fin_cases i; exacts [h.1, h.2])
  exact ⟨k, by funext i; fin_cases i; exacts [h₀, h₁]⟩

theorem ringDigits_add_seven (k : ℕ) : ringDigits (k + 7) = ![0, 1] := rfl

theorem ringDigits_mem (k : ℕ) : ringDigits k ∈ keptDigits := by
  have key : ∀ k : Fin 7, ¬(ringDigits k 0 = 1 ∧ ringDigits k 1 = 1) := by decide
  refine Finset.mem_filter.2 ⟨Finset.mem_univ _, fun h => ?_⟩
  obtain hk | hk := lt_or_ge k 7
  · exact key ⟨k, hk⟩ ⟨congrFun h 0, congrFun h 1⟩
  · obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le' hk
    rw [ringDigits_add_seven] at h
    exact absurd (congrFun h 0) (by decide)

/-- Two consecutive squares of the ring have digits that differ by at most one. -/
theorem ringDigits_le (k : ℕ) (i : Fin 2) :
    (ringDigits k i : ℕ) ≤ ringDigits (k + 1) i + 1 ∧
      (ringDigits (k + 1) i : ℕ) ≤ ringDigits k i + 1 := by
  have key : ∀ (k : Fin 7) (i : Fin 2), (ringDigits k i : ℕ) ≤ ringDigits (k + 1 : ℕ) i + 1 ∧
      (ringDigits (k + 1 : ℕ) i : ℕ) ≤ ringDigits k i + 1 := by decide
  obtain hk | hk := lt_or_ge k 7
  · exact key ⟨k, hk⟩ i
  · obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le' hk
    rw [add_right_comm j 7 1, ringDigits_add_seven, ringDigits_add_seven]
    exact ⟨Nat.le_succ _, Nat.le_succ _⟩

/-- The reduced copies of a set that contains the vertices of the unit square meet, if their digits
differ by at most one in each coordinate: they share a vertex. -/
theorem nonempty_reduce_inter_reduce {A : Set (EuclideanSpace ℝ (Fin 2))}
    (hA : ∀ c : EuclideanSpace ℝ (Fin 2), (∀ i, c i = 0 ∨ c i = 1) → c ∈ A) {d e : Fin 2 → Fin 3}
    (h : ∀ i, (d i : ℕ) ≤ e i + 1 ∧ (e i : ℕ) ≤ d i + 1) :
    (reduce d '' A ∩ reduce e '' A).Nonempty := by
  have hex : ∀ i, ∃ s t : ℝ, (s = 0 ∨ s = 1) ∧ (t = 0 ∨ t = 1) ∧
      s + ((d i : ℕ) : ℝ) = t + ((e i : ℕ) : ℝ) := fun i => by
    obtain he | he | he : (d i : ℕ) = e i ∨ (d i : ℕ) = e i + 1 ∨ (e i : ℕ) = d i + 1 := by
      have := h i
      omega
    · exact ⟨0, 0, .inl rfl, .inl rfl, by rw [he]⟩
    · exact ⟨0, 1, .inl rfl, .inr rfl, by rw [he]; push_cast; ring⟩
    · exact ⟨1, 0, .inr rfl, .inl rfl, by rw [he]; push_cast; ring⟩
  choose s t hs ht hst using hex
  refine ⟨reduce d (WithLp.toLp 2 s), ⟨_, hA _ hs, rfl⟩, WithLp.toLp 2 t, hA _ ht, ?_⟩
  ext i
  rw [reduce_apply, reduce_apply]
  exact congrArg (· / 3) (hst i).symm

/-- The set left at each step is connected and contains the vertices of the unit square. -/
theorem isConnected_sUnion_squares (n : ℕ) : IsConnected (⋃₀ squares n) ∧
    ∀ c : EuclideanSpace ℝ (Fin 2), (∀ i, c i = 0 ∨ c i = 1) → c ∈ ⋃₀ squares n := by
  induction n with
  | zero =>
    have h : ⋃₀ squares 0 = PiLp.homeomorph 2 (fun _ : Fin 2 => ℝ) ⁻¹'
        univ.pi fun _ => Icc (0 : ℝ) 1 := by
      ext x
      constructor
      · rintro ⟨_, ⟨w, -, rfl⟩, hx⟩ i -
        exact (mem_square_zero w x).1 hx i
      · exact fun hx => ⟨_, ⟨fun k => k.elim0, fun k => k.elim0, rfl⟩,
          (mem_square_zero _ x).2 fun i => hx i (mem_univ i)⟩
    rw [h]
    refine ⟨(Homeomorph.isConnected_preimage _).2
      (isConnected_univ_pi.2 fun _ => isConnected_Icc zero_le_one), fun c hc i _ => ?_⟩
    change c i ∈ Icc (0 : ℝ) 1
    obtain hi | hi := hc i <;> rw [hi]
    · exact left_mem_Icc.2 zero_le_one
    · exact right_mem_Icc.2 zero_le_one
  | succ n ih =>
    have h : ⋃₀ squares (n + 1) = ⋃ k, reduce (ringDigits k) '' ⋃₀ squares n := by
      rw [sUnion_squares_succ]
      refine Subset.antisymm (iUnion₂_subset fun d hd => ?_) (iUnion_subset fun k => ?_)
      · obtain ⟨k, rfl⟩ := exists_ringDigits_eq hd
        exact subset_iUnion (fun k => reduce (ringDigits k) '' ⋃₀ squares n) k
      · exact subset_iUnion₂ (s := fun d (_ : d ∈ keptDigits) => reduce d '' ⋃₀ squares n) _
          (ringDigits_mem k)
    refine ⟨?_, fun c hc => ?_⟩
    · rw [h]
      exact IsConnected.iUnion_of_chain
        (fun k => ih.1.image _ (continuous_reduce _).continuousOn)
        fun k => nonempty_reduce_inter_reduce ih.2 (ringDigits_le k)
    · rw [sUnion_squares_succ]
      have hd : ∀ i, ∃ d : Fin 3, d ≠ 1 ∧ c i + ((d : ℕ) : ℝ) = 3 * c i := fun i => by
        obtain hi | hi := hc i
        · exact ⟨0, by decide, by rw [hi, Fin.val_zero, Nat.cast_zero]; ring⟩
        · exact ⟨2, by decide, by rw [hi, Fin.val_two, Nat.cast_ofNat]; ring⟩
      choose d hd₁ hd using hd
      refine mem_iUnion₂.2 ⟨d, Finset.mem_filter.2 ⟨Finset.mem_univ _, fun h =>
        hd₁ 0 (congrFun h 0)⟩, c, ih.2 c hc, ?_⟩
      ext i
      rw [reduce_apply, hd, mul_div_cancel_left₀ _ three_ne_zero]

/-- The carpet is connected. -/
theorem isConnected_carpet : IsConnected carpet :=
  isConnected_iInter_of_directed
    (antitone_nat_of_succ_le fun n => sUnion_squares_succ_subset (n + 1)).directed_ge
    (fun n => isCompact_sUnion_squares (n + 1)) fun n => (isConnected_sUnion_squares (n + 1)).1

/-! ### The carpet has no interior points -/

/-- The centre of a square of step `n` is removed at the step `n + 1`. -/
theorem center_notMem {n : ℕ} (w : Fin n → Fin 2 → Fin 3) {c : EuclideanSpace ℝ (Fin 2)}
    (hc : ∀ i, c i = corner w i + (3 ^ n : ℝ)⁻¹ / 2) : c ∉ ⋃₀ squares (n + 1) := by
  rintro ⟨_, ⟨v, hv, rfl⟩, hcv⟩
  refine (Finset.mem_filter.1 (hv (Fin.last n))).2 (funext fun i => ?_)
  obtain ⟨k, hk⟩ := exists_corner_eq w i
  obtain ⟨l, hl⟩ := exists_corner_eq (Fin.init v) i
  have hpos : (0 : ℝ) < (3 ^ (n + 1) : ℝ)⁻¹ := by positivity
  have h₃ : (3 ^ n : ℝ)⁻¹ = 3 * (3 ^ (n + 1) : ℝ)⁻¹ := by
    rw [pow_succ', mul_inv, mul_inv_cancel_left₀ three_ne_zero]
  have h := hcv i
  rw [corner_succ, hc, hk, hl, div_eq_mul_inv, div_eq_mul_inv, div_eq_mul_inv, h₃] at h
  have h₁ : (2 * (3 * l + (v (Fin.last n) i : ℕ)) : ℝ) ≤ 2 * (3 * k) + 3 :=
    le_of_mul_le_mul_right (by linarith [h.1]) hpos
  have h₂ : (2 * (3 * k) + 3 : ℝ) ≤ 2 * (3 * l + (v (Fin.last n) i : ℕ)) + 2 :=
    le_of_mul_le_mul_right (by linarith [h.2]) hpos
  have h₁' : 2 * (3 * l + (v (Fin.last n) i : ℕ)) ≤ 2 * (3 * k) + 3 := by exact_mod_cast h₁
  have h₂' : 2 * (3 * k) + 3 ≤ 2 * (3 * l + (v (Fin.last n) i : ℕ)) + 2 := by exact_mod_cast h₂
  have hlt := (v (Fin.last n) i).2
  exact Fin.ext (by rw [Fin.val_one]; omega)

/-- The carpet has no interior points. -/
theorem interior_carpet : interior carpet = ∅ := by
  refine not_nonempty_iff_eq_empty.1 fun ⟨x, hx⟩ => ?_
  have hw : ∀ n, ∃ w : Fin n → Fin 2 → Fin 3, x ∈ square w := fun n => by
    obtain ⟨_, ⟨w, -, rfl⟩, h⟩ := carpet_subset_sUnion_squares n (interior_subset hx)
    exact ⟨w, h⟩
  choose w hw using hw
  -- the centres of the squares that contain `x` converge to `x`
  let c : ℕ → EuclideanSpace ℝ (Fin 2) := fun n =>
    WithLp.toLp 2 fun i => corner (w n) i + (3 ^ n : ℝ)⁻¹ / 2
  have hpow : Filter.Tendsto (fun n : ℕ => (3 ^ n : ℝ)⁻¹) Filter.atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp (tendsto_pow_atTop_atTop_of_one_lt (by norm_num))
  have hc : Filter.Tendsto c Filter.atTop (𝓝 x) := by
    refine ((PiLp.homeomorph 2 (fun _ : Fin 2 => ℝ)).isInducing.tendsto_nhds_iff).2
      (tendsto_pi_nhds.2 fun i => ?_)
    refine tendsto_iff_dist_tendsto_zero.2 (squeeze_zero (fun _ => dist_nonneg) (fun n => ?_) hpow)
    have h := hw n i
    have hpos : (0 : ℝ) < (3 ^ n : ℝ)⁻¹ := by positivity
    change dist (corner (w n) i + (3 ^ n : ℝ)⁻¹ / 2) (x i) ≤ (3 ^ n : ℝ)⁻¹
    rw [Real.dist_eq, abs_le]
    constructor <;> linarith [h.1, h.2]
  obtain ⟨n, hn⟩ := (hc.eventually_mem (isOpen_interior.mem_nhds hx)).exists
  exact center_notMem (w n) (fun _ => rfl)
    (carpet_subset_sUnion_squares (n + 1) (interior_subset hn))

/-! ### The embedding -/

/-- A point of the unit square that lies in none of the closed squares in the middle of the squares
of a subdivision is a point of the carpet. -/
theorem mem_carpet_of_forall_exists_notMem {x : EuclideanSpace ℝ (Fin 2)}
    (hx : ∀ i, x i ∈ Icc 0 1)
    (h : ∀ (n : ℕ) (k : Fin 2 → ℤ),
      ∃ i, x i ∉ Icc ((3 * k i + 1) / 3 ^ (n + 1) : ℝ) ((3 * k i + 2) / 3 ^ (n + 1))) :
    x ∈ carpet := by
  have key : ∀ n, ∃ w : Fin n → Fin 2 → Fin 3, (∀ k, w k ∈ keptDigits) ∧ x ∈ square w := by
    intro n
    induction n with
    | zero =>
      exact ⟨fun k => k.elim0, fun k => k.elim0, (mem_square_zero _ x).2 hx⟩
    | succ n ih =>
      obtain ⟨w, hw, hxw⟩ := ih
      have hpos : (0 : ℝ) < (3 ^ (n + 1) : ℝ)⁻¹ := by positivity
      have h₃ : (3 ^ n : ℝ)⁻¹ = 3 * (3 ^ (n + 1) : ℝ)⁻¹ := by
        rw [pow_succ', mul_inv, mul_inv_cancel_left₀ three_ne_zero]
      -- the third of the side of the square that contains the coordinate of `x`
      have hd : ∀ i, ∃ d : Fin 3, corner w i + ((d : ℕ) : ℝ) * (3 ^ (n + 1) : ℝ)⁻¹ ≤ x i ∧
          x i ≤ corner w i + (((d : ℕ) : ℝ) + 1) * (3 ^ (n + 1) : ℝ)⁻¹ := fun i => by
        have hi := hxw i
        rw [h₃] at hi
        obtain h₁ | h₁ := le_total (x i) (corner w i + (3 ^ (n + 1) : ℝ)⁻¹)
        · exact ⟨0, by rw [Fin.val_zero, Nat.cast_zero]; constructor <;> linarith⟩
        obtain h₂ | h₂ := le_total (x i) (corner w i + 2 * (3 ^ (n + 1) : ℝ)⁻¹)
        · exact ⟨1, by rw [Fin.val_one, Nat.cast_one]; constructor <;> linarith⟩
        · exact ⟨2, by rw [Fin.val_two, Nat.cast_ofNat]; constructor <;> linarith⟩
      choose d hd using hd
      refine ⟨Fin.snoc w d, fun k => ?_, fun i => ?_⟩
      · refine Fin.lastCases ?_ (fun k => ?_) k
        · rw [Fin.snoc_last]
          refine Finset.mem_filter.2 ⟨Finset.mem_univ _, fun h1 => ?_⟩
          choose k hk using exists_corner_eq w
          obtain ⟨i, hi⟩ := h n fun i => k i
          refine hi ?_
          have hdi := hd i
          have hk' : corner w i = 3 * k i * (3 ^ (n + 1) : ℝ)⁻¹ := by
            rw [hk, div_eq_mul_inv, h₃]; ring
          rw [h1, hk', Fin.val_one, Nat.cast_one] at hdi
          rw [Int.cast_natCast, div_eq_mul_inv, div_eq_mul_inv]
          constructor <;> linarith [hdi.1, hdi.2]
        · rw [Fin.snoc_castSucc]
          exact hw k
      · rw [corner_succ, Fin.init_snoc, Fin.snoc_last, div_eq_mul_inv]
        constructor <;> linarith [(hd i).1, (hd i).2]
  refine mem_iInter.2 fun n => ?_
  obtain ⟨w, hw, hxw⟩ := key (n + 1)
  exact ⟨_, ⟨w, hw, rfl⟩, hxw⟩

/-- **Theorem** (`II:sierpinski1916`, p. 106; Sierpiński 1916). The carpet is a plane continuum
without interior points, and every plane continuum without interior points (every plane curve) is
homeomorphic to a subset of it. A continuum is a compact connected set. -/
theorem carpet_universal :
    (IsCompact carpet ∧ IsConnected carpet ∧ interior carpet = ∅) ∧
      ∀ K : Set (EuclideanSpace ℝ (Fin 2)), IsCompact K → IsConnected K → interior K = ∅ →
        ∃ f : K → carpet, IsEmbedding f := by
  refine ⟨⟨isCompact_carpet, isConnected_carpet, interior_carpet⟩, fun K hK _ hK' => ?_⟩
  let h := PiLp.homeomorph 2 (fun _ : Fin 2 => ℝ)
  obtain ⟨φ, hφ, hmid⟩ := exists_orderIso_forall_exists_notMem_middle (hK.image h.continuous)
    (by rw [← h.image_interior, hK', image_empty])
  let Φ := (h.trans (Homeomorph.piOrderIso φ)).trans h.symm
  have hΦ : ∀ x : K, Φ x ∈ carpet := fun x => mem_carpet_of_forall_exists_notMem
    (hφ (h x) (mem_image_of_mem h x.2)) (hmid (h x) (mem_image_of_mem h x.2))
  exact ⟨fun x => ⟨Φ x, hΦ x⟩, (Φ.isEmbedding.comp .subtypeVal).codRestrict carpet hΦ⟩

end External.Sierpinski1916
