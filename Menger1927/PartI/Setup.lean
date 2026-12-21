module

public import ContinuumTheory

/-! # Part I: legs at a point of order `n`, and the neighbourhoods of a regular point

* `not_exists_leg_succ_of_hasOrder` (`I:at-most-n`, pp. 97-98): at a point of order `n` there are no
  `n + 1` arcs ending in it and otherwise disjoint.
* `IsMengerSequence` and `exists_isMengerSequence` (`I:setup`, p. 99): a regular point `p` has a
  sequence of open neighbourhoods `U k` contracting to `p`, with `closure (U (k + 1)) ⊆ U k`, whose
  frontiers `B k` have `n k` points, the frontier of every open neighbourhood of `p` inside `U k`
  having at least `n k` points; for a point of order `n` all `n k` equal `n`, for a point of order
  `ω` they increase to infinity.
* `annulus U k`: Menger's `R_k = closure (U k) \ U (k + 1)`.
-/

@[expose] public section

open Set Topology Filter

namespace Menger1927

variable {X : Type*} [MetricSpace X]

/-- (`I:at-most-n`, pp. 97-98) "Mehr als `n` im Punkte `p` endende und sonst fremde Teilbögen von `K`
existieren, falls `p` von `n`-ter Ordnung ist, sicher nicht": at a point of order `n` there is no
leg of `n + 1` arcs. The statement holds in every metric space, the curve `K` of the paper
included. -/
theorem not_exists_leg_succ_of_hasOrder {p : X} {n : ℕ} (hp : HasOrder p n) :
    ¬ ∃ L : Fin (n + 1) → Set X, IsLeg p L := by
  rintro ⟨L, hL, hdisj⟩
  choose q hq using hL
  -- A neighbourhood of `p` missing the other end points of the arcs.
  have hqp : ∀ i, q i ≠ p := fun i => (hq i).ne
  have hU : (range q)ᶜ ∈ 𝓝 p :=
    (Set.finite_range q).isClosed.isOpen_compl.mem_nhds fun ⟨i, hi⟩ => hqp i hi
  obtain ⟨V, hVo, hpV, hVU, hcard⟩ := hp.1 _ hU
  -- Each arc meets the frontier of `V`.
  have hmeet : ∀ i, (L i ∩ frontier V).Nonempty := by
    intro i
    by_contra hne
    rw [not_nonempty_iff_eq_empty] at hne
    have hsub : L i ⊆ V := by
      refine (hq i).isConnected.isPreconnected.subset_of_closure_inter_subset hVo
        ⟨p, (hq i).right_mem, hpV⟩ ?_
      intro x ⟨hxc, hxL⟩
      by_contra hxV
      have : x ∈ L i ∩ frontier V := ⟨hxL, by rw [hVo.frontier_eq]; exact ⟨hxc, hxV⟩⟩
      rw [hne] at this
      exact this
    exact hVU (hsub (hq i).left_mem) ⟨i, rfl⟩
  choose f hfL hfV using hmeet
  -- The points so chosen are distinct, since the arcs meet only in `p`, which is not on the
  -- frontier of the open set `V`.
  have hpf : ∀ i, f i ≠ p := fun i h => by
    have := hfV i
    rw [h, hVo.frontier_eq] at this
    exact this.2 hpV
  have hinj : Function.Injective f := by
    intro i j hij
    by_contra hne
    have : f i ∈ L i ∩ L j := ⟨hfL i, hij ▸ hfL j⟩
    rw [hdisj hne] at this
    exact hpf i this
  have hle : (range f).encard ≤ (frontier V).encard :=
    Set.encard_le_encard (range_subset_iff.2 hfV)
  rw [hinj.encard_range, ENat.card_eq_coe_fintype_card, Fintype.card_fin] at hle
  have := hle.trans hcard
  norm_cast at this
  omega

/-- The sequence of neighbourhoods of a regular point `p` of p. 99: open neighbourhoods `U k` of `p`
contracting to `p` (every neighbourhood of `p` contains all but finitely many of them), with
`closure (U (k + 1)) ⊆ U k`, whose frontiers `B_k = frontier (U k)` have `n k` points, while the
frontier of every open neighbourhood of `p` contained in `U k` has at least `n k` points. -/
structure IsMengerSequence (p : X) (U : ℕ → Set X) (n : ℕ → ℕ) : Prop where
  isOpen : ∀ k, IsOpen (U k)
  mem : ∀ k, p ∈ U k
  eventually_subset : ∀ W ∈ 𝓝 p, ∀ᶠ k in atTop, U k ⊆ W
  closure_subset : ∀ k, closure (U (k + 1)) ⊆ U k
  encard_frontier : ∀ k, (frontier (U k)).encard = n k
  le_encard_frontier : ∀ k V, IsOpen V → p ∈ V → V ⊆ U k → (n k : ℕ∞) ≤ (frontier V).encard

/-- Menger's `R_k = closure (U_k) - U_{k+1}` (p. 99). -/
def annulus (U : ℕ → Set X) (k : ℕ) : Set X :=
  closure (U k) \ U (k + 1)

/-- Inside a neighbourhood `W` of a regular point `p`, an open neighbourhood of `p` whose frontier is
finite and has the fewest points among the frontiers of the open neighbourhoods of `p` inside
`W`. -/
theorem exists_min_frontier {p : X} (hp : IsRegularPoint p) {W : Set X} (hW : W ∈ 𝓝 p) :
    ∃ V, IsOpen V ∧ p ∈ V ∧ V ⊆ W ∧ (frontier V).Finite ∧
      ∀ V', IsOpen V' → p ∈ V' → V' ⊆ W → (frontier V).encard ≤ (frontier V').encard := by
  classical
  have hex : ∃ n : ℕ, ∃ V, IsOpen V ∧ p ∈ V ∧ V ⊆ W ∧ (frontier V).encard = n := by
    obtain ⟨V, hVo, hpV, hVW, hfin⟩ := hp W hW
    exact ⟨_, V, hVo, hpV, hVW, hfin.cast_ncard_eq.symm⟩
  obtain ⟨V, hVo, hpV, hVW, hV⟩ := Nat.find_spec hex
  refine ⟨V, hVo, hpV, hVW, Set.finite_of_encard_eq_coe hV, fun V' hV'o hpV' hV'W => ?_⟩
  rw [hV]
  rcases (frontier V').finite_or_infinite with hfin | hinf
  · rw [← hfin.cast_ncard_eq]
    exact_mod_cast Nat.find_min' hex ⟨V', hV'o, hpV', hV'W, hfin.cast_ncard_eq.symm⟩
  · rw [hinf.encard_eq]
    exact le_top

/-- One step of the construction of p. 99: inside an open neighbourhood `U` of the regular point
`p`, a neighbourhood `W` of `p` in the ball of radius `1 / (k + 1)` whose closure lies in `U`, and
an open neighbourhood `V ⊆ W` of `p` with a frontier of fewest points among those inside `W`. -/
theorem exists_step {p : X} (hp : IsRegularPoint p) {U : Set X} (hU : IsOpen U) (hpU : p ∈ U)
    (k : ℕ) :
    ∃ W V, W ∈ 𝓝 p ∧ W ⊆ Metric.ball p (1 / (k + 1)) ∧ closure W ⊆ U ∧ IsOpen V ∧ p ∈ V ∧
      V ⊆ W ∧ (frontier V).Finite ∧
      ∀ V', IsOpen V' → p ∈ V' → V' ⊆ W → (frontier V).encard ≤ (frontier V').encard := by
  obtain ⟨ε, hε, hεU⟩ := Metric.isOpen_iff.1 hU p hpU
  set r : ℝ := min (ε / 2) (1 / (k + 1)) with hr
  have hr0 : 0 < r := lt_min (half_pos hε) (by positivity)
  refine ⟨Metric.ball p r, ?_⟩
  obtain ⟨V, hVo, hpV, hVW, hfin, hmin⟩ := exists_min_frontier hp (Metric.ball_mem_nhds p hr0)
  refine ⟨V, Metric.ball_mem_nhds p hr0, Metric.ball_subset_ball (min_le_right _ _), ?_, hVo,
    hpV, hVW, hfin, hmin⟩
  refine (Metric.closure_ball_subset_closedBall).trans fun x hx => hεU ?_
  rw [Metric.mem_closedBall] at hx
  rw [Metric.mem_ball]
  linarith [min_le_left (ε / 2) (1 / ((k : ℝ) + 1))]

/-- The sequence of neighbourhoods built by `exists_step`, starting inside the whole space. -/
noncomputable def stepSeq {p : X} (hp : IsRegularPoint p) : ℕ → {U : Set X // IsOpen U ∧ p ∈ U}
  | 0 => ⟨(exists_step hp isOpen_univ (mem_univ p) 0).choose_spec.choose,
      (exists_step hp isOpen_univ (mem_univ p) 0).choose_spec.choose_spec.2.2.2.1,
      (exists_step hp isOpen_univ (mem_univ p) 0).choose_spec.choose_spec.2.2.2.2.1⟩
  | k + 1 => ⟨(exists_step hp (stepSeq hp k).2.1 (stepSeq hp k).2.2 (k + 1)).choose_spec.choose,
      (exists_step hp (stepSeq hp k).2.1 (stepSeq hp k).2.2 (k + 1)).choose_spec.choose_spec.2.2.2.1,
      (exists_step hp (stepSeq hp k).2.1 (stepSeq hp k).2.2 (k + 1)).choose_spec.choose_spec.2.2.2.2.1⟩

/-- The properties of `stepSeq`: each `U k` lies in a neighbourhood `W k` of `p` inside the ball of
radius `1 / (k + 1)`, the closure of `W (k + 1)` lies in `U k`, the frontier of `U k` is finite and
has the fewest points among the frontiers of the open neighbourhoods of `p` inside `W k`. -/
theorem stepSeq_spec {p : X} (hp : IsRegularPoint p) (k : ℕ) :
    ∃ W, W ∈ 𝓝 p ∧ W ⊆ Metric.ball p (1 / (k + 1)) ∧
      (∀ j, k = j + 1 → closure W ⊆ (stepSeq hp j).1) ∧ (stepSeq hp k).1 ⊆ W ∧
      (frontier (stepSeq hp k).1).Finite ∧ ∀ V', IsOpen V' → p ∈ V' → V' ⊆ W →
        (frontier (stepSeq hp k).1).encard ≤ (frontier V').encard := by
  cases k with
  | zero =>
    obtain ⟨hW, hWb, -, -, -, hVW, hfin, hmin⟩ :=
      (exists_step hp isOpen_univ (mem_univ p) 0).choose_spec.choose_spec
    refine ⟨_, hW, by simpa using hWb, fun j hj => absurd hj (by omega), hVW, hfin, hmin⟩
  | succ k =>
    obtain ⟨hW, hWb, hcl, -, -, hVW, hfin, hmin⟩ :=
      (exists_step hp (stepSeq hp k).2.1 (stepSeq hp k).2.2 (k + 1)).choose_spec.choose_spec
    refine ⟨_, hW, by exact_mod_cast hWb, fun j hj => ?_, hVW, hfin, hmin⟩
    obtain rfl : k = j := by omega
    exact hcl

/-- A sequence with the properties of p. 99 is still one after dropping its first terms. -/
theorem IsMengerSequence.shift {p : X} {U : ℕ → Set X} {n : ℕ → ℕ} (h : IsMengerSequence p U n)
    (k₀ : ℕ) : IsMengerSequence p (fun k => U (k + k₀)) (fun k => n (k + k₀)) where
  isOpen k := h.isOpen _
  mem k := h.mem _
  eventually_subset W hW := (tendsto_add_atTop_nat k₀).eventually (h.eventually_subset W hW)
  closure_subset k := by simpa [add_right_comm] using h.closure_subset (k + k₀)
  encard_frontier k := h.encard_frontier _
  le_encard_frontier k V := h.le_encard_frontier _ V

/-- (`I:setup-order`, p. 99) "Ist `p` von der Ordnung `n`, dann bestehen fast alle `B_k` aus genau
`n` Punkten": for every sequence of neighbourhoods as on p. 99 at a point of order `n`, all but
finitely many frontiers have exactly `n` points. -/
theorem IsMengerSequence.eventually_eq_of_hasOrder {p : X} {U : ℕ → Set X} {n : ℕ → ℕ}
    (hU : IsMengerSequence p U n) {m : ℕ} (hm : HasOrder p m) : ∀ᶠ k in atTop, n k = m := by
  -- `n k ≤ m`: the order gives a neighbourhood inside `U k` with at most `m` frontier points.
  have hle : ∀ k, n k ≤ m := by
    intro k
    obtain ⟨V, hVo, hpV, hVU, hV⟩ := hm.1 (U k) ((hU.isOpen k).mem_nhds (hU.mem k))
    exact_mod_cast (hU.le_encard_frontier k V hVo hpV hVU).trans hV
  cases m with
  | zero => exact Filter.Eventually.of_forall fun k => Nat.le_zero.1 (hle k)
  | succ m =>
    -- `m + 1 ≤ n k` eventually: `p` is not of order at most `m`.
    have hnot := hm.2 m (Nat.lt_succ_self m)
    simp only [OrderLE, not_forall, not_exists, not_and, not_le] at hnot
    obtain ⟨W, hW, hWV⟩ := hnot
    filter_upwards [hU.eventually_subset W hW] with k hk
    have := hWV (U k) (hU.isOpen k) (hU.mem k) hk
    rw [hU.encard_frontier] at this
    exact le_antisymm (hle k) (by exact_mod_cast this)

/-- (`I:setup-omega`, p. 99) "Ist `p` von der Ordnung `ω` (von wachsender Ordnung), so ist
`n_{k+1} ≥ n_k`, `lim n_k = ∞`": for every sequence of neighbourhoods as on p. 99. The inequality
holds at every point, the limit at a point of order `ω`. -/
theorem IsMengerSequence.monotone_and_tendsto {p : X} {U : ℕ → Set X} {n : ℕ → ℕ}
    (hU : IsMengerSequence p U n) (hp : HasOrderOmega p) :
    Monotone n ∧ Tendsto n atTop atTop := by
  refine ⟨monotone_nat_of_le_succ fun k => ?_, Filter.tendsto_atTop.2 fun m => ?_⟩
  · have := hU.le_encard_frontier k (U (k + 1)) (hU.isOpen _) (hU.mem _)
      (subset_closure.trans (hU.closure_subset k))
    rw [hU.encard_frontier] at this
    exact_mod_cast this
  · have hnot := hp.2 m
    simp only [OrderLE, not_forall, not_exists, not_and, not_le] at hnot
    obtain ⟨W, hW, hWV⟩ := hnot
    filter_upwards [hU.eventually_subset W hW] with k hk
    have := hWV (U k) (hU.isOpen k) (hU.mem k) hk
    rw [hU.encard_frontier] at this
    exact_mod_cast this.le

/-- (`I:setup`, p. 99) Every point `p` of a regular curve has a sequence of neighbourhoods as on
p. 99. If `p` is of order `n`, the sequence may be taken with all frontiers of exactly `n` points
("wir können daher eine Folge ... annehmen, so dass alle `B_k` genau `n` Punkte enthalten",
which follows from `IsMengerSequence.eventually_eq_of_hasOrder` by dropping the first terms); if
`p` is of order `ω`, then `n k ≤ n (k + 1)` and `n k → ∞`, as for every such sequence
(`IsMengerSequence.monotone_and_tendsto`). -/
theorem exists_isMengerSequence (hX : IsRegularCurve X) (p : X) :
    ∃ (U : ℕ → Set X) (n : ℕ → ℕ), IsMengerSequence p U n ∧
      (∀ m, HasOrder p m → ∀ k, n k = m) ∧ (HasOrderOmega p → Monotone n ∧ Tendsto n atTop atTop) := by
  classical
  have hp : IsRegularPoint p := hX.2 p
  set U : ℕ → Set X := fun k => (stepSeq hp k).1 with hUdef
  set n : ℕ → ℕ := fun k => (frontier (U k)).ncard with hndef
  have hfin : ∀ k, (frontier (U k)).Finite := fun k => (stepSeq_spec hp k).choose_spec.2.2.2.2.1
  have hseq : IsMengerSequence p U n := by
    refine ⟨fun k => (stepSeq hp k).2.1, fun k => (stepSeq hp k).2.2, ?_, ?_, ?_, ?_⟩
    · intro W hW
      obtain ⟨ε, hε, hεW⟩ := Metric.mem_nhds_iff.1 hW
      obtain ⟨N, hN⟩ := exists_nat_one_div_lt hε
      refine Filter.eventually_atTop.2 ⟨N, fun k hk => ?_⟩
      obtain ⟨W', -, hW'b, -, hUW', -⟩ := stepSeq_spec hp k
      refine (hUW'.trans hW'b).trans ((Metric.ball_subset_ball ?_).trans hεW)
      have : (1 : ℝ) / (k + 1) ≤ 1 / (N + 1) :=
        one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.succ_le_succ hk)
      linarith
    · intro k
      obtain ⟨W', -, -, hcl, hUW', -⟩ := stepSeq_spec hp (k + 1)
      exact (closure_mono hUW').trans (hcl k rfl)
    · intro k
      exact (hfin k).cast_ncard_eq.symm
    · intro k V hVo hpV hVU
      obtain ⟨W', -, -, -, hUW', -, hmin⟩ := stepSeq_spec hp k
      rw [(hfin k).cast_ncard_eq]
      exact hmin V hVo hpV (hVU.trans hUW')
  -- `n k` is at most every number `m` of which `p` is of order at most `m`, and at least `m + 1`
  -- for large `k` when `p` is not of order at most `m`.
  have hle : ∀ m, OrderLE p m → ∀ k, n k ≤ m := by
    intro m hm k
    obtain ⟨W', hW', -, -, -, -, hmin⟩ := stepSeq_spec hp k
    obtain ⟨V, hVo, hpV, hVW, hV⟩ := hm W' hW'
    have := (hmin V hVo hpV hVW).trans hV
    rw [← (hfin k).cast_ncard_eq] at this
    exact_mod_cast this
  have hgt : ∀ m, ¬ OrderLE p m → ∀ᶠ k in atTop, m < n k := by
    intro m hm
    simp only [OrderLE, not_forall, not_exists, not_and, not_le] at hm
    obtain ⟨W, hW, hWV⟩ := hm
    filter_upwards [hseq.eventually_subset W hW] with k hk
    have := hWV (U k) ((stepSeq hp k).2.1) ((stepSeq hp k).2.2) hk
    rw [← (hfin k).cast_ncard_eq] at this
    exact_mod_cast this
  by_cases hord : ∃ m, HasOrder p m
  · obtain ⟨m, hm⟩ := hord
    -- From some index on, every frontier has exactly `m` points.
    obtain ⟨k₀, hk₀⟩ : ∃ k₀, ∀ k ≥ k₀, n k = m := by
      cases m with
      | zero => exact ⟨0, fun k _ => Nat.le_zero.1 (hle 0 hm.1 k)⟩
      | succ m =>
        obtain ⟨k₀, hk₀⟩ := Filter.eventually_atTop.1 (hgt m (hm.2 m (Nat.lt_succ_self m)))
        exact ⟨k₀, fun k hk => le_antisymm (hle _ hm.1 k) (hk₀ k hk)⟩
    refine ⟨fun k => U (k + k₀), fun k => n (k + k₀), hseq.shift k₀, fun m' hm' k => ?_,
      fun hω => absurd hω.2 fun h => h m hm.1⟩
    have hmm' : m = m' := by
      by_contra hne
      rcases Nat.lt_or_gt_of_ne hne with h | h
      · exact hm'.2 m h hm.1
      · exact hm.2 m' h hm'.1
    rw [← hmm']
    exact hk₀ _ (Nat.le_add_left _ _)
  · refine ⟨U, n, hseq, fun m hm => absurd ⟨m, hm⟩ hord, fun hω => ⟨?_, ?_⟩⟩
    · refine monotone_nat_of_le_succ fun k => ?_
      have := hseq.le_encard_frontier k (U (k + 1)) (hseq.isOpen _) (hseq.mem _)
        ((subset_closure).trans (hseq.closure_subset k))
      rw [hseq.encard_frontier] at this
      exact_mod_cast this
    · refine Filter.tendsto_atTop.2 fun m => ?_
      filter_upwards [hgt m (hω.2 m)] with k hk using hk.le

end Menger1927
