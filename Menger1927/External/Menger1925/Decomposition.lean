module

public import ContinuumTheory

/-! # Menger 1925: finite decompositions of a regular curve into small continua

K. Menger, *Grundzüge einer Theorie der Kurven*, Math. Ann. 95 (1925), 277-306, § 7, p. 300.

* Satz XX: "Damit das kompakte Kontinuum `K` eine reguläre Kurve sei, ist notwendig und
  hinreichend, daß `K` für jedes `ε > 0` Summe von endlich vielen Kontinua `< ε` sei, die zu je
  zweien höchstens endliche Durchschnitte haben." Menger 1927 uses its first half (pp. 102 and
  108), `exists_finite_decomposition`.
* Satz XXI: "Jede reguläre Kurve ist (so wie jede ihrer Teilkurven) zusammenhängend im kleinen".
  Menger 1927 uses it without citing it, on p. 100 and in applying Satz γ in the proof of Satz β,
  `locallyConnectedSpace_of_isRegularCurve`.
-/

@[expose] public section

open Set

namespace External.Menger1925

/-- (`ext:menger1925-decomposition`, Menger 1925, *Kurven*, Satz XX, p. 300, first half) Every
regular curve is, for every `ε > 0`, the union of
finitely many continua of diameter less than `ε`, any two of which have a finite intersection
("dass jede reguläre Kurve in endlich viele beliebig kleine Kontinua zerfällt, die zu je zweien
endliche Durchschnitte haben", Menger 1927, p. 108).

The proof is Menger's: finitely many open neighbourhoods `V_1, ..., V_n` of diameter less than `ε`
with finite frontiers cover the curve, and so do the closed sets
`D_i = closure V_i \ (V_1 ∪ ... ∪ V_{i-1})` (Menger, Satz XV, takes the closures of the sets
`V_i \ closure (V_1 ∪ ... ∪ V_{i-1})` instead; the sets `D_i` cover the curve at once). Two of them
meet inside the frontier of a `V_i`, a finite set; since they cover the curve, the frontier of each
consists of points it shares with the others, and is finite (Satz XVI c). By Hilfssatz B (boundary
bumping) each `D_i` has finitely many components, and these are the continua. The continua may be
single points, which Menger's are not; for a curve with more than one point,
`exists_finite_decomposition_of_nontrivial` drops them. -/
theorem exists_finite_decomposition {X : Type*} [MetricSpace X] (hX : IsRegularCurve X) {ε : ℝ}
    (hε : 0 < ε) :
    ∃ (m : ℕ) (C : Fin m → Set X), (∀ i, IsCompact (C i) ∧ IsConnected (C i) ∧
      Metric.diam (C i) < ε) ∧ (⋃ i, C i) = univ ∧ ∀ i j, i ≠ j → (C i ∩ C j).Finite := by
  obtain ⟨⟨hcpt, hconn, -⟩, hreg⟩ := hX
  -- Around every point, an open neighbourhood inside the ball of radius `ε / 3` with finite
  -- frontier; finitely many of them, `W 0, ..., W (n - 1)`, cover the curve.
  choose V hVo hxV hVb hVf using fun x : X =>
    hreg x _ (Metric.ball_mem_nhds x (by positivity : 0 < ε / 3))
  obtain ⟨t, ht⟩ := isCompact_univ.elim_finite_subcover V hVo
    (fun x _ => mem_iUnion.mpr ⟨x, hxV x⟩)
  set n := t.card
  let e : Fin n ≃ t := t.equivFin.symm
  set W : Fin n → Set X := fun i => V (e i) with hW
  have hWo : ∀ i, IsOpen (W i) := fun i => hVo _
  have hWf : ∀ i, (frontier (W i)).Finite := fun i => hVf _
  have hWcover : ∀ x, ∃ i, x ∈ W i := fun x => by
    obtain ⟨y, hy, hxy⟩ := mem_iUnion₂.mp (ht (mem_univ x))
    exact ⟨t.equivFin ⟨y, hy⟩, by simpa [hW, e] using hxy⟩
  -- The closed sets `D i = closure (W i) \ (W 0 ∪ ... ∪ W (i - 1))`.
  set D : Fin n → Set X := fun i => closure (W i) \ ⋃ (j) (_ : j < i), W j with hD
  have hDc : ∀ i, IsClosed (D i) := fun i =>
    isClosed_closure.sdiff (isOpen_iUnion fun j => isOpen_iUnion fun _ => hWo j)
  -- They cover the curve: a point lies in `D i` for the first `i` with `x ∈ W i`.
  have hDcover : ∀ x, ∃ i, x ∈ D i := fun x => by
    obtain ⟨i, hi, hmin⟩ := wellFounded_lt.has_min {i | x ∈ W i} (hWcover x)
    refine ⟨i, subset_closure hi, fun hx => ?_⟩
    obtain ⟨j, hji, hxj⟩ := mem_iUnion₂.mp hx
    exact hmin j hxj hji
  -- Two of them meet in a finite set, inside the frontier of the first one's `W`.
  have hDinter : ∀ i j, i < j → D i ∩ D j ⊆ frontier (W i) := by
    rintro i j hij x ⟨hxi, hxj⟩
    rw [(hWo i).frontier_eq]
    exact ⟨hxi.1, fun hx => hxj.2 (mem_iUnion₂.mpr ⟨i, hij, hx⟩)⟩
  have hDfin : ∀ i j, i ≠ j → (D i ∩ D j).Finite := fun i j hij => by
    rcases lt_or_gt_of_ne hij with h | h
    · exact (hWf i).subset (hDinter i j h)
    · exact (hWf j).subset (inter_comm (D i) (D j) ▸ hDinter j i h)
  -- Since they cover the curve, the frontier of each consists of points it shares with the
  -- others, and is finite (Satz XVI c).
  have hDfront : ∀ i, (frontier (D i)).Finite := by
    intro i
    refine (finite_iUnion fun j => finite_iUnion fun (hj : j ≠ i) =>
      hDfin i j (Ne.symm hj)).subset fun x hx => ?_
    have hxD : x ∈ D i := frontier_subset_iff_isClosed.mpr (hDc i) hx
    by_contra hxO
    refine hx.2 (mem_interior.mpr ⟨(⋃ (j) (_ : j ≠ i), D j)ᶜ, fun y hy => ?_,
      (isClosed_iUnion_of_finite fun j =>
        isClosed_iUnion_of_finite fun _ => hDc j).isOpen_compl, fun h => hxO ?_⟩)
    · obtain ⟨j, hj⟩ := hDcover y
      by_cases hji : j = i
      · exact hji ▸ hj
      · exact absurd (mem_iUnion₂.mpr ⟨j, hji, hj⟩) hy
    · obtain ⟨j, hji, hxj⟩ := mem_iUnion₂.mp h
      exact mem_iUnion₂.mpr ⟨j, hji, hxD, hxj⟩
  -- The pieces: the components of the `D i`, finitely many by Hilfssatz B.
  have : CompactSpace X := hcpt
  have : ConnectedSpace X := hconn
  set Pc : Set (Set X) := ⋃ i, {c | ∃ x ∈ D i, connectedComponentIn (D i) x = c} with hPc
  have hPcf : Pc.Finite := finite_iUnion fun i => (hDc i).finite_connectedComponentIn (hDfront i)
  obtain ⟨m, f, hf⟩ := hPcf.fin_embedding
  have hfmem : ∀ a, ∃ i, ∃ x ∈ D i, connectedComponentIn (D i) x = f a := fun a => by
    have : f a ∈ Pc := hf ▸ mem_range_self a
    exact mem_iUnion.mp this
  refine ⟨m, f, fun a => ?_, ?_, fun a b hab => ?_⟩
  · obtain ⟨i, x, hx, hfa⟩ := hfmem a
    rw [← hfa]
    refine ⟨((hDc i).isClosed_connectedComponentIn x).isCompact,
      isConnected_connectedComponentIn_iff.mpr hx, ?_⟩
    have hsub : connectedComponentIn (D i) x ⊆ Metric.closedBall (e i : X) (ε / 3) :=
      (connectedComponentIn_subset _ _).trans (sdiff_subset.trans
        (closure_minimal ((hVb _).trans Metric.ball_subset_closedBall) Metric.isClosed_closedBall))
    calc Metric.diam (connectedComponentIn (D i) x)
        ≤ Metric.diam (Metric.closedBall (e i : X) (ε / 3)) :=
          Metric.diam_mono hsub Metric.isBounded_closedBall
      _ ≤ 2 * (ε / 3) := Metric.diam_closedBall (by positivity)
      _ < ε := by linarith
  · refine eq_univ_of_forall fun x => ?_
    obtain ⟨i, hi⟩ := hDcover x
    have : connectedComponentIn (D i) x ∈ range f := hf ▸ mem_iUnion.mpr ⟨i, x, hi, rfl⟩
    obtain ⟨a, ha⟩ := this
    exact mem_iUnion.mpr ⟨a, ha ▸ mem_connectedComponentIn hi⟩
  · obtain ⟨i, x, hx, hfa⟩ := hfmem a
    obtain ⟨j, y, hy, hfb⟩ := hfmem b
    have hne : f a ≠ f b := fun h => hab (f.injective h)
    by_cases hij : i = j
    · -- Two distinct components of one set are disjoint.
      subst hij
      convert finite_empty
      refine eq_empty_iff_forall_notMem.mpr fun z ⟨hza, hzb⟩ => hne ?_
      rw [← hfa, ← hfb] at *
      rw [connectedComponentIn_eq hza, connectedComponentIn_eq hzb]
    · rw [← hfa, ← hfb]
      exact (hDfin i j hij).subset (inter_subset_inter (connectedComponentIn_subset _ _)
        (connectedComponentIn_subset _ _))

/-- (`ext:menger1925-locally-connected`, Menger 1925, *Kurven*, Satz XXI, p. 300) Every regular
curve is locally connected. -/
theorem locallyConnectedSpace_of_isRegularCurve {X : Type*} [MetricSpace X]
    (hX : IsRegularCurve X) : LocallyConnectedSpace X :=
  hX.locallyConnectedSpace

/-- (`ext:menger1925-decomposition-nontrivial`, Menger 1925, *Kurven*, Satz XX, p. 300, first half,
with Menger's continua of more than one point) A regular curve with more than one point is, for every `ε > 0`, the union of finitely many
continua with more than one point, of diameter less than `ε`, any two of which have a finite
intersection. The one-point pieces of `exists_finite_decomposition` are dropped: a point lying in
one-point pieces only would be isolated, which a connected space with two points has not. -/
theorem exists_finite_decomposition_of_nontrivial {X : Type*} [MetricSpace X]
    (hX : IsRegularCurve X) [Nontrivial X] {ε : ℝ} (hε : 0 < ε) :
    ∃ (m : ℕ) (C : Fin m → Set X), (∀ i, IsCompact (C i) ∧ IsConnected (C i) ∧ (C i).Nontrivial ∧
      Metric.diam (C i) < ε) ∧ (⋃ i, C i) = univ ∧ ∀ i j, i ≠ j → (C i ∩ C j).Finite := by
  classical
  obtain ⟨m, C, hC, hcov, hfin⟩ := exists_finite_decomposition hX hε
  haveI : ConnectedSpace X := hX.1.2.1
  -- Every point lies in a piece with more than one point.
  have hmem : ∀ x : X, ∃ i, x ∈ C i ∧ (C i).Nontrivial := by
    intro x
    by_contra hx
    push_neg at hx
    -- The pieces not containing `x` cover everything but `x`, so `{x}` is open.
    have hopen : IsOpen ({x} : Set X) := by
      have : ({x} : Set X) = (⋃ (i) (_ : x ∉ C i), C i)ᶜ := by
        ext y
        simp only [mem_singleton_iff, mem_compl_iff, mem_iUnion, not_exists, not_and]
        constructor
        · rintro rfl i hi hxi
          exact hi hxi
        · intro hy
          obtain ⟨i, hi⟩ := mem_iUnion.1 (hcov ▸ mem_univ y : y ∈ ⋃ i, C i)
          by_contra hxy
          by_cases hxi : x ∈ C i
          · exact hxy (hx i hxi hi hxi)
          · exact hy i hxi hi
      rw [this]
      exact (isClosed_iUnion_of_finite fun i =>
        isClosed_iUnion_of_finite fun _ => (hC i).1.isClosed).isOpen_compl
    obtain ⟨y, hy⟩ := exists_ne x
    have := (isClopen_iff.1 ⟨isClosed_singleton, hopen⟩).resolve_left (singleton_nonempty x).ne_empty
    exact hy (by simpa using (this ▸ mem_univ y : y ∈ ({x} : Set X)))
  -- Index the pieces with more than one point by `Fin m'`.
  set ι := {i : Fin m // (C i).Nontrivial}
  let e := Fintype.equivFin ι
  refine ⟨Fintype.card ι, fun j => C (e.symm j).1, fun j => ⟨(hC _).1, (hC _).2.1, (e.symm j).2,
    (hC _).2.2⟩, ?_, fun j j' hjj' => hfin _ _ fun h => hjj' (e.symm.injective (Subtype.ext h))⟩
  refine eq_univ_of_forall fun x => ?_
  obtain ⟨i, hxi, hi⟩ := hmem x
  exact mem_iUnion.2 ⟨e ⟨i, hi⟩, by simpa using hxi⟩

end External.Menger1925
