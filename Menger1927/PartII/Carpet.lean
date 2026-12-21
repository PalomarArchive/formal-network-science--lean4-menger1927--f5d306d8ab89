module

public import Menger1927.External.Frechet.PlaneSets
public import Menger1927.External.Moore1925.Decomposition
public import Menger1927.External.Sierpinski1916.Carpet
public import Menger1927.PartII.CarpetSquares
public import Menger1927.PartII.Defs
public import Menger1927.PartII.EmptyInterior
public import Menger1927.PartII.Ternary
public import Mathlib.Topology.GDelta.Basic

/-! # Part II (pp. 106-107): the Sierpiński carpet contains every plane set without interior points

Sierpiński's curve contains every plane curve (Sierpiński 1916, `External.Sierpinski1916`); the
paper shows that it contains a topological image of every plane set without interior points. The
proof sketch:

1. every plane set without interior points lies in the complement of a countable dense subset of
   the plane (`carpet_reduction`, `II:carpet-reduction`);
2. all complements of countable dense subsets of the plane are homeomorphic (Fréchet,
   `External.Frechet`), so that it is enough to find in the carpet a subset homeomorphic to one of
   them;
3. the `G_δ` set `M` lies in the carpet (`carpetM_isGδ`, `II:carpet-M`);
4. following Vietoris, the points of `M` and the closed squares removed to form it make an upper
   semicontinuous decomposition of the open square into bounded continua that do not separate the
   plane (`carpetDecomposition_isUpperSemicontinuous`, `II:carpet-usc`), whose decomposition space
   is therefore homeomorphic to the plane (Moore 1925, `External.Moore1925`;
   `carpetDecomposition_homeomorph_plane`, `II:carpet-moore`);
5. under such a homeomorphism the squares go to a countable dense set ("man zeigt leicht";
   `carpetSquareClasses_countable_dense`, `II:carpet-dense`), and `M` goes onto its complement
   (`carpetM_embedding`, `II:carpet-M-image`), so that `M` is homeomorphic to the complement of a
   countable dense subset of the plane (`carpetM_homeomorph`, `II:carpet-M-homeo`).

The construction of the carpet as the paper describes it, removing the innermost subsquare of each
square without its boundary, leaves after `n` steps the union `carpetStep n` of the closed squares
of the `n`-th step (`carpetStepPaper_eq`, `II:carpet-construction`).

The plane is `EuclideanSpace ℝ (Fin 2)`; a topological image of `A` in the carpet is a topological
embedding of `A` into it; a set without interior point is a set with empty interior.
-/

@[expose] public section

open Set Topology External.Moore1925

local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)

namespace Menger1927

/-- The digits of the kept squares, described by the coordinates that are not `1`: there is
one. -/
theorem mem_carpetDigits_iff_exists (d : Fin 2 → Fin 3) : d ∈ carpetDigits ↔ ∃ i, d i ≠ 1 := by
  simp only [carpetDigits, Finset.mem_filter, Finset.mem_univ, true_and]
  exact Function.ne_iff

/-- The digits of the kept squares: those with at most one coordinate equal to `1`. -/
theorem mem_carpetDigits (d : Fin 2 → Fin 3) :
    d ∈ carpetDigits ↔ ∀ i j, d i = 1 → d j = 1 → i = j := by
  rw [mem_carpetDigits_iff_exists]
  by_cases h0 : d 0 = 1 <;> by_cases h1 : d 1 = 1 <;>
    simp [Fin.forall_fin_two, Fin.exists_fin_two, h0, h1]

/-- The boundary of the unit square is that of the square with the empty address. -/
theorem frontier_ternaryCube_zero (w : Fin 0 → Fin 2 → Fin 3) :
    frontier (ternaryCube w) = unitSquareBoundary := by
  ext x
  rw [ternaryCube_eq, Ternary.mem_frontier_cube]
  have h : x ∈ Ternary.cube w ↔ ∀ i, 0 ≤ x i ∧ x i ≤ 1 :=
    forall_congr' fun i => by simp [Ternary.corner_zero]
  refine and_congr h ?_
  simp [Ternary.corner_zero]

/-- (`II:carpet-inner`, p. 106) The innermost of the nine subsquares, "jenes, welches zum Rand des
Ausgangsquadrates fremd ist", is the one with digits `(1, 1)`: the subsquare of the unit square
with digits `d` meets the boundary of the unit square exactly when `d ∈ carpetDigits`. This is the
bridge between the paper's description of the removed square and the digits that define the
carpet. -/
theorem carpetDigits_iff (d : Fin 2 → Fin 3) :
    d ∈ carpetDigits ↔ (ternaryCube ![d] ∩ unitSquareBoundary).Nonempty := by
  have h := not_disjoint_frontier_iff ![d]
  rw [frontier_ternaryCube_zero, Set.not_disjoint_iff_nonempty_inter] at h
  rw [h, mem_carpetDigits_iff_exists]
  exact Iff.rfl

/-- The squares of the paper's construction are those whose digits are all in `carpetDigits`: a
subsquare meets the boundary of the subdivided square exactly when its digit is in
`carpetDigits`. -/
theorem mem_carpetAddressesPaper {n : ℕ} (w : Fin n → Fin 2 → Fin 3) :
    w ∈ carpetAddressesPaper n ↔ ∀ k, w k ∈ carpetDigits := by
  induction n with
  | zero => exact iff_of_true (mem_univ w) fun k => k.elim0
  | succ n ih =>
    rw [Fin.forall_fin_succ', mem_carpetDigits_iff_exists, ← not_disjoint_frontier_iff]
    exact and_congr (ih (Fin.init w)) Iff.rfl

/-- The union of the squares of the `n`-th step, by addresses. -/
theorem mem_carpetStep {n : ℕ} {x : ℝ²} :
    x ∈ carpetStep n ↔ ∃ w : Fin n → Fin 2 → Fin 3, (∀ k, w k ∈ carpetDigits) ∧
      x ∈ ternaryCube w := by
  constructor
  · rintro ⟨_, ⟨w, hw, rfl⟩, hx⟩
    exact ⟨w, hw, hx⟩
  · rintro ⟨w, hw, hx⟩
    exact ⟨_, ⟨w, hw, rfl⟩, hx⟩

/-- A point of the boundary of the innermost subsquare lies in one of the other subsquares. -/
theorem exists_mem_subsquare_of_notMem_interior {n : ℕ} {w : Fin n → Fin 2 → Fin 3}
    {d : Fin 2 → Fin 3} (hd : ∀ i, d i = 1) {x : ℝ²}
    (hx : x ∈ ternaryCube (Fin.snoc (α := fun _ => Fin 2 → Fin 3) w d))
    (hxi : x ∉ interior (ternaryCube (Fin.snoc (α := fun _ => Fin 2 → Fin 3) w d))) :
    ∃ e ∈ carpetDigits, x ∈ ternaryCube (Fin.snoc (α := fun _ => Fin 2 → Fin 3) w e) := by
  have hfr : x ∈ frontier (Ternary.cube (Fin.snoc (α := fun _ => Fin 2 → Fin 3) w d)) := by
    rw [(Ternary.isClosed_cube _).frontier_eq]
    exact ⟨hx, hxi⟩
  obtain ⟨hx, i, hi⟩ := Ternary.mem_frontier_cube.1 hfr
  rw [Ternary.corner_init, Fin.init_snoc, Fin.snoc_last, hd i, Fin.val_one, Nat.cast_one] at hi
  have hx := Ternary.mem_cube_init.1 hx
  rw [Fin.init_snoc, Fin.snoc_last] at hx
  -- The digit `0` or `2` in the direction `i`.
  obtain ⟨a, ha, ha1, ha2⟩ : ∃ a : Fin 3, a ≠ 1 ∧
      Ternary.corner w i + ((a : ℕ) : ℝ) * (3 ^ (n + 1) : ℝ)⁻¹ ≤ x i ∧
      x i ≤ Ternary.corner w i + (((a : ℕ) : ℝ) + 1) * (3 ^ (n + 1) : ℝ)⁻¹ := by
    have hpos : (0 : ℝ) < (3 ^ (n + 1) : ℝ)⁻¹ := by positivity
    rcases hi with hi | hi
    · refine ⟨0, by decide, ?_, ?_⟩ <;> rw [Fin.val_zero, Nat.cast_zero] <;> linarith
    · refine ⟨2, by decide, ?_, ?_⟩ <;> rw [Fin.val_two, Nat.cast_ofNat] <;> linarith
  refine ⟨Function.update d i a, (mem_carpetDigits_iff_exists _).2 ⟨i, by simpa using ha⟩,
    Ternary.mem_cube_init.2 fun j => ?_⟩
  rw [Fin.init_snoc, Fin.snoc_last]
  by_cases hj : j = i
  · subst hj
    rw [Function.update_self]
    exact ⟨ha1, ha2⟩
  · rw [Function.update_of_ne hj]
    exact hx j

/-- (`II:carpet-construction`, p. 106) "Sie entsteht dadurch, dass man ein Quadrat von der
Seitenlänge 1 in 9 homothetische Teilquadrate der Seitenlänge `1/3` teilt, das innerste dieser
Quadrate (d. h. jenes, welches zum Rand des Ausgangsquadrates fremd ist), ohne seine Begrenzung
tilgt, sodann dasselbe Verfahren auf jedes der restlichen 8 Quadrate anwendet und so ad infinitum
fortfährt": the set that this construction leaves after `n` steps (`carpetStepPaper n`) is
`carpetStep n`, the union of the closed squares of side `3⁻ⁿ` whose addresses have all their digits
in `carpetDigits`. The boundary of a removed square, which stays, lies in the neighbouring squares,
and the interior of a removed square meets no other square of the same subdivision. -/
theorem carpetStepPaper_eq (n : ℕ) : carpetStepPaper n = carpetStep n := by
  induction n with
  | zero =>
    ext x
    have h := iUnion_step_eq carpetDigits 0
    rw [show carpetStep 0 = _ from h, Ternary.mem_step_zero]
    exact Iff.rfl
  | succ n ih =>
    rw [carpetStepPaper, ih]
    apply Subset.antisymm
    · rintro x ⟨hx, hxr⟩
      obtain ⟨w, hw, hxw⟩ := mem_carpetStep.1 hx
      obtain ⟨d, hd⟩ := Ternary.exists_mem_cube_snoc hxw
      obtain ⟨e, he, hxe⟩ : ∃ e ∈ carpetDigits,
          x ∈ ternaryCube (Fin.snoc (α := fun _ => Fin 2 → Fin 3) w e) := by
        by_cases hdD : d ∈ carpetDigits
        · exact ⟨d, hdD, hd⟩
        have hd1 : ∀ i, d i = 1 := by
          simpa only [mem_carpetDigits_iff_exists, not_exists, not_not] using hdD
        refine exists_mem_subsquare_of_notMem_interior hd1 hd fun hint => hxr ?_
        refine mem_iUnion.2 ⟨_, mem_iUnion.2 ⟨?_, mem_iUnion.2 ⟨?_, hint⟩⟩⟩
        · rw [Fin.init_snoc]
          exact (mem_carpetAddressesPaper w).2 hw
        · by_contra hdisj
          obtain ⟨i, hi⟩ := (not_disjoint_frontier_iff _).1 hdisj
          rw [Fin.snoc_last] at hi
          exact hi (hd1 i)
      refine mem_carpetStep.2 ⟨_, Fin.forall_fin_succ'.2 ⟨fun k => ?_, ?_⟩, hxe⟩
      · rw [Fin.snoc_castSucc]
        exact hw k
      · rw [Fin.snoc_last]
        exact he
    · intro x hx
      obtain ⟨v, hv, hxv⟩ := mem_carpetStep.1 hx
      refine ⟨mem_carpetStep.2 ⟨Fin.init v, fun k => hv _,
        Ternary.cube_subset_cube_init v hxv⟩, fun hxr => ?_⟩
      simp only [mem_iUnion] at hxr
      obtain ⟨u, -, hu, hxu⟩ := hxr
      have huv : u ≠ v := by
        rintro rfl
        exact ((mem_carpetAddressesPaper u).2 hv).2 hu
      exact Set.disjoint_left.1 (Ternary.disjoint_interior_cube huv) hxu hxv

/-- (`II:carpet-bridge`, p. 106) Sierpiński's curve as the paper describes it is the carpet of
Sierpiński 1916, as `External.Sierpinski1916` defines it. -/
theorem sierpinskiCarpet_eq_carpet : sierpinskiCarpet = External.Sierpinski1916.carpet := rfl

/-- (`II:carpet-curves`, p. 106) "In der Ebene hatte bekanntlich Sierpiński eine stetig
durchlaufbare Kurve konstruiert, von der er nachwies, dass sie alle ebenen Kurven enthält": the
carpet is a curve and a continuous image of `[0, 1]`, and every subset of the plane that is a curve
has a topological embedding into it. The paper cites the embedding to Sierpiński 1916
(`External.Sierpinski1916`), whose plane curves are the plane continua without interior points: a
curve of the plane is one (`interior_eq_empty_of_isCurve`). That the carpet is a curve and a
continuous image of `[0, 1]` is `isCurve_and_isIntervalImage_digitSet`. -/
theorem carpet_contains_plane_curves :
    (IsCurve sierpinskiCarpet ∧ IsIntervalImage sierpinskiCarpet) ∧
      ∀ K : Set ℝ², IsCurve K → ∃ f : K → sierpinskiCarpet, IsEmbedding f := by
  have h : sierpinskiCarpet = Ternary.digitSet (carpetDigits : Set (Fin 2 → Fin 3)) :=
    iInter_steps_eq carpetDigits
  have hcurve := isCurve_and_isIntervalImage_digitSet (D := (carpetDigits : Set (Fin 2 → Fin 3)))
    mem_carpetDigits
  rw [← h] at hcurve
  refine ⟨hcurve, fun K hK => ?_⟩
  rw [sierpinskiCarpet_eq_carpet]
  exact External.Sierpinski1916.carpet_universal.2 K (isCompact_iff_compactSpace.2 hK.1)
    (isConnected_iff_connectedSpace.2 hK.2.1) (interior_eq_empty_of_isCurve le_rfl hK)

/-- (`II:carpet-reduction`, p. 107) "Jede ebene Menge ohne inneren Punkt ist ja offenbar enthalten
in einer Menge, deren Komplement abzählbar und in der Ebene dicht ist": every subset of the plane
with empty interior lies in the complement of a countable dense subset of the plane. The complement
of the given set is dense, and a dense subset of the plane contains a countable dense one. -/
theorem carpet_reduction (A : Set ℝ²) (hA : interior A = ∅) :
    ∃ C : Set ℝ², C.Countable ∧ Dense C ∧ A ⊆ Cᶜ := by
  obtain ⟨C, hCA, hC, hCd⟩ :=
    (interior_eq_empty_iff_dense_compl.1 hA).exists_countable_dense_subset
  exact ⟨C, hC, hCd, subset_compl_comm.1 hCA⟩

/-- (`II:carpet-M`, p. 107) "Als ein solcher Teil erweist sich die `G_δ`-Menge `M`": the set `M`
is a `G_δ` subset of the plane, contained in the carpet. It is the open square without countably
many closed squares, and a point of `M` lies in a square of every step of the construction of the
carpet: of the nine subsquares of a square that contains it, it is not in the innermost one, which
is removed. -/
theorem carpetM_isGδ : IsGδ carpetM ∧ carpetM ⊆ sierpinskiCarpet := by
  refine ⟨?_, fun x hx => mem_iInter.2 fun n => ?_⟩
  · rw [carpetM, sdiff_eq]
    refine CarpetSquares.isOpen_openUnitSquare.isGδ.inter ?_
    rw [compl_sUnion, sInter_image]
    refine IsGδ.biInter CarpetSquares.countable_carpetRemovedSquares fun Q hQ => ?_
    obtain ⟨n, w, -, rfl⟩ := CarpetSquares.mem_carpetRemovedSquares.1 hQ
    exact (CarpetSquares.isCompact_innerSquare w).isClosed.isOpen_compl.isGδ
  · obtain ⟨w, hw, hxw⟩ := CarpetSquares.exists_mem_ternaryCube hx (n + 1)
    exact ⟨_, ⟨w, hw, rfl⟩, hxw⟩

/-- A member of the decomposition is a removed square or a point of `M`. -/
theorem mem_carpetDecomposition {D : Set openUnitSquare} (hD : D ∈ carpetDecomposition) :
    (∃ (n : ℕ) (w : Fin n → Fin 2 → Fin 3), (∀ k, w k ∈ carpetDigits) ∧
      D = Subtype.val ⁻¹' CarpetSquares.innerSquare w) ∨
      ∃ x : openUnitSquare, (x : ℝ²) ∈ carpetM ∧ D = {x} :=
  hD.imp_left fun ⟨_, ⟨n, w, hw, hQ⟩, hDQ⟩ => ⟨n, w, hw, hDQ.trans (congrArg _ hQ)⟩

/-- The points of `M` and the removed squares cover the open square. -/
theorem sUnion_carpetDecomposition : ⋃₀ carpetDecomposition = univ := by
  refine eq_univ_of_forall fun x => ?_
  by_cases hx : (x : ℝ²) ∈ ⋃₀ carpetRemovedSquares
  · obtain ⟨Q, hQ, hxQ⟩ := hx
    exact ⟨_, Or.inl ⟨Q, hQ, rfl⟩, hxQ⟩
  · exact ⟨_, Or.inr ⟨x, ⟨x.2, hx⟩, rfl⟩, rfl⟩

/-- The points of `M` and the removed squares are pairwise disjoint. -/
theorem carpetDecomposition_pairwiseDisjoint : carpetDecomposition.PairwiseDisjoint id := by
  rintro _ (⟨Q, hQ, rfl⟩ | ⟨x, hx, rfl⟩) _ (⟨Q', hQ', rfl⟩ | ⟨y, hy, rfl⟩) hne
  · refine Disjoint.preimage _ (CarpetSquares.carpetRemovedSquares_pairwiseDisjoint hQ hQ' ?_)
    rintro rfl
    exact hne rfl
  · exact disjoint_singleton_right.2 fun h => hy.2 ⟨Q, hQ, h⟩
  · exact disjoint_singleton_left.2 fun h => hx.2 ⟨Q', hQ', h⟩
  · refine disjoint_singleton.2 ?_
    rintro rfl
    exact hne rfl

/-- The decomposition of the open square into the points of `M` and the removed squares is upper
semicontinuous. Let `U` be an open set that contains the member `D`. As `D` is compact, `U` contains
the points at a distance less than some `δ` from `D`. Only finitely many removed squares have a
diameter of at least `δ / 2`; the points at a distance less than `δ / 2` from `D` that lie in none
of these squares other than `D` make an open set that contains `D`, and a member that meets it is
`D`, or a point of `U`, or a square of a diameter less than `δ / 2`, which lies in `U`. -/
theorem carpetDecomposition_usc : IsUpperSemicontinuous carpetDecomposition := by
  intro D hD U hU hDU
  have hDc : IsCompact D := by
    rcases mem_carpetDecomposition hD with ⟨n, w, -, rfl⟩ | ⟨x, -, rfl⟩
    · refine Subtype.isCompact_iff.2 ?_
      rw [Subtype.image_preimage_coe,
        inter_eq_right.2 (CarpetSquares.innerSquare_subset_openUnitSquare w)]
      exact CarpetSquares.isCompact_innerSquare w
    · exact isCompact_singleton
  obtain ⟨δ, hδ, hδU⟩ := hDc.exists_thickening_subset_open hU hDU
  obtain ⟨N, hN⟩ := exists_pow_lt_of_lt_one (show 0 < δ / 4 by positivity)
    (by norm_num : (3⁻¹ : ℝ) < 1)
  rw [inv_pow] at hN
  let S : (p : (n : Fin N) × (Fin n → Fin 2 → Fin 3)) → Set openUnitSquare :=
    fun p => Subtype.val ⁻¹' CarpetSquares.innerSquare p.2
  have hSclosed : IsClosed (⋃ p ∈ {p | S p ≠ D ∧ S p ∈ carpetDecomposition}, S p) :=
    (toFinite _).isClosed_biUnion fun p _ =>
      (CarpetSquares.isCompact_innerSquare p.2).isClosed.preimage continuous_subtypeVal
  refine ⟨Metric.thickening (δ / 2) D \ ⋃ p ∈ {p | S p ≠ D ∧ S p ∈ carpetDecomposition}, S p,
    Metric.isOpen_thickening.sdiff hSclosed, fun x hx => ?_, ?_⟩
  · refine ⟨Metric.self_subset_thickening (half_pos hδ) D hx, fun hx' => ?_⟩
    obtain ⟨p, ⟨hpD, hp⟩, hxp⟩ := mem_iUnion₂.1 hx'
    exact Set.disjoint_left.1 (carpetDecomposition_pairwiseDisjoint hp hD hpD) hxp hx
  · rintro E hE ⟨z, hzE, hzD, hzS⟩
    have hsub : Metric.thickening (δ / 2) D ⊆ U :=
      (Metric.thickening_mono (half_le_self hδ.le) D).trans hδU
    obtain rfl | hED := eq_or_ne E D
    · exact hDU
    rcases mem_carpetDecomposition hE with ⟨n, w, hw, rfl⟩ | ⟨y, -, rfl⟩
    · have hn : N ≤ n := by
        by_contra! hn
        exact hzS (mem_iUnion₂.2 ⟨⟨⟨n, hn⟩, w⟩, ⟨hED, Or.inl ⟨_, ⟨n, w, hw, rfl⟩, rfl⟩⟩, hzE⟩)
      intro p hp
      obtain ⟨d, hd, hzd⟩ := Metric.mem_thickening_iff.1 hzD
      have hpz : dist p z ≤ 2 * (3 ^ n : ℝ)⁻¹ := CarpetSquares.dist_le_of_mem_ternaryCube
        (CarpetSquares.innerSquare_subset_ternaryCube w hp)
        (CarpetSquares.innerSquare_subset_ternaryCube w hzE)
      have hnN : (3 ^ n : ℝ)⁻¹ ≤ (3 ^ N : ℝ)⁻¹ :=
        inv_anti₀ (by positivity) (pow_le_pow_right₀ (by norm_num) hn)
      refine hδU (Metric.mem_thickening_iff.2 ⟨d, hd, ?_⟩)
      linarith [dist_triangle p z d]
    · rw [singleton_subset_iff, ← mem_singleton_iff.1 hzE]
      exact hsub hzD

/-- (`II:carpet-usc`, p. 107) "Die Punkte des offenen Quadrates zusammen mit den abgeschlossenen
Teilquadraten, die zur Bildung von `M` aus dem Quadrat getilgt wurden, stellen nämlich eine
oberhalb stetige Menge solcher Kontinua dar": `carpetDecomposition` covers the open square, its
members are pairwise disjoint, each is a bounded continuum of the plane (compact and connected)
that does not separate the plane, and the collection is upper semicontinuous (in the open
square). The paper states this without an argument. Two removed squares are disjoint because the
later one lies in the interior of a square that the construction keeps, and the upper semicontinuity
holds because only finitely many removed squares have a diameter above a given bound
(`carpetDecomposition_usc`). -/
theorem carpetDecomposition_isUpperSemicontinuous :
    ⋃₀ carpetDecomposition = univ ∧ carpetDecomposition.PairwiseDisjoint id ∧
      (∀ D ∈ carpetDecomposition, IsCompact (Subtype.val '' D) ∧ IsConnected (Subtype.val '' D) ∧
        IsConnected (Subtype.val '' D)ᶜ) ∧
      IsUpperSemicontinuous carpetDecomposition := by
  refine ⟨sUnion_carpetDecomposition, carpetDecomposition_pairwiseDisjoint, ?_,
    carpetDecomposition_usc⟩
  intro D hD
  rcases mem_carpetDecomposition hD with ⟨n, w, -, rfl⟩ | ⟨x, -, rfl⟩
  · rw [Subtype.image_preimage_coe,
      inter_eq_right.2 (CarpetSquares.innerSquare_subset_openUnitSquare w)]
    exact ⟨CarpetSquares.isCompact_innerSquare w, CarpetSquares.isConnected_innerSquare w,
      CarpetSquares.isConnected_compl_innerSquare w⟩
  · rw [image_singleton]
    refine ⟨isCompact_singleton, isConnected_singleton, ?_⟩
    rw [CarpetSquares.singleton_eq_box]
    exact CarpetSquares.isConnected_compl_box _ _

/-- (`II:carpet-moore`, p. 107) "Es existiert also eine topologische Abbildung der Menge dieser
Kontinua auf die Ebene": the decomposition space of `carpetDecomposition` is homeomorphic to the
plane. The paper obtains it from Moore's theorem (`External.Moore1925`), the open square being
homeomorphic to the plane. The theorem is applied to the images of the members under a homeomorphism
of the open square onto the plane; these do not separate the plane because the open square without a
closed square or a point in it is connected. -/
theorem carpetDecomposition_homeomorph_plane :
    Nonempty (DecompositionSpace carpetDecomposition ≃ₜ ℝ²) := by
  obtain ⟨h_cover, h_disjoint, h_members, h_usc⟩ := carpetDecomposition_isUpperSemicontinuous
  let φ := CarpetSquares.openUnitSquareHomeomorph
  have himg : ∀ s : Set openUnitSquare, IsConnected (Subtype.val '' s) ↔ IsConnected s :=
    fun s => and_congr image_nonempty IsInducing.subtypeVal.isPreconnected_image
  refine (nonempty_decompositionSpace_homeomorph_plane ((fun D => φ '' D) '' carpetDecomposition)
    ?_ ?_ ?_ ?_ (h_usc.image_homeomorph φ)).map (DecompositionSpace.congr φ _).trans
  · rw [← image_sUnion, h_cover, image_univ, φ.surjective.range_eq]
  · rintro _ ⟨D, hD, rfl⟩ _ ⟨E, hE, rfl⟩ hne
    refine (disjoint_image_iff φ.injective).2 (h_disjoint hD hE ?_)
    rintro rfl
    exact hne rfl
  · rintro _ ⟨D, hD, rfl⟩
    obtain ⟨hc, hconn, -⟩ := h_members D hD
    exact ⟨(Subtype.isCompact_iff.2 hc).image φ.continuous,
      ((himg D).1 hconn).image φ φ.continuous.continuousOn⟩
  · rintro _ ⟨D, hD, rfl⟩
    rw [← image_compl_eq φ.bijective]
    refine IsConnected.image ?_ φ φ.continuous.continuousOn
    rw [← himg]
    rcases mem_carpetDecomposition hD with ⟨n, w, -, rfl⟩ | ⟨x, -, rfl⟩
    · rw [← preimage_compl, Subtype.image_preimage_coe]
      exact CarpetSquares.isConnected_openUnitSquare_diff_innerSquare w
    · have hx : Subtype.val '' ({x}ᶜ : Set openUnitSquare) =
          openUnitSquare \ CarpetSquares.box (x : ℝ²) (x : ℝ²) := by
        rw [← CarpetSquares.singleton_eq_box, ← image_singleton, ← image_val_compl]
      rw [hx]
      exact CarpetSquares.isConnected_openUnitSquare_diff_box (fun i => (x.2 i).1)
        (fun i => le_rfl) fun i => (x.2 i).2

/-- (`II:carpet-dense`, p. 107) "Man zeigt leicht, dass die abzählbare Punktmenge, auf welche
dabei die abzählbar vielen Quadrate des Komplements von `M` abgebildet werden, in der Ebene dicht
liegt": for every homeomorphism `h` of the decomposition space of `carpetDecomposition` onto the
plane, the image of the removed squares is countable and dense in the plane. The squares are dense
in the open square, for a point of `M` lies in a square of side `3⁻ⁿ` of every step `n`, whose
innermost ninth is removed; and the projection of the open square onto the decomposition space maps
dense sets to dense sets. -/
theorem carpetSquareClasses_countable_dense (h : DecompositionSpace carpetDecomposition ≃ₜ ℝ²) :
    (h '' carpetSquareClasses).Countable ∧ Dense (h '' carpetSquareClasses) := by
  constructor
  · refine Countable.image ?_ h
    have hsub : carpetSquareClasses ⊆ ⋃ Q ∈ carpetRemovedSquares,
        DecompositionSpace.mk carpetDecomposition '' (Subtype.val ⁻¹' Q) := by
      rintro _ ⟨x, ⟨Q, hQ, hxQ⟩, rfl⟩
      exact mem_iUnion₂.2 ⟨Q, hQ, x, hxQ, rfl⟩
    refine (CarpetSquares.countable_carpetRemovedSquares.biUnion fun Q hQ => ?_).mono hsub
    refine Set.Subsingleton.countable ?_
    rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩
    exact (DecompositionSpace.mk_eq_mk_iff sUnion_carpetDecomposition
      carpetDecomposition_pairwiseDisjoint).2 ⟨_, Or.inl ⟨Q, hQ, rfl⟩, hx, hy⟩
  · have hd : Dense {x : openUnitSquare | (x : ℝ²) ∈ ⋃₀ carpetRemovedSquares} := by
      refine Metric.dense_iff.2 fun x ε hε => ?_
      obtain ⟨y, ⟨Q, hQ, hyQ⟩, hyx⟩ := CarpetSquares.exists_mem_sUnion_dist_lt x.2 hε
      obtain ⟨n, w, -, rfl⟩ := CarpetSquares.mem_carpetRemovedSquares.1 hQ
      exact ⟨⟨y, CarpetSquares.innerSquare_subset_openUnitSquare w hyQ⟩, hyx, _, hQ, hyQ⟩
    exact h.surjective.denseRange.dense_image h.continuous
      ((DecompositionSpace.mk_surjective _).denseRange.dense_image
        (DecompositionSpace.continuous_mk _) hd)

/-- (`II:carpet-M-image`, p. 107) "Die Menge `M` wird dabei also auf das Komplement einer
abzählbaren, in der Ebene dichten Menge abgebildet": for every homeomorphism `h` of the
decomposition space of `carpetDecomposition` onto the plane, the map that sends a point `x` of `M`
to the image under `h` of its member `{x}` is a topological embedding of `M` onto the complement
of the image of the removed squares. It is an embedding because the projection onto the
decomposition space is a closed map and the points of `M` are members. -/
theorem carpetM_embedding (h : DecompositionSpace carpetDecomposition ≃ₜ ℝ²) :
    IsEmbedding (fun x : carpetM => h (DecompositionSpace.mk carpetDecomposition ⟨x.1, x.2.1⟩)) ∧
      range (fun x : carpetM => h (DecompositionSpace.mk carpetDecomposition ⟨x.1, x.2.1⟩)) =
        (h '' carpetSquareClasses)ᶜ := by
  have hmk := DecompositionSpace.isClosedMap_mk sUnion_carpetDecomposition
    carpetDecomposition_pairwiseDisjoint carpetDecomposition_usc
  let ι : carpetM → openUnitSquare := fun x => ⟨x.1, x.2.1⟩
  have hι : IsEmbedding ι := IsEmbedding.inclusion sdiff_subset
  have hfib : ∀ x : carpetM, DecompositionSpace.mk carpetDecomposition ⁻¹'
      {DecompositionSpace.mk carpetDecomposition (ι x)} = {ι x} := fun x =>
    DecompositionSpace.preimage_mk_singleton sUnion_carpetDecomposition
      carpetDecomposition_pairwiseDisjoint (Or.inr ⟨ι x, x.2, rfl⟩) rfl
  refine ⟨h.isEmbedding.comp ⟨isInducing_iff_nhds.2 fun x => ?_, fun x y hxy => ?_⟩, ?_⟩
  · have hx := hmk.comap_nhds_eq (DecompositionSpace.continuous_mk _)
      (DecompositionSpace.mk carpetDecomposition (ι x))
    rw [hfib, nhdsSet_singleton] at hx
    rw [hι.isInducing.nhds_eq_comap, ← hx, Filter.comap_comap]
    rfl
  · have hy : ι x ∈ DecompositionSpace.mk carpetDecomposition ⁻¹'
        {DecompositionSpace.mk carpetDecomposition (ι y)} := hxy
    rw [hfib] at hy
    exact hι.injective hy
  · rw [← image_compl_eq h.bijective]
    refine Subset.antisymm ?_ ?_
    · rintro _ ⟨x, rfl⟩
      refine ⟨_, ?_, rfl⟩
      rintro ⟨y, hy, hyx⟩
      have hy' : y ∈ DecompositionSpace.mk carpetDecomposition ⁻¹'
        {DecompositionSpace.mk carpetDecomposition (ι x)} := hyx
      rw [hfib] at hy'
      rw [mem_singleton_iff.1 hy'] at hy
      exact x.2.2 hy
    · rintro _ ⟨z, hz, rfl⟩
      obtain ⟨x, rfl⟩ := DecompositionSpace.mk_surjective _ z
      exact ⟨⟨x, x.2, fun hx => hz ⟨x, hx, rfl⟩⟩, rfl⟩

/-- (`II:carpet-M-homeo`, p. 107) "Dass diese Menge `M` tatsächlich homöomorph ist mit einer
Menge, deren Komplement abzählbar und überall dicht ist": `M` is homeomorphic to the complement of
a countable dense subset of the plane. -/
theorem carpetM_homeomorph :
    ∃ C : Set ℝ², C.Countable ∧ Dense C ∧ Nonempty (carpetM ≃ₜ ↥Cᶜ) := by
  obtain ⟨h⟩ := carpetDecomposition_homeomorph_plane
  obtain ⟨hC, hCd⟩ := carpetSquareClasses_countable_dense h
  obtain ⟨hemb, hrange⟩ := carpetM_embedding h
  exact ⟨_, hC, hCd, ⟨hemb.toHomeomorph.trans (Homeomorph.setCongr hrange)⟩⟩

/-- **Theorem** (`II:carpet`, pp. 106-107). "In der Sierpińskischen Kurve ist von jeder ebenen
Menge ohne inneren Punkt ein topologisches Bild als Teil enthalten": every subset of the plane with
empty interior has a topological embedding into the carpet. -/
theorem theorem_II_carpet (A : Set ℝ²) (hA : interior A = ∅) :
    ∃ f : A → sierpinskiCarpet, IsEmbedding f := by
  obtain ⟨C, hC, hCd, hAC⟩ := carpet_reduction A hA
  obtain ⟨C', hC', hCd', ⟨e⟩⟩ := carpetM_homeomorph
  obtain ⟨g⟩ := External.Frechet.nonempty_homeomorph_compl_of_countable_dense hC hCd hC' hCd'
  exact ⟨_, (IsEmbedding.inclusion carpetM_isGδ.2).comp
    ((g.trans e.symm).isEmbedding.comp (IsEmbedding.inclusion hAC))⟩

/-- (`II:carpet-squares`, pp. 106-107) "Diese Kurve umfasst also nicht nur alle ebenen Kurven,
sondern auch alle nicht-abgeschlossenen ebenen Mengen, die kein Teilquadrat enthalten": every
subset of the plane that contains no square (no product `[c₀, c₀ + r] × [c₁, c₁ + r]` with
`r > 0`) has a topological embedding into the carpet. -/
theorem carpet_contains_of_no_square (A : Set ℝ²)
    (hA : ¬ ∃ (c : Fin 2 → ℝ) (r : ℝ), 0 < r ∧ {x : ℝ² | ∀ i, c i ≤ x i ∧ x i ≤ c i + r} ⊆ A) :
    ∃ f : A → sierpinskiCarpet, IsEmbedding f := by
  refine theorem_II_carpet A (eq_empty_of_forall_notMem fun x hx => hA ?_)
  obtain ⟨ε, hε, hεA⟩ := Metric.isOpen_iff.1 isOpen_interior x hx
  refine ⟨x, ε / 3, by positivity, fun y hy => interior_subset (hεA ?_)⟩
  have h : dist y x ≤ 2 * (ε / 3) := CarpetSquares.dist_le_two_mul (by positivity) fun i =>
    abs_le.2 ⟨by linarith [(hy i).1], by linarith [(hy i).2]⟩
  exact Metric.mem_ball.2 (by linarith)

end Menger1927
