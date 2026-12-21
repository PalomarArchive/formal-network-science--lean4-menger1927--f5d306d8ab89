module

public import Menger1927.External.Frechet.PlaneSets
public import Menger1927.External.Moore1925.Decomposition
public import Menger1927.External.Sierpinski1916.Carpet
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
tilgt, sodann dasselbe Verfahren in jedem der restlichen 8 Quadrate anwendet und so ad infinitum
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

/-- **Theorem** (`II:carpet`, pp. 106-107). "In der Sierpińskischen Kurve ist von jeder ebenen
Menge ohne inneren Punkt ein topologisches Bild als Teil enthalten": every subset of the plane with
empty interior has a topological embedding into the carpet. -/
theorem theorem_II_carpet (A : Set ℝ²) (hA : interior A = ∅) :
    ∃ f : A → sierpinskiCarpet, IsEmbedding f := by
  sorry

/-- (`II:carpet-squares`, pp. 106-107) "Diese Kurve umfasst also nicht nur alle ebenen Kurven,
sondern auch alle nicht-abgeschlossenen ebenen Mengen, die kein Teilquadrat enthalten": every
subset of the plane that contains no square (no product `[c₀, c₀ + r] × [c₁, c₁ + r]` with
`r > 0`) has a topological embedding into the carpet. -/
theorem carpet_contains_of_no_square (A : Set ℝ²)
    (hA : ¬ ∃ (c : Fin 2 → ℝ) (r : ℝ), 0 < r ∧ {x : ℝ² | ∀ i, c i ≤ x i ∧ x i ≤ c i + r} ⊆ A) :
    ∃ f : A → sierpinskiCarpet, IsEmbedding f := by
  sorry

/-- (`II:carpet-reduction`, p. 107) "Jede ebene Menge ohne inneren Punkt ist ja offenbar enthalten
in einer Menge, deren Komplement abzählbar und in der Ebene dicht ist": every subset of the plane
with empty interior lies in the complement of a countable dense subset of the plane. -/
theorem carpet_reduction (A : Set ℝ²) (hA : interior A = ∅) :
    ∃ C : Set ℝ², C.Countable ∧ Dense C ∧ A ⊆ Cᶜ := by
  sorry

/-- (`II:carpet-M`, p. 107) "Als ein solcher Teil erweist sich die `G_δ`-Menge `M`": the set `M`
is a `G_δ` subset of the plane, contained in the carpet. -/
theorem carpetM_isGδ : IsGδ carpetM ∧ carpetM ⊆ sierpinskiCarpet := by
  sorry

/-- (`II:carpet-usc`, p. 107) "Die Punkte des offenen Quadrates zusammen mit den abgeschlossenen
Teilquadraten, die zur Bildung von `M` aus dem Quadrat getilgt wurden, stellen nämlich eine
oberhalb stetige Menge solcher Kontinua dar": `carpetDecomposition` covers the open square, its
members are pairwise disjoint, each is a bounded continuum of the plane (compact and connected)
that does not separate the plane, and the collection is upper semicontinuous (in the open
square). -/
theorem carpetDecomposition_isUpperSemicontinuous :
    ⋃₀ carpetDecomposition = univ ∧ carpetDecomposition.PairwiseDisjoint id ∧
      (∀ D ∈ carpetDecomposition, IsCompact (Subtype.val '' D) ∧ IsConnected (Subtype.val '' D) ∧
        IsConnected (Subtype.val '' D)ᶜ) ∧
      IsUpperSemicontinuous carpetDecomposition := by
  sorry

/-- (`II:carpet-moore`, p. 107) "Es existiert also eine topologische Abbildung der Menge dieser
Kontinua auf die Ebene": the decomposition space of `carpetDecomposition` is homeomorphic to the
plane. The paper obtains it from Moore's theorem (`External.Moore1925`), the open square being
homeomorphic to the plane. -/
theorem carpetDecomposition_homeomorph_plane :
    Nonempty (DecompositionSpace carpetDecomposition ≃ₜ ℝ²) := by
  sorry

/-- (`II:carpet-dense`, p. 107) "Man zeigt leicht, dass die abzählbare Punktmenge, auf welche
dabei die abzählbar vielen Quadrate des Komplements von `M` abgebildet werden, in der Ebene dicht
liegt": for every homeomorphism `h` of the decomposition space of `carpetDecomposition` onto the
plane, the image of the removed squares is countable and dense in the plane. -/
theorem carpetSquareClasses_countable_dense (h : DecompositionSpace carpetDecomposition ≃ₜ ℝ²) :
    (h '' carpetSquareClasses).Countable ∧ Dense (h '' carpetSquareClasses) := by
  sorry

/-- (`II:carpet-M-image`, p. 107) "Die Menge `M` wird dabei also auf das Komplement einer
abzählbaren, in der Ebene dichten Menge abgebildet": for every homeomorphism `h` of the
decomposition space of `carpetDecomposition` onto the plane, the map that sends a point `x` of `M`
to the image under `h` of its member `{x}` is a topological embedding of `M` onto the complement
of the image of the removed squares. -/
theorem carpetM_embedding (h : DecompositionSpace carpetDecomposition ≃ₜ ℝ²) :
    IsEmbedding (fun x : carpetM => h (DecompositionSpace.mk carpetDecomposition ⟨x.1, x.2.1⟩)) ∧
      range (fun x : carpetM => h (DecompositionSpace.mk carpetDecomposition ⟨x.1, x.2.1⟩)) =
        (h '' carpetSquareClasses)ᶜ := by
  sorry

/-- (`II:carpet-M-homeo`, p. 107) "Dass diese Menge `M` tatsächlich homöomorph ist mit einer
Menge, deren Komplement abzählbar und überall dicht ist": `M` is homeomorphic to the complement of
a countable dense subset of the plane. -/
theorem carpetM_homeomorph :
    ∃ C : Set ℝ², C.Countable ∧ Dense C ∧ Nonempty (carpetM ≃ₜ ↥Cᶜ) := by
  sorry

end Menger1927
