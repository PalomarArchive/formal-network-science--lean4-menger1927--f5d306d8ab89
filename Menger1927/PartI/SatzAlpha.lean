module

public import Menger1927.PartI.Setup
public import Menger1927.PartI.SatzBeta
public import Menger1927.External.Hahn1921.ComponentsOpen
public import Menger1927.External.Menger1925.Decomposition

/-! # Part I, Satz α and the sets `R_k` (pp. 99-100)

For the sequence of neighbourhoods `U k` of a point `p` of a regular curve (`IsMengerSequence`),
with frontiers `B_k` of `n k` points:

* `isClosed_annulus`, `isCompact_annulus`, `annulus_isRegularPoint`,
  `finite_connectedComponents_annulus` (`I:Rk-closed`, `I:Rk-compact`, `I:Rk-regular`,
  `I:Rk-components`): `R_k = closure (U k) \ U (k + 1)` is closed,
  compact, regular in itself, with finitely many components;
* `isOpen_connectedComponentIn_annulus` (`I:Rk-open-comp`): the components of `R_k - E` are open in
  `R_k` for every closed `E`;
* `nbhd_of_separating` (`I:Rk-nbhd`): for a closed `E` separating `B_k` and `B_{k+1}` in `R_k`,
  `U (k + 1)` together with the components of `R_k - E` that meet `B_{k+1}` is a neighbourhood of
  `p` inside `U k` whose frontier lies in `E`;
* `annulus_nPointConnected` (`I:Rk-conn`): `R_k` is `n k`-point connected between `B_k` and
  `B_{k+1}`;
* `satz_alpha`: `R_k` contains `n k` pairwise disjoint arcs joining `B_k` and `B_{k+1}`.
-/

@[expose] public section

open Set Topology

namespace Menger1927

variable {X : Type*} [MetricSpace X]

/-- (`I:Rk-closed`, p. 99) "Sie ist in `R` abgeschlossen". It is a closed set minus an open
one. -/
theorem isClosed_annulus (U : ℕ → Set X) (hU : ∀ k, IsOpen (U k)) (k : ℕ) :
    IsClosed (annulus U k) :=
  isClosed_closure.sdiff (hU (k + 1))

/-- (`I:Rk-compact`, p. 99) "... also, in sich betrachtet, ein ... kompakter Raum". It is closed
in the compact space `R`. -/
theorem isCompact_annulus [CompactSpace X] (U : ℕ → Set X) (hU : ∀ k, IsOpen (U k)) (k : ℕ) :
    IsCompact (annulus U k) :=
  (isClosed_annulus U hU k).isCompact

/-- A point of a subspace that is regular in the whole space is regular in the subspace: the trace
of an open neighbourhood has its frontier in the subspace inside the frontier of that
neighbourhood. -/
private theorem isRegularPoint_subtype {Y : Type*} [TopologicalSpace Y] {S : Set Y} {x : S}
    (hx : IsRegularPoint (x : Y)) : IsRegularPoint x := by
  intro N hN
  obtain ⟨N', hN', hsub⟩ := (mem_nhds_subtype S x N).1 hN
  obtain ⟨V, hVo, hxV, hVN, hfin⟩ := hx N' hN'
  exact ⟨(Subtype.val ⁻¹' V : Set S), hVo.preimage continuous_subtypeVal, hxV,
    (preimage_mono hVN).trans hsub,
    (hfin.preimage Subtype.val_injective.injOn).subset
      (continuous_subtypeVal.frontier_preimage_subset V)⟩

/-- (`I:Rk-regular`, p. 99) "... ein regulär eindimensionaler (d. h. nur reguläre Punkte enthaltender)
... Raum": every point of `R_k` is regular in `R_k`. Menger gives no argument; the trace on `R_k`
of a small open neighbourhood with finite frontier in `R` has its frontier in `R_k` inside that
finite frontier. -/
theorem annulus_isRegularPoint (hX : IsRegularCurve X) (U : ℕ → Set X) (k : ℕ) :
    ∀ x : annulus U k, IsRegularPoint x :=
  fun x => isRegularPoint_subtype (hX.2 x)

/-- (`I:Rk-components`, p. 99) "... und besitzt nur endlich viele Komponenten." Menger writes
"also"; the components meet the frontier of `R_k` by boundary bumping, and that frontier lies in the
finite set `B_k ∪ B_{k+1}`. -/
theorem finite_connectedComponents_annulus (hX : IsRegularCurve X) {p : X} {U : ℕ → Set X}
    {n : ℕ → ℕ} (hU : IsMengerSequence p U n) (k : ℕ) :
    Finite (ConnectedComponents (annulus U k)) := by
  have : CompactSpace X := hX.1.1
  have : ConnectedSpace X := hX.1.2.1
  set R := annulus U k with hR
  have hRc : IsClosed R := isClosed_annulus U hU.isOpen k
  have hRne : R ≠ univ := fun h => (h ▸ mem_univ p : p ∈ R).2 (hU.mem (k + 1))
  -- The frontier of `R_k` lies in `B_k ∪ B_{k+1}`.
  have hfront : frontier R ⊆ frontier (U k) ∪ frontier (U (k + 1)) := by
    rw [hR, annulus, sdiff_eq]
    refine (frontier_inter_subset _ _).trans (union_subset_union ?_ ?_)
    · exact inter_subset_left.trans frontier_closure_subset
    · rw [frontier_compl]
      exact inter_subset_right
  have hfin : (frontier R).Finite :=
    ((finite_of_encard_eq_coe (hU.encard_frontier k)).union
      (finite_of_encard_eq_coe (hU.encard_frontier (k + 1)))).subset hfront
  have : Finite (frontier R) := hfin.to_subtype
  -- Every component of `R_k` contains a point of the frontier of `R_k`.
  refine Finite.of_surjective
    (fun y : frontier R => (ConnectedComponents.mk ⟨y, hRc.frontier_subset y.2⟩ :
      ConnectedComponents R)) fun c => ?_
  obtain ⟨x, rfl⟩ := ConnectedComponents.surjective_coe c
  obtain ⟨y, hyc, hyf⟩ := hRc.connectedComponentIn_inter_frontier_nonempty hRne x.2
  rw [connectedComponentIn_eq_image x.2] at hyc
  obtain ⟨z, hz, rfl⟩ := hyc
  exact ⟨⟨z, hyf⟩, ConnectedComponents.coe_eq_coe'.2 hz⟩

/-- `R_k` is locally connected: each of its components is a regular curve, hence locally connected
by Satz XXI of *Kurven*, and is open in `R_k`, since there are finitely many components, each
closed. -/
private theorem locallyConnectedSpace_annulus (hX : IsRegularCurve X) {p : X} {U : ℕ → Set X}
    {n : ℕ → ℕ} (hU : IsMengerSequence p U n) (k : ℕ) : LocallyConnectedSpace (annulus U k) := by
  have : CompactSpace X := hX.1.1
  set R := annulus U k
  have : CompactSpace R := isCompact_iff_compactSpace.mp (isCompact_annulus U hU.isOpen k)
  have : Finite (ConnectedComponents R) := finite_connectedComponents_annulus hX hU k
  have hopen : ∀ y : R, IsOpen (connectedComponent y) := fun y => by
    rw [← connectedComponents_preimage_singleton]
    exact (isOpen_discrete _).preimage ConnectedComponents.continuous_coe
  rw [locallyConnectedSpace_iff_connected_subsets]
  intro y N hN
  have : CompactSpace (connectedComponent y) :=
    isCompact_iff_compactSpace.mp isClosed_connectedComponent.isCompact
  have : ConnectedSpace (connectedComponent y) :=
    isConnected_iff_connectedSpace.mp isConnected_connectedComponent
  have hlc : LocallyConnectedSpace (connectedComponent y) :=
    External.Menger1925.locallyConnectedSpace_of_isRegularCurve
      (isRegularCurve_of_forall_isRegularPoint fun z =>
        isRegularPoint_subtype (annulus_isRegularPoint hX U k z))
  obtain ⟨V, hV, hVc, hVN⟩ := locallyConnectedSpace_iff_connected_subsets.mp hlc
    (⟨y, mem_connectedComponent⟩ : connectedComponent y)
    ((Subtype.val : connectedComponent y → R) ⁻¹' N)
    (continuous_subtypeVal.continuousAt.preimage_mem_nhds hN)
  exact ⟨(↑) '' V, (hopen y).isOpenMap_subtypeVal.image_mem_nhds hV,
    hVc.image _ continuous_subtypeVal.continuousOn, image_subset_iff.mpr hVN⟩

/-- The component in `S` of a point `y` of a subspace `M`, seen in the whole space, is the
component of `y` in the image of `S`. -/
private theorem image_val_connectedComponentIn {Y : Type*} [TopologicalSpace Y] {M : Set Y}
    (S : Set M) (y : M) :
    ((↑) '' connectedComponentIn S y : Set Y) = connectedComponentIn ((↑) '' S) (y : Y) := by
  by_cases hy : y ∈ S
  · refine subset_antisymm
      (continuous_subtypeVal.continuousOn.image_connectedComponentIn_subset hy) ?_
    have hsub : connectedComponentIn ((↑) '' S) (y : Y) ⊆ range (Subtype.val : M → Y) :=
      (connectedComponentIn_subset _ _).trans (image_subset_range _ _)
    rw [← image_preimage_eq_of_subset hsub]
    refine image_mono (IsPreconnected.subset_connectedComponentIn ?_ ?_ ?_)
    · rw [← IsInducing.subtypeVal.isPreconnected_image, image_preimage_eq_of_subset hsub]
      exact isPreconnected_connectedComponentIn
    · exact mem_connectedComponentIn (mem_image_of_mem _ hy)
    · intro z hz
      obtain ⟨w, hw, hwz⟩ := connectedComponentIn_subset _ _ hz
      rwa [← Subtype.val_injective hwz]
  · rw [connectedComponentIn_eq_empty hy, connectedComponentIn_eq_empty, image_empty]
    rintro ⟨w, hw, hwy⟩
    exact hy (Subtype.val_injective hwy ▸ hw)

/-- (`I:Rk-open-comp`, p. 100) "Die Komponenten der Menge `R_k - E` sind wegen des Zusammenhanges
im kleinen von `R` und der endlichen Komponentenzahl von `R_k` nach einem bekannten Satz in `R_k`
offen." The known theorem (Hahn's) needs `R_k` to be locally connected, which does not follow from
the two reasons Menger gives alone: a closed connected subset of a square need not be locally
connected. It follows because `R` is a regular curve: "Jede reguläre Kurve ist (so wie jede ihrer
Teilkurven) zusammenhängend im kleinen" (Menger 1925, *Kurven*, Satz XXI, p. 300), and the
components of `R_k` are subcurves of `R`, or points; each is open in `R_k`, as one of finitely many
closed components, so `R_k` is locally connected. The statement holds for every closed `E`, the sets `E` of the
paper, which separate `B_k` and `B_{k+1}`, included. -/
theorem isOpen_connectedComponentIn_annulus (hX : IsRegularCurve X) {p : X} {U : ℕ → Set X}
    {n : ℕ → ℕ} (hU : IsMengerSequence p U n) (k : ℕ) {E : Set X} (hE : IsClosed E) (x : X) :
    IsOpen ((↑) ⁻¹' connectedComponentIn (annulus U k \ E) x : Set (annulus U k)) := by
  have := locallyConnectedSpace_annulus hX hU k
  set R := annulus U k
  by_cases hx : x ∈ R \ E
  · have hRE : R \ E = (↑) '' ((↑) ⁻¹' Eᶜ : Set R) := by
      rw [Subtype.image_preimage_coe, sdiff_eq]
    rw [hRE, show x = ((⟨x, hx.1⟩ : R) : X) from rfl, ← image_val_connectedComponentIn,
      preimage_image_eq _ Subtype.val_injective]
    exact External.Hahn1921.isOpen_connectedComponentIn
      (hE.isOpen_compl.preimage continuous_subtypeVal) _
  · rw [connectedComponentIn_eq_empty hx, preimage_empty]
    exact isOpen_empty

/-- (`I:Rk-nbhd`, p. 100) "Betrachten wir die Summe von `U_{k+1}(p)` und allen jenen Komponenten
der Menge `R_k - E`, welche Punkte mit `B_{k+1}` gemein haben! Man sieht leicht ein, dass diese
Summe eine Umgebung `U(p) ⊆ U_k(p)` ist, deren Begrenzung `B` Teil von `E` ist." Here `E` is a
closed set separating `B_k` and `B_{k+1}` in `R_k`. The argument Menger leaves to the reader: a
component of `R_k - E` meeting `B_{k+1}` misses `B_k`, since it is connected and `E` separates
the two, so it lies in `U k - U (k + 1)`; each component is open in `R_k`
(`isOpen_connectedComponentIn_annulus`), which makes the sum open; and a point of its frontier
outside `E` would lie in `R_k - E`, in a component that either meets `B_{k+1}` or meets the sum
near that point, and so would belong to the sum. -/
theorem nbhd_of_separating (hX : IsRegularCurve X) {p : X} {U : ℕ → Set X} {n : ℕ → ℕ}
    (hU : IsMengerSequence p U n) (k : ℕ) {E : Set X} (hE : IsClosed E)
    (hsep : SeparatesIn (annulus U k) E (frontier (U k)) (frontier (U (k + 1)))) :
    let W := U (k + 1) ∪ ⋃ (x) (_ : x ∈ annulus U k \ E)
      (_ : (connectedComponentIn (annulus U k \ E) x ∩ frontier (U (k + 1))).Nonempty),
      connectedComponentIn (annulus U k \ E) x
    IsOpen W ∧ p ∈ W ∧ W ⊆ U k ∧ frontier W ⊆ E := by
  intro W
  set R := annulus U k with hR
  set C : X → Set X := connectedComponentIn (R \ E) with hC
  have hCeq : ∀ {x y}, y ∈ C x → C x = C y := fun h => connectedComponentIn_eq h
  obtain ⟨M₁, M₂, hM, h₁, h₂, hA, hB⟩ := hsep
  have hUo := hU.isOpen
  have hcl : closure (U (k + 1)) ⊆ U k := hU.closure_subset k
  -- Membership in `W`.
  have hmemW : ∀ x y, (C x ∩ frontier (U (k + 1))).Nonempty → y ∈ C x → y ∈ W := by
    intro x y hxB hy
    refine Or.inr (mem_iUnion.2 ⟨x, mem_iUnion.2 ⟨?_, mem_iUnion.2 ⟨hxB, hy⟩⟩⟩)
    exact connectedComponentIn_nonempty_iff.1 ⟨y, hy⟩
  have hWcases : ∀ y ∈ W, y ∈ U (k + 1) ∨ ∃ x, (C x ∩ frontier (U (k + 1))).Nonempty ∧ y ∈ C x := by
    intro y hy
    rcases hy with hy | hy
    · exact Or.inl hy
    · simp only [mem_iUnion] at hy
      obtain ⟨x, -, hxB, hy⟩ := hy
      exact Or.inr ⟨x, hxB, hy⟩
  -- Each component of `R_k - E` is open in `R_k`: the trace on `R_k` of an open set of `R`.
  have hcomp_open : ∀ y, ∃ O, IsOpen O ∧ (y ∈ R \ E → y ∈ O) ∧ O ∩ R ⊆ C y := by
    intro y
    obtain ⟨O, hO, hOeq⟩ := isOpen_induced_iff.mp (isOpen_connectedComponentIn_annulus hX hU k hE y)
    refine ⟨O, hO, fun hy => ?_, fun z ⟨hzO, hzR⟩ => ?_⟩
    · have : (⟨y, hy.1⟩ : R) ∈ ((↑) ⁻¹' C y : Set R) := mem_connectedComponentIn hy
      rw [← hOeq] at this
      exact this
    · have : (⟨z, hzR⟩ : R) ∈ ((↑) ⁻¹' O : Set R) := hzO
      rw [hOeq] at this
      exact this
  -- A component of `R_k - E` meeting `B_{k+1}` misses `B_k`, so it lies in `U k - U (k + 1)`.
  have hCsub : ∀ x, (C x ∩ frontier (U (k + 1))).Nonempty → C x ⊆ U k \ U (k + 1) := by
    rintro x ⟨b, hbC, hbB⟩
    have hCRE : C x ⊆ R \ E := connectedComponentIn_subset _ _
    have hbM₂ : b ∈ M₂ := hB ⟨hbB, (hCRE hbC).2⟩
    have hCM₁ : ∀ z ∈ C x, z ∉ M₁ := by
      intro z hzC hzM₁
      have hcover : C x ⊆ (closure M₂)ᶜ ∪ (closure M₁)ᶜ := by
        intro t ht
        rcases (hM ▸ hCRE ht : t ∈ M₁ ∪ M₂) with htM | htM
        · exact Or.inl (disjoint_left.1 h₂ htM)
        · exact Or.inr (disjoint_right.1 h₁ htM)
      obtain ⟨t, htC, htu, htv⟩ := isPreconnected_connectedComponentIn _ _
        isClosed_closure.isOpen_compl isClosed_closure.isOpen_compl hcover
        ⟨z, hzC, disjoint_left.1 h₂ hzM₁⟩ ⟨b, hbC, disjoint_right.1 h₁ hbM₂⟩
      rcases (hM ▸ hCRE htC : t ∈ M₁ ∪ M₂) with htM | htM
      · exact htv (subset_closure htM)
      · exact htu (subset_closure htM)
    intro z hz
    obtain ⟨⟨hzcl, hzU1⟩, hzE⟩ := hCRE hz
    refine ⟨?_, hzU1⟩
    by_contra hzU
    have hzB : z ∈ frontier (U k) := by
      rw [(hUo k).frontier_eq]
      exact ⟨hzcl, hzU⟩
    exact hCM₁ z hz (hA ⟨hzB, hzE⟩)
  have hWU : W ⊆ U k := by
    intro y hy
    rcases hWcases y hy with hy | ⟨x, hxB, hy⟩
    · exact hcl (subset_closure hy)
    · exact (hCsub x hxB hy).1
  -- `W` is open.
  have hWo : IsOpen W := by
    rw [isOpen_iff_mem_nhds]
    intro y hy
    rcases hWcases y hy with hy | ⟨x, hxB, hyC⟩
    · exact Filter.mem_of_superset ((hUo (k + 1)).mem_nhds hy) subset_union_left
    · obtain ⟨O, hO, hyO, hOR⟩ := hcomp_open y
      have hyRE : y ∈ R \ E := connectedComponentIn_subset _ _ hyC
      refine Filter.mem_of_superset ((hO.inter (hUo k)).mem_nhds
        ⟨hyO hyRE, (hCsub x hxB hyC).1⟩) ?_
      rintro z ⟨hzO, hzU⟩
      by_cases hzU1 : z ∈ U (k + 1)
      · exact Or.inl hzU1
      · have hzC : z ∈ C y := hOR ⟨hzO, subset_closure hzU, hzU1⟩
        rw [← hCeq hyC] at hzC
        exact hmemW x z hxB hzC
  refine ⟨hWo, Or.inl (hU.mem (k + 1)), hWU, ?_⟩
  -- The frontier of `W` lies in `E`.
  intro y hy
  rw [hWo.frontier_eq] at hy
  obtain ⟨hycl, hyW⟩ := hy
  by_contra hyE
  have hyU1 : y ∉ U (k + 1) := fun h => hyW (Or.inl h)
  have hyRE : y ∈ R \ E := ⟨⟨closure_mono hWU hycl, hyU1⟩, hyE⟩
  by_cases hyB : y ∈ frontier (U (k + 1))
  · exact hyW (hmemW y y ⟨y, mem_connectedComponentIn hyRE, hyB⟩ (mem_connectedComponentIn hyRE))
  · have hycl1 : y ∉ closure (U (k + 1)) := by
      intro h
      apply hyB
      rw [(hUo (k + 1)).frontier_eq]
      exact ⟨h, hyU1⟩
    obtain ⟨O, hO, hyO, hOR⟩ := hcomp_open y
    obtain ⟨z, hzO, hzW⟩ := mem_closure_iff_nhds.mp hycl _
      ((hO.sdiff isClosed_closure).mem_nhds ⟨hyO hyRE, hycl1⟩)
    rcases hWcases z hzW with hz | ⟨x, hxB, hzC⟩
    · exact hzO.2 (subset_closure hz)
    · have hzCy : z ∈ C y := hOR ⟨hzO.1, (connectedComponentIn_subset _ _ hzC).1⟩
      have hCxy : C x = C y := by
        rw [hCeq hzC, ← hCeq hzCy]
      exact hyW (hmemW x y hxB (hCxy ▸ mem_connectedComponentIn hyRE))

/-- (`I:Rk-conn`, p. 100) "Für jedes `k` ist dann also die Menge `R_k` zwischen `B_k` und
`B_{k+1}` `n_k`-punktig zusammenhängend." A finite set of fewer than `n k` points separating
`B_k` and `B_{k+1}` in `R_k` would bound the neighbourhood of `nbhd_of_separating`, against the
choice of `U k`. -/
theorem annulus_nPointConnected (hX : IsRegularCurve X) {p : X} {U : ℕ → Set X} {n : ℕ → ℕ}
    (hU : IsMengerSequence p U n) (k : ℕ) :
    IsNPointConnected (annulus U k) (frontier (U k)) (frontier (U (k + 1))) (n k) := by
  have hUo := hU.isOpen
  have hcl : closure (U (k + 1)) ⊆ U k := hU.closure_subset k
  have hB1U : frontier (U (k + 1)) ⊆ U k := frontier_subset_closure.trans hcl
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro y hy
    rw [(hUo k).frontier_eq] at hy
    exact ⟨hy.1, fun h => hy.2 (hcl (subset_closure h))⟩
  · intro y hy
    refine ⟨subset_closure (hB1U hy), ?_⟩
    rw [(hUo (k + 1)).frontier_eq] at hy
    exact hy.2
  · rw [disjoint_left]
    intro y hyk hyk1
    rw [(hUo k).frontier_eq] at hyk
    exact hyk.2 (hB1U hyk1)
  · rw [isClosed_frontier.closure_eq]
    exact inter_subset_left
  · rw [isClosed_frontier.closure_eq]
    exact inter_subset_left
  · intro E _ hcard hsep
    obtain ⟨hWo, hpW, hWU, hWE⟩ := nbhd_of_separating hX hU k E.finite_toSet.isClosed hsep
    have h := (hU.le_encard_frontier k _ hWo hpW hWU).trans (Set.encard_le_encard hWE)
    rw [Set.encard_coe_eq_coe_finsetCard] at h
    norm_cast at h
    omega

/-- **Satz α** (`satz:alpha`, p. 99). "Für jedes `k` enthält die abgeschlossene Menge
`R_k = Ū_k(p) - U_{k+1}(p)` `n_k` paarweise fremde Bögen, von denen jeder einen Punkt von `B_k`
und einen Punkt von `B_{k+1}` verbindet." "Satz α ist demnach enthalten in Satz β": Satz β
applies to the space `R_k` with `P = B_k` and `Q = B_{k+1}`, and the arcs it gives in `R_k` are
arcs of `R`. -/
theorem satz_alpha (hX : IsRegularCurve X) {p : X} {U : ℕ → Set X} {n : ℕ → ℕ}
    (hU : IsMengerSequence p U n) (k : ℕ) :
    ∃ A : Fin (n k) → Set X, (∀ i, A i ⊆ annulus U k ∧
      ∃ a ∈ frontier (U k), ∃ b ∈ frontier (U (k + 1)), IsArc (A i) a b) ∧
      Pairwise (fun i j => Disjoint (A i) (A j)) := by
  have : CompactSpace X := hX.1.1
  set R := annulus U k
  have : CompactSpace R := isCompact_iff_compactSpace.mp (isCompact_annulus U hU.isOpen k)
  have hconn := annulus_nPointConnected hX hU k
  have hP : ((↑) ⁻¹' frontier (U k) : Set R).Finite :=
    (finite_of_encard_eq_coe (hU.encard_frontier k)).preimage Subtype.val_injective.injOn
  have hQ : ((↑) ⁻¹' frontier (U (k + 1)) : Set R).Finite :=
    (finite_of_encard_eq_coe (hU.encard_frontier (k + 1))).preimage Subtype.val_injective.injOn
  obtain ⟨A, hA, hdisj⟩ := satz_beta (annulus_isRegularPoint hX U k) hP hQ
    ((isNPointConnected_univ_preimage_val_iff hconn.1 hconn.2.1).2 hconn)
  refine ⟨fun i => (↑) '' A i, fun i => ?_, fun i j hij => ?_⟩
  · obtain ⟨a, ha, b, hb, harc⟩ := hA i
    exact ⟨Subtype.coe_image_subset _ _, a, ha, b, hb, harc.image_val⟩
  · exact (disjoint_image_iff Subtype.val_injective).2 (hdisj hij)

end Menger1927
