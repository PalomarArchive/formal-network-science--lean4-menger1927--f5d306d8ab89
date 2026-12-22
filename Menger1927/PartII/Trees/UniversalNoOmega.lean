module

public import ContinuumTheory.Dendrite.Pruning
public import Menger1927.PartII.Trees.UniversalCharacterization

/-! # Part II (p. 111): tree curves without points of order `ω`

"Es werde noch erwähnt, dass auch Bäume ohne Punkte der Ordnung `ω` existieren, die alle Bäume ohne
Punkte wachsender Ordnung topologisch enthalten." The paper gives no argument. The one used here
follows the embedding of p. 110:

* `IsDecomposition.exists_isNumbering`: the trees of the next step, numbered, with the points at
  which they are attached.
* `IsTreeCurve.exists_isTarget`: a tree curve `B` with more than one point is itself a system of
  arcs like the segments and triangles of `B_n`: the arcs `S w`, with trees attached at their
  branch points, two fewer than the order.
* `exists_isEmbedding_of_forall_denseOnArcs`: if for each branch point `y` of a tree curve `Y` the
  points of `B` of at least the order of `y` are dense on every arc of `B`, then `Y` embeds in `B`.
* `exists_isEmbedding_of_denseOnArcs`: if for every `m` the points of order greater than `m` are
  dense on every arc of `B`, every tree curve without points of order `ω` embeds in `B`.
* `exists_noOmega_denseOnArcs`: every tree curve whose branch points are of order `ω` and dense
  contains such a tree curve `B` without points of order `ω`.
-/

@[expose] public section

open Set Topology

namespace Menger1927

variable {Y : Type*} [MetricSpace Y]

/-- The trees of the next step of a decomposition can be numbered, and at each inner point of the
arc there are two fewer of them than the order of the point. -/
theorem IsDecomposition.exists_isNumbering {b : Set Y} {p : Y} {s : Set Y} {e : Y}
    {𝒞 : Set (Set Y)} (hs : IsDecomposition b p s e 𝒞) :
    ∃ (C : ℕ → Set Y) (r : ℕ → Y), IsNumbering 𝒞 s C r ∧
      (∀ k, (C k).Nonempty → r k ∈ s ∧ r k ≠ p ∧ r k ≠ e) ∧
      ∀ z ∈ s, z ≠ p → z ≠ e → attachedNumber {k | (C k).Nonempty} r z + 2 = cutNumber z := by
  obtain ⟨f, hf⟩ := countable_iff_exists_injOn.1 hs.countable
  have hsU : ∀ D ∈ 𝒞, ⋃₀ {D' ∈ 𝒞 | f D' = f D} = D := by
    intro D hD
    have : {D' ∈ 𝒞 | f D' = f D} = {D} := by aesop
    rw [this, sUnion_singleton]
  have hused : ∀ k, (⋃₀ {D ∈ 𝒞 | f D = k}).Nonempty → ∃ D ∈ 𝒞, f D = k ∧
      ⋃₀ {D ∈ 𝒞 | f D = k} = D := by
    rintro _ ⟨x, D, ⟨hD, rfl⟩, -⟩
    exact ⟨D, hD, rfl, hsU D hD⟩
  have hr : ∀ k, ∃ r : Y, ∀ D ∈ 𝒞, f D = k → r ∈ s ∧ r ≠ p ∧ r ≠ e ∧ D ∩ s = {r} := by
    intro k
    by_cases h : ∃ D ∈ 𝒞, f D = k
    · obtain ⟨D, hD, rfl⟩ := h
      obtain ⟨r, hrs, hrp, hre, -, hDr, -⟩ := hs.isTwig D hD
      refine ⟨r, fun D' hD' h => ?_⟩
      grind
    · exact ⟨p, fun D hD h' => absurd ⟨D, hD, h'⟩ h⟩
  choose r hr using hr
  have hne : ∀ D ∈ 𝒞, D.Nonempty := fun D hD =>
    let ⟨_, _, _, _, _, _, hT⟩ := hs.isTwig D hD
    hT.nontrivial.nonempty
  refine ⟨fun k => ⋃₀ {D ∈ 𝒞 | f D = k}, r,
    ⟨fun k hk => ?_, fun k hk => ?_, fun D hD => ⟨_, hsU D hD⟩, fun k l hkl hk h => ?_⟩,
    fun k hk => ?_, fun z hz hzp hze => ?_⟩
  · obtain ⟨D, hD, -, hDk⟩ := hused k hk
    exact hDk.symm ▸ hD
  · aesop
  · obtain ⟨D, hD, hfD, hDk⟩ := hused k hk
    obtain ⟨D', hD', hfD', hDl⟩ := hused l (h ▸ hk)
    grind
  · obtain ⟨D, hD, hfD, -⟩ := hused k hk
    grind
  · rw [← hs.encard z hz hzp hze, attachedNumber,
      ← (hf.mono (sep_subset 𝒞 fun B => z ∈ B)).encard_image]
    congr 2
    ext k
    constructor
    · rintro ⟨hk, rfl⟩
      obtain ⟨D, hD, hfD, -⟩ := hused k hk
      have h : r k ∈ D ∩ s := (hr k D hD hfD).2.2.2 ▸ mem_singleton _
      exact ⟨D, ⟨hD, h.1⟩, hfD⟩
    · rintro ⟨D, ⟨hD, hzD⟩, rfl⟩
      refine ⟨?_, ?_⟩
      · exact (hne D hD).mono (hsU D hD).ge
      · have h : z ∈ D ∩ s := ⟨hzD, hz⟩
        grind

/-- A tree curve with more than one point is a system of arcs in which the number of trees attached
at an inner point of an arc is two less than the order of the point. -/
theorem IsTreeCurve.exists_isTarget (hY : IsTreeCurve Y) [Nontrivial Y] :
    ∃ (c S : List ℕ → Set Y) (q e : List ℕ → Y), IsTarget c S q e ∧ (c []).Nonempty ∧
      ∀ w, (c w).Nonempty → ∀ z ∈ S w, z ≠ q w → z ≠ e w →
        targetNumber c q w z + 2 = cutNumber z := by
  obtain ⟨c, S, q, e, hsys, h0, -, -, h⟩ := exists_isArcSystem hY (Q := fun _ => True) trivial
    (P := fun _ _ p s e C r => IsArc s p e ∧
      (∀ k, (C k).Nonempty → r k ∈ s ∧ r k ≠ p ∧ r k ≠ e) ∧
      ∀ z ∈ s, z ≠ p → z ≠ e → attachedNumber {k | (C k).Nonempty} r z + 2 = cutNumber z)
    fun _ _ _ _ _ _ _ _ hs =>
      let ⟨C, r, hC, h⟩ := hs.exists_isNumbering
      ⟨C, r, hC, ⟨hs.isArc, h⟩, fun _ _ => trivial⟩
  have hne : ∀ k w, (c (k :: w)).Nonempty → (c w).Nonempty := fun k w hk =>
    hk.mono (hsys.cons_subset k w)
  exact ⟨c, S, q, e, ⟨hsys, fun w hw => (h w hw).2.2.1,
    fun k w hk => (h w (hne k w hk)).2.2.2.1 k hk⟩, h0 ▸ univ_nonempty,
    fun w hw => (h w hw).2.2.2.2⟩

/-- The embedding of p. 110 into a tree curve `B` with more than one point: if for each branch point
`y` of a tree curve `Y` the points of `B` of at least the order of `y` are dense on every arc of
`B`, then `Y` embeds in `B`. -/
theorem exists_isEmbedding_of_forall_denseOnArcs {B : Type*} [MetricSpace B] (hB : IsTreeCurve B)
    [Nontrivial B] (hY : IsTreeCurve Y)
    (hd : ∀ y : Y, 3 ≤ cutNumber y → DenseOnArcs {z : B | cutNumber y ≤ cutNumber z}) :
    ∃ f : Y → B, IsEmbedding f := by
  have := hB.isDendrite
  rcases subsingleton_or_nontrivial Y with hs | hs
  · obtain ⟨z, -, -⟩ := exists_pair_ne B
    exact ⟨fun _ => z, .of_subsingleton _⟩
  obtain ⟨c, S, q, e, hZ, h0, hnum⟩ := IsTreeCurve.exists_isTarget hB
  have hlabel : ∀ w, (c w).Nonempty → ∀ y : Y, 3 ≤ cutNumber y →
      S w ⊆ closure {z ∈ S w | cutNumber y ≤ targetNumber c q w z + 2} := by
    intro w hw y hy
    refine ((hd y hy).subset_closure (hZ.isArc w hw)).trans (closure_mono fun z hz => ⟨hz.1, ?_⟩)
    grind
  obtain ⟨f, hf, -, -⟩ := hZ.exists_isEmbedding hY h0 hlabel (full := False) False.elim
  exact ⟨f, hf⟩

/-- If for every `m` the points of order greater than `m` are dense on every arc of a tree curve `B`
with more than one point, every tree curve without points of order `ω` embeds in `B`. -/
theorem exists_isEmbedding_of_denseOnArcs {B : Type*} [MetricSpace B] (hB : IsTreeCurve B)
    [Nontrivial B] (hd : ∀ m : ℕ, DenseOnArcs {z : B | (m : ℕ∞) < cutNumber z})
    (hY : IsTreeCurve Y) (hYω : ∀ y : Y, cutNumber y ≠ ⊤) : ∃ f : Y → B, IsEmbedding f :=
  exists_isEmbedding_of_forall_denseOnArcs hB hY fun y _ => by
    obtain ⟨m, hm⟩ := ENat.ne_top_iff_exists.1 (hYω y)
    rw [← hm]
    exact (hd m).mono fun z (hz : (m : ℕ∞) < cutNumber z) => hz.le

/-- In a tree curve whose branch points are dense and of order `ω` there is a tree curve without
points of order `ω` in which for every `m` the branch points of order greater than `m` are dense on
every arc. -/
theorem exists_noOmega_denseOnArcs (hY : IsTreeCurve Y) [Nontrivial Y]
    (hd : Dense {y : Y | IsBranchPoint y}) (hω : ∀ y : Y, IsBranchPoint y → HasOrderENat y ⊤) :
    ∃ P : Set Y, IsTreeCurve P ∧ P.Nontrivial ∧ (∀ z : P, cutNumber z ≠ ⊤) ∧
      ∀ m : ℕ, DenseOnArcs {z : P | 3 ≤ cutNumber z ∧ (m : ℕ∞) < cutNumber z} := by
  have := hY.isDendrite
  simp only [isBranchPoint_iff_three_le_cutNumber, hasOrderENat_iff_cutNumber_eq] at hd hω
  obtain ⟨P, hPc, hPconn, hPn, hP, hPd⟩ := exists_isDendrite_cutNumber_lt_top hd hω
  exact ⟨P, hY.subtype hPc hPconn, hPn, fun z => (hP z).ne, hPd⟩

end Menger1927
