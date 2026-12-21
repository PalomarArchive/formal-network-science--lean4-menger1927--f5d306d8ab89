module

public import Menger1927.PartI.SatzAlpha
public import Mathlib.Topology.MetricSpace.Bounded

/-! # Part I, the Theorem (p. 98): the n-Beinsatz

"Eine reguläre Kurve enthält zu jedem Punkt `p` von `n`-ter Ordnung ein topologisches `n`-Bein mit
`p` als Scheitel, d. h. es lassen sich aus der Kurve `n` in `p` endende und sonst fremde Bögen
herausgreifen. Zu jedem Punkt von wachsender Ordnung enthält eine reguläre Kurve abzählbar viele in
ihm endende, sonst fremde Teilbögen mit gegen Null konvergierenden Durchmessern. Die Ordnung eines
Punktes `p` einer regulären Kurve ist also die größte Zahl `n` von der Eigenschaft, dass sich aus
der Kurve ein topologisches `n`-Bein mit `p` als Scheitel herausgreifen lässt."

Menger derives the Theorem from Satz α: "Unser Theorem gilt offenbar, wenn wir nachweisen: Satz α"
(p. 99). The proof chains the arcs of Satz α:

* `exists_subarc_between`: an arc from a closed set `E` to a closed set `F` disjoint from `E`
  contains an arc meeting `E` and `F` only in its ends. Shortened so, the arcs of Satz α in `R_k`
  start at every point of `B_k` (`exists_arcs`, `exists_arcSystem`).
* `ArcSystem`: arcs from the points of sets `B k` to points of `B (k + 1)` inside sets `R k`, as
  the shortened arcs of Satz α are.
* `ArcSystem.isArc_chainArc`, `ArcSystem.chainArc_inter_chainArc`: from a point of `B k`, the arc
  of `R k` that starts there, then the arc of `R (k + 1)` that starts at its end, and so on, form
  together with `p` an arc from that point to `p`; two such chains that differ at the later of
  their starting steps meet only in `p`.
-/

@[expose] public section

open Set Topology Filter

namespace Menger1927

/-! ### Chains of arcs -/

section Chain

variable {X : Type*}

/-- The points of the chain that starts at `x` at step `k₀`: `x` up to step `k₀`, then the images
under the maps `next k`. -/
def chainPt (next : ℕ → X → X) (k₀ : ℕ) (x : X) : ℕ → X
  | 0 => x
  | k + 1 => if k + 1 ≤ k₀ then x else next k (chainPt next k₀ x k)

theorem chainPt_self (next : ℕ → X → X) (k₀ : ℕ) (x : X) : chainPt next k₀ x k₀ = x := by
  cases k₀ with
  | zero => rfl
  | succ k => simp [chainPt]

theorem chainPt_succ (next : ℕ → X → X) {k₀ k : ℕ} (x : X) (h : k₀ ≤ k) :
    chainPt next k₀ x (k + 1) = next k (chainPt next k₀ x k) := by
  rw [chainPt, ite_eq_right (by omega)]

/-- The chain that starts at `x` at step `k₀`, with `p`: the arcs `arc k` from its points, from
step `k₀` on, together with `p`. -/
def chainArc (arc : ℕ → X → Set X) (next : ℕ → X → X) (p : X) (k₀ : ℕ) (x : X) : Set X :=
  insert p (⋃ j, arc (k₀ + j) (chainPt next k₀ x (k₀ + j)))

end Chain

section Arcs

variable {X : Type*} [TopologicalSpace X]

/-- The arcs of a leg indexed along an injective map form a leg. -/
theorem IsLeg.comp {ι κ : Type*} {p : X} {L : ι → Set X} (h : IsLeg p L) {f : κ → ι}
    (hf : Function.Injective f) : IsLeg p (L ∘ f) :=
  ⟨fun i => h.1 (f i), fun _ _ hij => h.2 (hf.ne hij)⟩

/-- An arc from a point of a closed set `E` to a point of a closed set `F` disjoint from `E`
contains an arc from a point of `E` to a point of `F` that meets `E` and `F` only in its ends. -/
theorem exists_subarc_between [T2Space X] {A E F : Set X} {a b : X} (h : IsArc A a b)
    (hE : IsClosed E) (hF : IsClosed F) (hEF : Disjoint E F) (ha : a ∈ E) (hb : b ∈ F) :
    ∃ c ∈ E, ∃ d ∈ F, ∃ A' ⊆ A, IsArc A' c d ∧ A' ∩ E = {c} ∧ A' ∩ F = {d} := by
  obtain ⟨d, hdF, A₁, hA₁A, hA₁, hA₁F⟩ :=
    h.exists_subarc_inter_eq_singleton hF (Set.disjoint_left.1 hEF ha) hb
  obtain ⟨c, hcE, A₂, hA₂A₁, hA₂, hA₂E⟩ :=
    hA₁.symm.exists_subarc_inter_eq_singleton hE (Set.disjoint_right.1 hEF hdF) ha
  refine ⟨c, hcE, d, hdF, A₂, hA₂A₁.trans hA₁A, hA₂.symm, hA₂E, ?_⟩
  refine Subset.antisymm ?_ (singleton_subset_iff.2 ⟨hA₂.left_mem, hdF⟩)
  rw [← hA₁F]
  exact fun x hx => ⟨hA₂A₁ hx.1, hx.2⟩

/-- Arcs `arc k x` from the points `x` of `B k` to points `next k x` of `B (k + 1)`, inside `R k`,
meeting `B k` only in `x` and `B (k + 1)` only in `next k x`, the arcs of one step from distinct
points disjoint; consecutive sets `R k` meet only in `B (k + 1)`, the others are disjoint, none
contains `p`, and the sets `R k` lie eventually in every neighbourhood of `p`. -/
structure ArcSystem (p : X) (B R : ℕ → Set X) (arc : ℕ → X → Set X) (next : ℕ → X → X) :
    Prop where
  isArc : ∀ k, ∀ x ∈ B k, IsArc (arc k x) x (next k x)
  subset : ∀ k, ∀ x ∈ B k, arc k x ⊆ R k
  next_mem : ∀ k, ∀ x ∈ B k, next k x ∈ B (k + 1)
  inter_left : ∀ k, ∀ x ∈ B k, arc k x ∩ B k = {x}
  inter_right : ∀ k, ∀ x ∈ B k, arc k x ∩ B (k + 1) = {next k x}
  disjoint : ∀ k, ∀ x ∈ B k, ∀ y ∈ B k, x ≠ y → Disjoint (arc k x) (arc k y)
  inter_succ : ∀ k, R k ∩ R (k + 1) ⊆ B (k + 1)
  disjoint_far : ∀ j k, j + 2 ≤ k → Disjoint (R j) (R k)
  not_mem : ∀ k, p ∉ R k
  eventually_subset : ∀ W ∈ 𝓝 p, ∀ᶠ k in atTop, R k ⊆ W

namespace ArcSystem

variable {p : X} {B R : ℕ → Set X} {arc : ℕ → X → Set X} {next : ℕ → X → X}

theorem chainPt_mem (hS : ArcSystem p B R arc next) {k₀ : ℕ} {x : X} (hx : x ∈ B k₀) :
    ∀ k, k₀ ≤ k → chainPt next k₀ x k ∈ B k := by
  intro k hk
  induction k, hk using Nat.le_induction with
  | base => rw [chainPt_self]; exact hx
  | succ k hk ih => rw [chainPt_succ next x hk]; exact hS.next_mem k _ ih

/-- A chain, with `p`, is an arc from its starting point to `p`. -/
theorem isArc_chainArc [T2Space X] (hS : ArcSystem p B R arc next) {k₀ : ℕ} {x : X}
    (hx : x ∈ B k₀) :
    IsArc (chainArc arc next p k₀ x) x p := by
  have hmem : ∀ j, chainPt next k₀ x (k₀ + j) ∈ B (k₀ + j) :=
    fun j => hS.chainPt_mem hx _ (Nat.le_add_right _ _)
  have hc : ∀ j, chainPt next k₀ x (k₀ + (j + 1)) =
      next (k₀ + j) (chainPt next k₀ x (k₀ + j)) :=
    fun j => chainPt_succ next x (Nat.le_add_right k₀ j)
  have key : IsArc (insert p (⋃ j, arc (k₀ + j) (chainPt next k₀ x (k₀ + j))))
      (chainPt next k₀ x (k₀ + 0)) p := by
    refine isArc_insert_iUnion (A := fun j => arc (k₀ + j) (chainPt next k₀ x (k₀ + j)))
      (a := fun j => chainPt next k₀ x (k₀ + j)) (fun j => ?_) (fun j => ?_) (fun i j hij => ?_)
      (fun j hpj => ?_) (fun W hW => ?_)
    · show IsArc _ _ (chainPt next k₀ x (k₀ + (j + 1)))
      rw [hc j]
      exact hS.isArc _ _ (hmem j)
    · show arc (k₀ + j) (chainPt next k₀ x (k₀ + j)) ∩
          arc (k₀ + (j + 1)) (chainPt next k₀ x (k₀ + (j + 1))) =
        {chainPt next k₀ x (k₀ + (j + 1))}
      refine Subset.antisymm (fun z hz => ?_) (singleton_subset_iff.2 ⟨?_, ?_⟩)
      · have hzB : z ∈ B (k₀ + j + 1) :=
          hS.inter_succ _ ⟨hS.subset _ _ (hmem j) hz.1, hS.subset _ _ (hmem (j + 1)) hz.2⟩
        have h : z ∈ arc (k₀ + (j + 1)) (chainPt next k₀ x (k₀ + (j + 1))) ∩ B (k₀ + (j + 1)) :=
          ⟨hz.2, hzB⟩
        rwa [hS.inter_left _ _ (hmem (j + 1))] at h
      · rw [hc j]
        exact (hS.isArc _ _ (hmem j)).right_mem
      · exact (hS.isArc _ _ (hmem (j + 1))).left_mem
    · exact (hS.disjoint_far _ _ (by omega)).mono (hS.subset _ _ (hmem i))
        (hS.subset _ _ (hmem j))
    · exact hS.not_mem _ (hS.subset _ _ (hmem j) hpj)
    · obtain ⟨N, hN⟩ := eventually_atTop.1 (hS.eventually_subset W hW)
      exact eventually_atTop.2 ⟨N, fun j hj => (hS.subset _ _ (hmem j)).trans (hN _ (by omega))⟩
  rwa [Nat.add_zero, chainPt_self] at key

/-- A point shared by the arc of one chain at step `k` and the arc of another at step `k + 1` is the
point of both chains at step `k + 1`. -/
theorem chainPt_eq_of_mem (hS : ArcSystem p B R arc next) {k₀ k₁ : ℕ} {x y : X} (hx : x ∈ B k₀)
    (hy : y ∈ B k₁) {k : ℕ} (hk₀ : k₀ ≤ k) (hk₁ : k₁ ≤ k + 1) {z : X}
    (hz : z ∈ arc k (chainPt next k₀ x k)) (hz' : z ∈ arc (k + 1) (chainPt next k₁ y (k + 1))) :
    chainPt next k₀ x (k + 1) = chainPt next k₁ y (k + 1) := by
  have hc := hS.chainPt_mem hx k hk₀
  have hd := hS.chainPt_mem hy (k + 1) hk₁
  have hzB : z ∈ B (k + 1) := hS.inter_succ k ⟨hS.subset _ _ hc hz, hS.subset _ _ hd hz'⟩
  have h1 : z ∈ arc k (chainPt next k₀ x k) ∩ B (k + 1) := ⟨hz, hzB⟩
  have h2 : z ∈ arc (k + 1) (chainPt next k₁ y (k + 1)) ∩ B (k + 1) := ⟨hz', hzB⟩
  rw [hS.inter_right _ _ hc, mem_singleton_iff] at h1
  rw [hS.inter_left _ _ hd, mem_singleton_iff] at h2
  rw [chainPt_succ next x hk₀, ← h1, h2]

/-- Two chains whose points differ at the later of their starting steps meet only in `p`. -/
theorem chainArc_inter_chainArc (hS : ArcSystem p B R arc next) {k₀ k₁ : ℕ} {x y : X}
    (hx : x ∈ B k₀) (hy : y ∈ B k₁)
    (hne : chainPt next k₀ x (max k₀ k₁) ≠ chainPt next k₁ y (max k₀ k₁)) :
    chainArc arc next p k₀ x ∩ chainArc arc next p k₁ y = {p} := by
  -- The points of the two chains differ at every step from the later start on.
  have hne' : ∀ k, max k₀ k₁ ≤ k → chainPt next k₀ x k ≠ chainPt next k₁ y k := by
    intro k hk
    induction k, hk using Nat.le_induction with
    | base => exact hne
    | succ k hk ih =>
      have hc := hS.chainPt_mem hx k (max_le_iff.1 hk).1
      have hd := hS.chainPt_mem hy k (max_le_iff.1 hk).2
      rw [chainPt_succ next x (max_le_iff.1 hk).1, chainPt_succ next y (max_le_iff.1 hk).2]
      intro heq
      refine Set.disjoint_left.1 (hS.disjoint k _ hc _ hd ih) (hS.isArc _ _ hc).right_mem ?_
      rw [heq]
      exact (hS.isArc _ _ hd).right_mem
  refine Subset.antisymm (fun z ⟨hz₀, hz₁⟩ => ?_) (singleton_subset_iff.2 ⟨mem_insert _ _,
    mem_insert _ _⟩)
  rcases hz₀ with rfl | hz₀
  · rfl
  rcases hz₁ with rfl | hz₁
  · rfl
  exfalso
  obtain ⟨i, hi⟩ := mem_iUnion.1 hz₀
  obtain ⟨j, hj⟩ := mem_iUnion.1 hz₁
  have hc := hS.chainPt_mem hx (k₀ + i) (Nat.le_add_right _ _)
  have hd := hS.chainPt_mem hy (k₁ + j) (Nat.le_add_right _ _)
  have hRi := hS.subset _ _ hc hi
  have hRj := hS.subset _ _ hd hj
  rcases (by omega : k₀ + i = k₁ + j ∨ k₀ + i + 1 = k₁ + j ∨ k₁ + j + 1 = k₀ + i ∨
      k₀ + i + 2 ≤ k₁ + j ∨ k₁ + j + 2 ≤ k₀ + i) with h | h | h | h | h
  · have hne'' := hne' (k₀ + i) (max_le (by omega) (by omega))
    rw [h] at hi hc hne''
    exact Set.disjoint_left.1 (hS.disjoint _ _ hc _ hd hne'') hi hj
  · refine hne' (k₀ + i + 1) (max_le (by omega) (by omega))
      (hS.chainPt_eq_of_mem hx hy (Nat.le_add_right _ _) (by omega) hi ?_)
    rw [h]
    exact hj
  · refine hne' (k₁ + j + 1) (max_le (by omega) (by omega))
      (hS.chainPt_eq_of_mem hy hx (Nat.le_add_right _ _) (by omega) hj ?_).symm
    rw [h]
    exact hi
  · exact Set.disjoint_left.1 (hS.disjoint_far _ _ h) hRi hRj
  · exact Set.disjoint_left.1 (hS.disjoint_far _ _ h) hRj hRi

end ArcSystem

end Arcs

variable {X : Type*} [MetricSpace X]

/-! ### The sets `B_k` and `R_k` -/

namespace IsMengerSequence

variable {p : X} {U : ℕ → Set X} {n : ℕ → ℕ}

theorem antitone (hU : IsMengerSequence p U n) : Antitone U :=
  antitone_nat_of_succ_le fun k => subset_closure.trans (hU.closure_subset k)

theorem closure_subset_of_lt (hU : IsMengerSequence p U n) {j k : ℕ} (h : j < k) :
    closure (U k) ⊆ U j := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_lt h
  exact (hU.closure_subset _).trans (hU.antitone (Nat.le_add_right j k))

theorem disjoint_frontier (hU : IsMengerSequence p U n) (k : ℕ) :
    Disjoint (frontier (U k)) (frontier (U (k + 1))) := by
  rw [Set.disjoint_left]
  intro x hx hx'
  rw [(hU.isOpen k).frontier_eq] at hx
  exact hx.2 (hU.closure_subset k (frontier_subset_closure hx'))

/-- `R_k ∩ R_{k+1} ⊆ B_{k+1}`. -/
theorem annulus_inter_annulus_succ (hU : IsMengerSequence p U n) (k : ℕ) :
    annulus U k ∩ annulus U (k + 1) ⊆ frontier (U (k + 1)) := by
  intro x hx
  simp only [annulus, mem_inter_iff, Set.mem_sdiff] at hx
  rw [(hU.isOpen _).frontier_eq]
  exact ⟨hx.2.1, hx.1.2⟩

/-- `R_j` and `R_k` are disjoint for `k ≥ j + 2`. -/
theorem disjoint_annulus (hU : IsMengerSequence p U n) {j k : ℕ} (h : j + 2 ≤ k) :
    Disjoint (annulus U j) (annulus U k) := by
  rw [Set.disjoint_left]
  intro x hxj hxk
  exact hxj.2 (hU.closure_subset_of_lt (by omega : j + 1 < k) hxk.1)

theorem not_mem_annulus (hU : IsMengerSequence p U n) (k : ℕ) : p ∉ annulus U k :=
  fun h => h.2 (hU.mem _)

theorem annulus_subset_closure (hU : IsMengerSequence p U n) {j k : ℕ} (h : j ≤ k) :
    annulus U k ⊆ closure (U j) :=
  fun _ hx => closure_mono (hU.antitone h) hx.1

theorem eventually_annulus_subset (hU : IsMengerSequence p U n) {W : Set X} (hW : W ∈ 𝓝 p) :
    ∀ᶠ k in atTop, annulus U k ⊆ W := by
  obtain ⟨N, hN⟩ := eventually_atTop.1 (hU.eventually_subset W hW)
  exact eventually_atTop.2 ⟨N + 1, fun k hk x hx =>
    hN N le_rfl (hU.closure_subset_of_lt (by omega : N < k) hx.1)⟩

end IsMengerSequence

/-- The arcs of Satz α, shortened: for every point `x` of `B_k`, an arc of `R_k` from `x` to a point
of `B_{k+1}`, meeting `B_k` only in `x` and `B_{k+1}` only in its end, the arcs from distinct points
disjoint. Their starting points are distinct points of `B_k`, as many as `B_k` has, hence all of
`B_k`. -/
theorem exists_arcs (hX : IsRegularCurve X) {p : X} {U : ℕ → Set X} {n : ℕ → ℕ}
    (hU : IsMengerSequence p U n) (k : ℕ) :
    ∃ (arc : X → Set X) (next : X → X),
      (∀ x ∈ frontier (U k), IsArc (arc x) x (next x) ∧ arc x ⊆ annulus U k ∧
        next x ∈ frontier (U (k + 1)) ∧ arc x ∩ frontier (U k) = {x} ∧
        arc x ∩ frontier (U (k + 1)) = {next x}) ∧
      ∀ x ∈ frontier (U k), ∀ y ∈ frontier (U k), x ≠ y → Disjoint (arc x) (arc y) := by
  obtain ⟨A, hA, hdisj⟩ := satz_alpha hX hU k
  have hshort : ∀ i, ∃ c ∈ frontier (U k), ∃ d ∈ frontier (U (k + 1)), ∃ A' ⊆ A i,
      IsArc A' c d ∧ A' ∩ frontier (U k) = {c} ∧ A' ∩ frontier (U (k + 1)) = {d} := by
    intro i
    obtain ⟨-, a, ha, b, hb, hab⟩ := hA i
    exact exists_subarc_between hab isClosed_frontier isClosed_frontier (hU.disjoint_frontier k)
      ha hb
  choose s hs e he A' hA'A hA' hA'B hA'B' using hshort
  have hinj : Function.Injective s := by
    intro i j hij
    by_contra hne
    refine Set.disjoint_left.1 (hdisj hne) (hA'A i (hA' i).left_mem) ?_
    rw [hij]
    exact hA'A j (hA' j).left_mem
  have hrange : range s = frontier (U k) := by
    refine (Set.finite_range s).eq_of_subset_of_encard_le (range_subset_iff.2 hs) ?_
    rw [hU.encard_frontier, hinj.encard_range, ENat.card_eq_coe_fintype_card, Fintype.card_fin]
  refine ⟨Function.extend s A' fun _ => ∅, Function.extend s e id, ?_, ?_⟩
  · intro x hx
    rw [← hrange] at hx
    obtain ⟨i, rfl⟩ := hx
    rw [hinj.extend_apply, hinj.extend_apply]
    exact ⟨hA' i, (hA'A i).trans (hA i).1, he i, hA'B i, hA'B' i⟩
  · intro x hx y hy hxy
    rw [← hrange] at hx hy
    obtain ⟨i, rfl⟩ := hx
    obtain ⟨j, rfl⟩ := hy
    rw [hinj.extend_apply, hinj.extend_apply]
    exact (hdisj fun h => hxy (congrArg s h)).mono (hA'A i) (hA'A j)

/-- The shortened arcs of Satz α, for all `k`, form an `ArcSystem` with the sets `B_k` and `R_k`. -/
theorem exists_arcSystem (hX : IsRegularCurve X) {p : X} {U : ℕ → Set X} {n : ℕ → ℕ}
    (hU : IsMengerSequence p U n) :
    ∃ (arc : ℕ → X → Set X) (next : ℕ → X → X),
      ArcSystem p (fun k => frontier (U k)) (annulus U) arc next := by
  choose arc next harc hdisj using exists_arcs hX hU
  exact ⟨arc, next, fun k x hx => (harc k x hx).1, fun k x hx => (harc k x hx).2.1,
    fun k x hx => (harc k x hx).2.2.1, fun k x hx => (harc k x hx).2.2.2.1,
    fun k x hx => (harc k x hx).2.2.2.2, hdisj, hU.annulus_inter_annulus_succ,
    fun _ _ h => hU.disjoint_annulus h, hU.not_mem_annulus,
    fun _ hW => hU.eventually_annulus_subset hW⟩

/-- A chain of the shortened arcs of Satz α starting at step `k₀` lies in `closure (U k₀)`. -/
theorem chainArc_subset_closure {p : X} {U : ℕ → Set X} {n : ℕ → ℕ}
    (hU : IsMengerSequence p U n) {arc : ℕ → X → Set X} {next : ℕ → X → X}
    (hS : ArcSystem p (fun k => frontier (U k)) (annulus U) arc next) {k₀ : ℕ} {x : X}
    (hx : x ∈ frontier (U k₀)) : chainArc arc next p k₀ x ⊆ closure (U k₀) := by
  refine insert_subset_iff.2 ⟨subset_closure (hU.mem k₀), iUnion_subset fun j => ?_⟩
  exact (hS.subset _ _ (hS.chainPt_mem hx _ (Nat.le_add_right _ _))).trans
    (hU.annulus_subset_closure (Nat.le_add_right _ _))

/-- **Theorem** (`thm:I`, p. 98), first sentence: a regular curve has an `n`-leg at every point
of order `n`. The proof chains together the arcs of Satz α; Menger leaves this to "offenbar"
(p. 99). -/
theorem theorem_I_leg (hX : IsRegularCurve X) {p : X} {n : ℕ} (hp : HasOrder p n) :
    ∃ L : Fin n → Set X, IsLeg p L := by
  obtain ⟨U, m, hU, hm, -⟩ := exists_isMengerSequence hX p
  obtain ⟨arc, next, hS⟩ := exists_arcSystem hX hU
  -- The `n` points of `B_0`, each the start of a chain.
  have hfin : (frontier (U 0)).Finite := Set.finite_of_encard_eq_coe (hU.encard_frontier 0)
  have := hfin.to_subtype
  have hcard : Nat.card (frontier (U 0)) = n := by
    rw [Nat.card_coe_set_eq]
    have := hfin.cast_ncard_eq
    rw [hU.encard_frontier, hm n hp 0] at this
    exact_mod_cast this
  set f : Fin n → X := fun i => ((Finite.equivFinOfCardEq hcard).symm i : X) with hfdef
  have hf : Function.Injective f :=
    Subtype.val_injective.comp (Finite.equivFinOfCardEq hcard).symm.injective
  have hfB : ∀ i, f i ∈ frontier (U 0) := fun i => ((Finite.equivFinOfCardEq hcard).symm i).2
  refine ⟨fun i => chainArc arc next p 0 (f i), fun i => ⟨f i, hS.isArc_chainArc (hfB i)⟩,
    fun i j hij => hS.chainArc_inter_chainArc (hfB i) (hfB j) ?_⟩
  rw [max_self, chainPt_self, chainPt_self]
  exact hf.ne hij

/-- **Theorem** (`thm:I-omega`, p. 98), second sentence: at every point of increasing order, a
regular curve has countably many arcs ending in it, otherwise disjoint, with diameters tending to
`0`. The proof chains together the arcs of Satz α; Menger leaves this to "offenbar" (p. 99). -/
theorem theorem_I_omega (hX : IsRegularCurve X) {p : X} (hp : HasOrderOmega p) :
    ∃ L : ℕ → Set X, IsLeg p L ∧ Tendsto (fun i => Metric.diam (L i)) atTop (𝓝 0) := by
  obtain ⟨U, n, hU, -, hn⟩ := exists_isMengerSequence hX p
  have hntop := (hn hp).2
  obtain ⟨arc, next, hS⟩ := exists_arcSystem hX hU
  have hBfin : ∀ k, (frontier (U k)).Finite :=
    fun k => Set.finite_of_encard_eq_coe (hU.encard_frontier k)
  -- The starting steps and points of the chains: the points of `B_0`, and the points of `B_{k+1}`
  -- that are not the end of an arc of `R_k`.
  set S : Set (ℕ × X) :=
    {q | q.2 ∈ frontier (U q.1) ∧ ∀ k, q.1 = k + 1 → q.2 ∉ next k '' frontier (U k)} with hSdef
  -- Chains from distinct starts differ at the later of their starting steps.
  have hne : ∀ q ∈ S, ∀ q' ∈ S, q ≠ q' →
      chainPt next q.1 q.2 (max q.1 q'.1) ≠ chainPt next q'.1 q'.2 (max q.1 q'.1) := by
    rintro ⟨k₀, x⟩ ⟨hx, hx'⟩ ⟨k₁, y⟩ ⟨hy, hy'⟩ hq
    dsimp only at hx hx' hy hy' ⊢
    rcases lt_trichotomy k₀ k₁ with h | rfl | h
    · obtain ⟨k, rfl⟩ : ∃ k, k₁ = k + 1 := ⟨k₁ - 1, by omega⟩
      rw [max_eq_right h.le, chainPt_self, chainPt_succ next x (by omega : k₀ ≤ k)]
      exact fun heq => hy' k rfl ⟨_, hS.chainPt_mem hx k (by omega), heq⟩
    · rw [max_self, chainPt_self, chainPt_self]
      exact fun heq => hq (by rw [heq])
    · obtain ⟨k, rfl⟩ : ∃ k, k₀ = k + 1 := ⟨k₀ - 1, by omega⟩
      rw [max_eq_left h.le, chainPt_self, chainPt_succ next y (by omega : k₁ ≤ k)]
      exact fun heq => hx' k rfl ⟨_, hS.chainPt_mem hy k (by omega), heq.symm⟩
  -- There are infinitely many starts: `n (k + 1) - n k` of them at step `k + 1`, and `n k → ∞`.
  have hSinf : S.Infinite := by
    intro hfin
    obtain ⟨K, hK⟩ := (hfin.image Prod.fst).bddAbove
    obtain ⟨k, hk, hlt⟩ : ∃ k, K ≤ k ∧ n k < n (k + 1) := by
      by_contra hcon
      push Not at hcon
      have hle : ∀ k, K ≤ k → n k ≤ n K := by
        intro k hk
        induction k, hk using Nat.le_induction with
        | base => exact le_rfl
        | succ k hk ih => exact (hcon k hk).trans ih
      obtain ⟨k, hk⟩ := ((hntop.eventually_gt_atTop (n K)).and (eventually_ge_atTop K)).exists
      exact absurd (hle k hk.2) (not_le.2 hk.1)
    obtain ⟨y, hyB, hy⟩ : ∃ y ∈ frontier (U (k + 1)), y ∉ next k '' frontier (U k) := by
      by_contra hcon
      push Not at hcon
      have := (encard_le_encard hcon).trans (encard_image_le (next k) (frontier (U k)))
      rw [hU.encard_frontier, hU.encard_frontier] at this
      exact absurd (by exact_mod_cast this) (not_le.2 hlt)
    have hyS : (k + 1, y) ∈ S := ⟨hyB, fun j hj => by
      obtain rfl : k = j := by omega
      exact hy⟩
    have : k + 1 ≤ K := hK ⟨_, hyS, rfl⟩
    omega
  set e := hSinf.natEmbedding S with hedef
  -- The starting steps of the enumerated starts tend to infinity, as each step has finitely many.
  have htend : Tendsto (fun i => (e i : ℕ × X).1) atTop atTop := by
    rw [tendsto_atTop]
    intro K
    have hT : {q : ℕ × X | q ∈ S ∧ q.1 < K}.Finite := by
      refine ((finite_lt_nat K).prod ((finite_lt_nat K).biUnion fun k _ => hBfin k)).subset ?_
      rintro ⟨k, x⟩ ⟨⟨hx, -⟩, hk⟩
      exact ⟨hk, mem_biUnion hk hx⟩
    have hfinK : {i | (e i : ℕ × X).1 < K}.Finite := by
      refine (hT.preimage (f := fun i => (e i : ℕ × X))
        (Subtype.val_injective.comp e.injective).injOn).subset ?_
      intro i hi
      exact ⟨(e i).2, hi⟩
    rw [← Nat.cofinite_eq_atTop]
    filter_upwards [hfinK.compl_mem_cofinite] with i hi
    simpa using hi
  refine ⟨fun i => chainArc arc next p (e i : ℕ × X).1 (e i : ℕ × X).2,
    ⟨fun i => ⟨_, hS.isArc_chainArc (e i).2.1⟩, fun i j hij =>
      hS.chainArc_inter_chainArc (e i).2.1 (e j).2.1
        (hne _ (e i).2 _ (e j).2 fun h => hij (e.injective (Subtype.ext h)))⟩, ?_⟩
  -- The chain from a start at step `k` lies in `closure (U k)`, which shrinks to `p`.
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨K, hK⟩ := eventually_atTop.1
    (hU.eventually_subset _ (Metric.ball_mem_nhds p (by positivity : (0 : ℝ) < ε / 4)))
  obtain ⟨N, hN⟩ := eventually_atTop.1 (htend.eventually_ge_atTop K)
  refine ⟨N, fun i hi => ?_⟩
  have hsub : chainArc arc next p (e i : ℕ × X).1 (e i : ℕ × X).2 ⊆ Metric.closedBall p (ε / 4) :=
    (chainArc_subset_closure hU hS (e i).2.1).trans
      ((closure_mono (hK _ (hN i hi))).trans Metric.closure_ball_subset_closedBall)
  have hdiam := Metric.diam_le_of_subset_closedBall (by positivity) hsub
  rw [Real.dist_eq, sub_zero, abs_of_nonneg Metric.diam_nonneg]
  linarith

/-- **Theorem** (`thm:I-order`, p. 98), third sentence: the order of a point of a regular curve is
the largest `n` such that the curve has an `n`-leg at `p`. Stated for every `m`: the curve has an
`m`-leg at `p` exactly when `p` is of order at most no number below `m` (for a point of order `n`,
exactly when `m ≤ n`; for a point of increasing order, for every `m`). At a point of order `n`
there is no leg of more than `n` arcs (`not_exists_leg_succ_of_hasOrder`), and the first two
sentences of the Theorem give the legs. -/
theorem theorem_I_order (hX : IsRegularCurve X) (p : X) (m : ℕ) :
    (∃ L : Fin m → Set X, IsLeg p L) ↔ ∀ k < m, ¬ OrderLE p k := by
  classical
  constructor
  · rintro ⟨L, hL⟩ k hk hle
    have hex : ∃ j, OrderLE p j := ⟨k, hle⟩
    have hord : HasOrder p (Nat.find hex) :=
      ⟨Nat.find_spec hex, fun j hj => Nat.find_min hex hj⟩
    have hfk : Nat.find hex ≤ k := Nat.find_min' hex hle
    exact not_exists_leg_succ_of_hasOrder hord
      ⟨L ∘ Fin.castLE (by omega), IsLeg.comp hL (Fin.castLE_injective _)⟩
  · intro h
    by_cases hex : ∃ j, OrderLE p j
    · have hord : HasOrder p (Nat.find hex) :=
        ⟨Nat.find_spec hex, fun j hj => Nat.find_min hex hj⟩
      have hm : m ≤ Nat.find hex := by
        by_contra hlt
        exact h _ (not_le.1 hlt) (Nat.find_spec hex)
      obtain ⟨L, hL⟩ := theorem_I_leg hX hord
      exact ⟨L ∘ Fin.castLE hm, IsLeg.comp hL (Fin.castLE_injective hm)⟩
    · push Not at hex
      obtain ⟨L, hL, -⟩ := theorem_I_omega hX ⟨hX.2 p, hex⟩
      exact ⟨L ∘ Fin.val, IsLeg.comp hL Fin.val_injective⟩

/-- (`I:arc-at-p`, pp. 98-99) "Sicherlich lässt sich zum Punkt `p` ein in ihm endender Bogen aus der
Kurve herausgreifen": every point of a regular curve with more than one point is the end of an arc
of the curve. The curve is locally connected (Menger 1925, Satz XXI), and two of its points are
joined by an arc (Mazurkiewicz, Moore, Menger). -/
theorem exists_isArc_end (hX : IsRegularCurve X) [Nontrivial X] (p : X) :
    ∃ (A : Set X) (q : X), IsArc A q p := by
  have : CompactSpace X := hX.1.1
  have : ConnectedSpace X := hX.1.2.1
  have : LocallyConnectedSpace X := hX.locallyConnectedSpace
  obtain ⟨q, hq⟩ := exists_ne p
  obtain ⟨A, -, hA⟩ := isOpen_univ.exists_isArc_of_isConnected isConnected_univ (mem_univ q)
    (mem_univ p) hq
  exact ⟨A, q, hA⟩

end Menger1927
