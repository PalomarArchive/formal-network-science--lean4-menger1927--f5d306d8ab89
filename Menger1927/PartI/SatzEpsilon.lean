module

public import ContinuumTheory
public import Menger1927.External.Menger1925.Decomposition
public import Mathlib.Topology.MetricSpace.Bounded
public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.Algebra.BigOperators.Fin

/-! # Part I: the system of continua, the ordinary curves `G_k`, and Satz ε (pp. 102-104)

For the proof of Satz β, Menger takes a compact space `K` all of whose points are regular, with
finitely many components, and finite sets `P` and `Q` in it, and forms:

* a system of continua `C_{i₁ ... i_k}` (`MengerSystem`): the continua of the first step cover `K`,
  meet pairwise in finite sets and contain at most one point of `P ∪ Q` each; each continuum of
  step `k - 1` is the union of finitely many continua of step `k`, which meet pairwise in finite
  sets; the largest diameter `d_k` of the continua of step `k` tends to `0`. The continua of step
  `k` are indexed by `Fin (m k)`, and each has a parent of step `k - 1` (`parent`): this is
  Menger's indexing `C_{i₁ ... i_k}` by sequences of indices.
* for every point `p` and step `k`, the union `C_k(p)` of the continua of step `k` containing `p`
  (`MengerSystem.star`);
* for every continuum `C` of step `k`, an ordinary curve `G ⊆ C` containing an arc between any two
  of the points of the boundary of `C` (the points it shares with the other continua of step `k`)
  and of the point of `P ∪ Q` in `C` (`OrdinarySubcurves`); their union is `G_k`. An ordinary curve
  is connected, as every curve; an ordinary one-dimensional set, such as `G_k`, need not be.

Satz ε: a finite set separating `P` and `Q` in `G_k` gives, through the sets `C_k(s)`, a set
separating `P` and `Q` in `K`.
-/

@[expose] public section

open Set Topology Filter

namespace Menger1927

variable {X : Type*} [MetricSpace X]

/-- The system of continua of p. 102 for the finite set `F = P ∪ Q`. The continua of step `k + 1`
of the paper are `C k`, indexed by `Fin (m k)`. Menger's conditions:
1) the continua of the first step cover the space, meet pairwise in finite sets, and each contains
   at most one point of `F`;
2) each continuum of step `k` is the union of the continua of step `k + 1` whose parent it is, and
   any two continua of step `k + 1` meet in a finite set;
3) the largest diameter of the continua of step `k` tends to `0`.
The continua are compact connected sets, a single point allowed: a component of the space may be a
point, while Menger's continua have more than one point. -/
structure MengerSystem (F : Set X) where
  /-- The number of continua of each step. -/
  m : ℕ → ℕ
  /-- The continua of each step. -/
  C : (k : ℕ) → Fin (m k) → Set X
  /-- The continuum of step `k` that a continuum of step `k + 1` belongs to. -/
  parent : (k : ℕ) → Fin (m (k + 1)) → Fin (m k)
  isCompact : ∀ k i, IsCompact (C k i)
  isConnected : ∀ k i, IsConnected (C k i)
  iUnion_zero : (⋃ i, C 0 i) = univ
  subsingleton_inter : ∀ i, (C 0 i ∩ F).Subsingleton
  finite_inter : ∀ k i j, i ≠ j → (C k i ∩ C k j).Finite
  subset_parent : ∀ k j, C (k + 1) j ⊆ C k (parent k j)
  eq_iUnion_children : ∀ k i, C k i = ⋃ (j) (_ : parent k j = i), C (k + 1) j
  tendsto_diam : Tendsto (fun k => ⨆ i, Metric.diam (C k i)) atTop (𝓝 0)

namespace MengerSystem

variable {F : Set X} (S : MengerSystem F)

/-- The largest diameter `d_k` of the continua of step `k`. -/
noncomputable def mesh (k : ℕ) : ℝ :=
  ⨆ i, Metric.diam (S.C k i)

/-- The boundary of a continuum of step `k`: the points it shares with the other continua of step
`k`. -/
def bd (k : ℕ) (i : Fin (S.m k)) : Set X :=
  S.C k i ∩ ⋃ (j) (_ : j ≠ i), S.C k j

/-- `C_k(p)`: the union of the continua of step `k` that contain `p` (p. 103). -/
def star (k : ℕ) (p : X) : Set X :=
  ⋃ (i) (_ : p ∈ S.C k i), S.C k i

/-- Every step covers the space: the continua of the first step do, and each continuum is the union
of its children. -/
theorem iUnion_eq_univ (k : ℕ) : (⋃ i, S.C k i) = univ := by
  induction k with
  | zero => exact S.iUnion_zero
  | succ k ih =>
    refine eq_univ_of_univ_subset ?_
    rw [← ih]
    refine iUnion_subset fun i => ?_
    rw [S.eq_iUnion_children k i]
    exact iUnion_subset fun j => iUnion_subset fun _ => subset_iUnion _ j

theorem exists_mem (k : ℕ) (x : X) : ∃ i, x ∈ S.C k i :=
  mem_iUnion.mp (S.iUnion_eq_univ k ▸ mem_univ x)

theorem isClosed (k : ℕ) (i : Fin (S.m k)) : IsClosed (S.C k i) :=
  (S.isCompact k i).isClosed

end MengerSystem

/-- (Menger 1925, Satz XX, applied to a subspace) A compact connected set all of whose points are
regular is, for every `ε > 0`, the union of finitely many continua of diameter less than `ε`, any
two of which meet in a finite set: the set is a regular curve as a subspace. -/
theorem exists_finite_decomposition_of_subset {K : Set X} (hK : IsCompact K) (hKc : IsConnected K)
    (hreg : ∀ x ∈ K, IsRegularPoint x) {ε : ℝ} (hε : 0 < ε) :
    ∃ (m : ℕ) (C : Fin m → Set X), (∀ i, IsCompact (C i) ∧ IsConnected (C i) ∧
      Metric.diam (C i) < ε) ∧ (⋃ i, C i) = K ∧ ∀ i j, i ≠ j → (C i ∩ C j).Finite := by
  obtain ⟨m, C, hC, hU, hI⟩ :=
    External.Menger1925.exists_finite_decomposition (hK.isRegularCurve_subtype hKc hreg) hε
  refine ⟨m, fun i => Subtype.val '' C i, fun i => ⟨(hC i).1.image continuous_subtypeVal,
    (hC i).2.1.image _ continuous_subtypeVal.continuousOn, ?_⟩, ?_, fun i j hij => ?_⟩
  · rw [isometry_subtypeVal.diam_image]
    exact (hC i).2.2
  · rw [← image_iUnion, hU, image_univ, Subtype.range_coe]
  · rw [← image_inter Subtype.val_injective]
    exact (hI i j hij).image _

/-- A finite family of continua any two of which meet in a finite set: a step of the system of
continua under construction. -/
private structure ContinuaFamily (X : Type*) [MetricSpace X] where
  n : ℕ
  A : Fin n → Set X
  isCompact : ∀ i, IsCompact (A i)
  isConnected : ∀ i, IsConnected (A i)
  finite_inter : ∀ i j, i ≠ j → (A i ∩ A j).Finite

/-- In a compact space all of whose points are regular, a finite family of continua meeting
pairwise in finite sets is refined, for every `ε > 0`, by a finite family of continua of diameter
less than `ε` meeting pairwise in finite sets: each continuum of the first family is decomposed by
Satz XX into continua of the second, its children. -/
private theorem ContinuaFamily.exists_refine (hreg : ∀ x : X, IsRegularPoint x)
    (A : ContinuaFamily X) {ε : ℝ} (hε : 0 < ε) :
    ∃ (B : ContinuaFamily X) (p : Fin B.n → Fin A.n), (∀ j, Metric.diam (B.A j) < ε) ∧
      (∀ j, B.A j ⊆ A.A (p j)) ∧ ∀ i, A.A i = ⋃ (j) (_ : p j = i), B.A j := by
  choose m B hB hBU hBf using fun i =>
    exists_finite_decomposition_of_subset (A.isCompact i) (A.isConnected i) (fun x _ => hreg x) hε
  let e : (Σ i, Fin (m i)) ≃ Fin (∑ i, m i) := finSigmaFinEquiv
  have hBA : ∀ i a, B i a ⊆ A.A i := fun i a => hBU i ▸ subset_iUnion (B i) a
  refine ⟨⟨∑ i, m i, fun j => B (e.symm j).1 (e.symm j).2, fun j => (hB _ _).1,
    fun j => (hB _ _).2.1, fun j j' hjj' => ?_⟩, fun j => (e.symm j).1, fun j => (hB _ _).2.2,
    fun j => hBA _ _, fun i => ?_⟩
  · obtain ⟨⟨i, a⟩, rfl⟩ := e.surjective j
    obtain ⟨⟨i', a'⟩, rfl⟩ := e.surjective j'
    rw [Equiv.symm_apply_apply, Equiv.symm_apply_apply]
    by_cases hii : i = i'
    · subst hii
      exact hBf i a a' fun h => hjj' (h ▸ rfl)
    · exact (A.finite_inter i i' hii).subset (inter_subset_inter (hBA i a) (hBA i' a'))
  · refine Subset.antisymm ?_ (iUnion₂_subset fun j hj => hj ▸ hBA _ _)
    conv_lhs => rw [← hBU i]
    refine iUnion_subset fun a => ?_
    refine subset_iUnion₂_of_subset (e ⟨i, a⟩) (by simp) ?_
    show B i a ⊆ B (e.symm (e ⟨i, a⟩)).1 (e.symm (e ⟨i, a⟩)).2
    rw [Equiv.symm_apply_apply]

/-- (`beta:system`, pp. 102-103) "Nach kurventheoretischen Sätzen existiert sicher ein System ...":
a compact space all of whose points are regular, with finitely many components, has a system of
continua for every finite set `F`. Menger cites Satz XX of *Kurven* (p. 300); the steps are built
from it recursively. Step `0`: each component of the space, a regular curve, is decomposed into
continua of diameter less than `1` and less than the least distance between two points of `F`;
step `k + 1`: each continuum of step `k`, a regular curve, is decomposed into continua of diameter
less than `1 / (k + 2)`, its children. Continua with different parents meet in finite sets because
their parents do. -/
theorem exists_mengerSystem [CompactSpace X] (hreg : ∀ x : X, IsRegularPoint x)
    (hcomp : Finite (ConnectedComponents X)) {F : Set X} (hF : F.Finite) :
    Nonempty (MengerSystem F) := by
  -- `δ`: at most the distance between any two distinct points of `F`.
  obtain ⟨δ, hδF, hδ⟩ : ∃ δ : ℝ, (∀ p ∈ F ×ˢ F, p.1 ≠ p.2 → δ ≤ dist p.1 p.2) ∧ 0 < δ := by
    refine (((Filter.eventually_all_finite (hF.prod hF)).mpr fun p _ => ?_).and
      self_mem_nhdsWithin).exists (f := 𝓝[>] (0 : ℝ))
    by_cases hp : p.1 = p.2
    · exact Filter.Eventually.of_forall fun _ h => absurd hp h
    · exact ((eventually_le_nhds (dist_pos.mpr hp)).filter_mono nhdsWithin_le_nhds).mono
        fun _ h _ => h
  -- The components of the space, a finite family of disjoint continua.
  have : Finite (ConnectedComponents X) := hcomp
  let ec : Fin (Nat.card (ConnectedComponents X)) ≃ ConnectedComponents X :=
    (Finite.equivFin _).symm
  have hcompEq : ∀ i, ∃ x, (ConnectedComponents.mk ⁻¹' {ec i} : Set X) = connectedComponent x :=
    fun i => by
      obtain ⟨x, hx⟩ := ConnectedComponents.surjective_coe (ec i)
      exact ⟨x, by rw [← hx, connectedComponents_preimage_singleton]⟩
  let comps : ContinuaFamily X :=
    { n := Nat.card (ConnectedComponents X)
      A := fun i => ConnectedComponents.mk ⁻¹' {ec i}
      isCompact := fun i => by
        obtain ⟨x, hx⟩ := hcompEq i
        rw [hx]
        exact isClosed_connectedComponent.isCompact
      isConnected := fun i => by
        obtain ⟨x, hx⟩ := hcompEq i
        rw [hx]
        exact isConnected_connectedComponent
      finite_inter := fun i j hij => by
        convert finite_empty
        refine eq_empty_iff_forall_notMem.mpr fun x ⟨hxi, hxj⟩ => hij (ec.injective ?_)
        exact (mem_singleton_iff.mp hxi).symm.trans (mem_singleton_iff.mp hxj) }
  have hcomps : (⋃ i, comps.A i) = univ :=
    eq_univ_of_forall fun x => mem_iUnion.mpr ⟨ec.symm (ConnectedComponents.mk x), by simp [comps]⟩
  -- Step `0`: the components decomposed into continua of diameter less than `min δ 1`; step
  -- `k + 1`: each continuum of step `k` decomposed into continua of diameter less than
  -- `1 / (k + 2)`.
  obtain ⟨A₀, p₀, hdiam₀, -, hunion₀⟩ :=
    comps.exists_refine hreg (lt_min hδ one_pos : 0 < min δ 1)
  choose next par hdiam hsub hunion using fun (A : ContinuaFamily X) (k : ℕ) =>
    A.exists_refine hreg (by positivity : (0 : ℝ) < 1 / ((k : ℝ) + 2))
  let seq : ℕ → ContinuaFamily X := fun k => Nat.rec A₀ (fun k s => next s k) k
  have hmesh : ∀ k, ⨆ i, Metric.diam ((seq k).A i) ≤ 1 / ((k : ℝ) + 1) := by
    intro k
    cases k with
    | zero =>
      refine Real.iSup_le (fun i => (hdiam₀ i).le.trans (min_le_right _ _)) zero_le_one |>.trans ?_
      norm_num
    | succ k =>
      refine Real.iSup_le (fun i => (hdiam (seq k) k i).le) (by positivity) |>.trans ?_
      push_cast
      rw [add_assoc, one_add_one_eq_two]
  refine ⟨{ m := fun k => (seq k).n
            C := fun k => (seq k).A
            parent := fun k => par (seq k) k
            isCompact := fun k => (seq k).isCompact
            isConnected := fun k => (seq k).isConnected
            iUnion_zero := ?_
            subsingleton_inter := ?_
            finite_inter := fun k => (seq k).finite_inter
            subset_parent := fun k => hsub (seq k) k
            eq_iUnion_children := fun k => hunion (seq k) k
            tendsto_diam := ?_ }⟩
  · refine eq_univ_of_univ_subset ?_
    rw [← hcomps]
    refine iUnion_subset fun i => ?_
    rw [hunion₀ i]
    exact iUnion₂_subset fun j _ => subset_iUnion A₀.A j
  · intro i a ha b hb
    by_contra hab
    have h₁ := hδF (a, b) ⟨ha.2, hb.2⟩ hab
    have h₂ := Metric.dist_le_diam_of_mem (A₀.isCompact i).isBounded ha.1 hb.1
    have h₃ := (hdiam₀ i).trans_le (min_le_left _ _)
    simp only at h₁
    linarith
  · exact squeeze_zero (fun k => Real.iSup_nonneg fun i => Metric.diam_nonneg) hmesh
      tendsto_one_div_add_atTop_nhds_zero_nat

/-- (`beta:closure-open`, p. 103) "Jedes der Kontinua `C_{i₁ ... i_k}` ist offenbar die
abgeschlossene Hülle einer in `K` offenen Menge, welche eine endliche Begrenzung besitzt, bestehend
aus den endlich vielen Punkten, die das Kontinuum mit den anderen Kontinua des `k`-ten Schrittes
gemein hat": the set `C \ bd C` of the points of `C` in no other continuum of its step is open, its
closure is `C` and its frontier is `bd C`. Menger's continua have more than one point; for a
one-point continuum the claim fails when another continuum of its step contains the point. Since
every step covers the space, `C \ bd C` is the complement of the union of the other continua of
the step, a closed set; a continuum of more than one point has no isolated point, so removing the
finite set `bd C` leaves a set dense in `C`. -/
theorem MengerSystem.closure_open {F : Set X} (S : MengerSystem F) (k : ℕ) (i : Fin (S.m k))
    (hi : (S.C k i).Nontrivial) :
    IsOpen (S.C k i \ S.bd k i) ∧ closure (S.C k i \ S.bd k i) = S.C k i ∧
      frontier (S.C k i \ S.bd k i) = S.bd k i ∧ (S.bd k i).Finite := by
  -- The union of the other continua of the step, a closed set.
  set U := ⋃ (j) (_ : j ≠ i), S.C k j with hU
  have hUc : IsClosed U :=
    isClosed_iUnion_of_finite fun j => isClosed_iUnion_of_finite fun _ => S.isClosed k j
  have hbd : S.bd k i = S.C k i ∩ U := rfl
  -- The step covers the space, so `C \ bd C` is the complement of `U`.
  have hdiff : S.C k i \ S.bd k i = Uᶜ := by
    ext x
    simp only [Set.mem_sdiff, hbd, mem_inter_iff, not_and, mem_compl_iff]
    constructor
    · rintro ⟨hx, h⟩
      exact h hx
    · intro hx
      obtain ⟨j, hj⟩ := S.exists_mem k x
      by_cases hji : j = i
      · subst hji
        exact ⟨hj, fun _ => hx⟩
      · exact absurd (mem_iUnion₂.mpr ⟨j, hji, hj⟩) hx
  have hopen : IsOpen (S.C k i \ S.bd k i) := hdiff ▸ hUc.isOpen_compl
  have hfin : (S.bd k i).Finite := by
    rw [hbd, hU, inter_iUnion₂]
    exact finite_iUnion fun j => finite_iUnion fun hj => S.finite_inter k i j (Ne.symm hj)
  -- A nontrivial continuum has no isolated points, so removing the finite set `bd C` leaves a
  -- dense subset.
  have hcl : closure (S.C k i \ S.bd k i) = S.C k i :=
    Subset.antisymm (closure_minimal sdiff_subset (S.isClosed k i))
      ((S.isConnected k i).isPreconnected.subset_closure_sdiff hi hfin)
  refine ⟨hopen, hcl, ?_, hfin⟩
  have hbdC : S.bd k i ⊆ S.C k i := inter_subset_left
  rw [hopen.frontier_eq, hcl, sdiff_sdiff_cancel_left hbdC]

/-- (`beta:Ck`, p. 103) "Jedem Punkt von `K` ist für jede natürliche Zahl `k` ein Kontinuum
`C_k(p)` zugeordnet, welches den Punkt `p` im Innern enthält und einen Durchmesser `< 2 d_k`
besitzt": `C_k(p)` is a neighbourhood of `p` of diameter at most `2 d_k`. Menger writes `< 2 d_k`;
the union of continua of diameter at most `d_k` through `p` has diameter at most `2 d_k`, and
`< 2 d_k` fails when two continua of largest diameter meet only in `p` with their far points at
distance `2 d_k`, so the statement reads `≤`. The complement of `C_k(p)` lies in the union of the
continua of step `k` not containing `p`, a closed set missing `p`. -/
theorem MengerSystem.star_mem_nhds_and_diam_le {F : Set X} (S : MengerSystem F) (k : ℕ) (p : X) :
    S.star k p ∈ 𝓝 p ∧ Metric.diam (S.star k p) ≤ 2 * S.mesh k := by
  -- The continua of the step not containing `p` form a closed set missing `p`, and the step
  -- covers the space.
  set N := ⋃ (i) (_ : p ∉ S.C k i), S.C k i with hN
  have hNc : IsClosed N :=
    isClosed_iUnion_of_finite fun i => isClosed_iUnion_of_finite fun _ => S.isClosed k i
  have hpN : p ∉ N := fun h => by
    obtain ⟨i, hi, hpi⟩ := mem_iUnion₂.mp h
    exact hi hpi
  refine ⟨Filter.mem_of_superset (hNc.isOpen_compl.mem_nhds hpN) fun x hx => ?_, ?_⟩
  · obtain ⟨i, hi⟩ := S.exists_mem k x
    by_cases hpi : p ∈ S.C k i
    · exact mem_iUnion₂.mpr ⟨i, hpi, hi⟩
    · exact absurd (mem_iUnion₂.mpr ⟨i, hpi, hi⟩) hx
  · have hle : ∀ i, Metric.diam (S.C k i) ≤ S.mesh k := fun i => by
      unfold MengerSystem.mesh
      exact le_ciSup (f := fun i => Metric.diam (S.C k i)) (Set.finite_range _).bddAbove i
    have hmesh : 0 ≤ S.mesh k := Real.iSup_nonneg fun i => Metric.diam_nonneg
    refine Metric.diam_le_of_forall_dist_le (by linarith) fun x hx y hy => ?_
    obtain ⟨i, hpi, hxi⟩ := mem_iUnion₂.mp hx
    obtain ⟨j, hpj, hyj⟩ := mem_iUnion₂.mp hy
    calc dist x y ≤ dist x p + dist p y := dist_triangle x p y
      _ ≤ Metric.diam (S.C k i) + Metric.diam (S.C k j) :=
          add_le_add (Metric.dist_le_diam_of_mem (S.isCompact k i).isBounded hxi hpi)
            (Metric.dist_le_diam_of_mem (S.isCompact k j).isBounded hpj hyj)
      _ ≤ 2 * S.mesh k := by linarith [hle i, hle j]

/-- (`beta:ordinary-sub`, p. 103) "Ist nun irgend eine reguläre Kurve `R` und eine endliche
Teilmenge `E` von `R` gegeben, so existiert stets eine gewöhnliche Kurve `G ⊆ R`, welche zu je zwei
Punkten von `E` einen sie verbindenden Bogen enthält." A curve is a continuum of more than one
point, and an ordinary curve is a curve, so `G` is connected and has more than one point. It
contains `E`, which follows from the arcs unless `E` is a single point.

Menger gives no argument. The curve is built one point at a time, as the space of an arc graph any
two points of which are joined by an arc in it, starting from the points of `E` and two points of
`R`: an arc from the new point to the graph (the regular curve is locally connected, so the arc
theorem applies), cut at its first point on the graph, is added as an edge, after splitting the
edge through that point. Every point of the space is the end of an arc in it, and an arc in the
space lies in the union of the edges, so that union is the whole space, the ordinary curve `G`. -/
theorem exists_ordinaryCurve_joining [Nontrivial X] (hX : IsRegularCurve X) {E : Set X}
    (hE : E.Finite) :
    ∃ G : Set X, IsOrdinaryCurve G ∧ IsConnected G ∧ E ⊆ G ∧
      ∀ a ∈ E, ∀ b ∈ E, a ≠ b → ∃ A ⊆ G, IsArc A a b := by
  obtain ⟨x₀, y₀, hxy₀⟩ := exists_pair_ne X
  have : CompactSpace X := hX.1.1
  have : ConnectedSpace X := hX.1.2.1
  have : LocallyConnectedSpace X := hX.locallyConnectedSpace
  -- Any two distinct points of the regular curve are joined by an arc.
  have harc : ∀ a b : X, a ≠ b → ∃ A, IsArc A a b := fun a b hab => by
    obtain ⟨A, -, hA⟩ :=
      isOpen_univ.exists_isArc_of_isConnected isConnected_univ (mem_univ a) (mem_univ b) hab
    exact ⟨A, hA⟩
  -- An arc graph with the points of `E` and two other points among its vertices, any two points of
  -- whose space are joined by an arc in it; built one point at a time.
  have key : ∃ Γ : ArcGraph X, insert x₀ (insert y₀ E) ⊆ (Γ.V : Set X) ∧
      ∀ x ∈ Γ.space, ∀ y ∈ Γ.space, x ≠ y → ∃ A ⊆ Γ.space, IsArc A x y := by
    refine Set.Finite.induction_on (motive := fun E _ => ∃ Γ : ArcGraph X, E ⊆ Γ.V ∧
      ∀ x ∈ Γ.space, ∀ y ∈ Γ.space, x ≠ y → ∃ A ⊆ Γ.space, IsArc A x y) _
      ((hE.insert y₀).insert x₀) ?_ ?_
    · obtain ⟨Γ, hΓ, -⟩ := ArcGraph.exists_space_eq (∅ : Finset X)
      refine ⟨Γ, empty_subset _, fun x hx => ?_⟩
      rw [hΓ] at hx
      simp at hx
    · intro e E' _ _ ⟨Γ, hEΓ, hΓ⟩
      by_cases he : e ∈ Γ.space
      · -- `e` lies on the graph: make it a vertex.
        obtain ⟨Γ', hsp, hV, heV⟩ := Γ.exists_subdivide he
        exact ⟨Γ', insert_subset heV (hEΓ.trans hV), hsp ▸ hΓ⟩
      obtain ⟨y, hy⟩ | hne := Γ.space.eq_empty_or_nonempty.symm
      · -- An arc from `e` to the graph, cut at its first point `c` on the graph, which is made
        -- a vertex; the arc is added as an edge.
        obtain ⟨A, hA⟩ := harc e y fun h => he (h ▸ hy)
        obtain ⟨c, hc, A', -, hA', hA'Γ⟩ :=
          hA.exists_subarc_inter_eq_singleton Γ.isClosed_space he hy
        obtain ⟨Γ₁, hsp₁, hV₁, hcV₁⟩ := Γ.exists_subdivide hc
        obtain ⟨Γ₂, hsp₂, hV₂, heV₂⟩ := Γ₁.exists_addEdge hA' hcV₁ (by rw [hsp₁]; exact hA'Γ.subset)
        refine ⟨Γ₂, insert_subset heV₂ (hEΓ.trans (hV₁.trans hV₂)), ?_⟩
        rw [hsp₂, hsp₁]
        exact exists_isArc_union_of_inter_eq_singleton hΓ hA' hA'Γ
      · -- The graph is empty, and so is `E'`: the graph with the single vertex `e`.
        obtain ⟨Γ', hΓ', heV⟩ := ArcGraph.exists_space_eq ({e} : Finset X)
        refine ⟨Γ', ?_, ?_⟩
        · rw [heV, Finset.coe_singleton]
          refine insert_subset_iff.mpr ⟨mem_singleton e, fun v hv => ?_⟩
          have : v ∈ Γ.space := Or.inl (hEΓ hv)
          rw [hne] at this
          exact absurd this (notMem_empty v)
        · rw [hΓ', Finset.coe_singleton]
          intro x hx y hy hxy
          exact absurd ((mem_singleton_iff.mp hx).trans (mem_singleton_iff.mp hy).symm) hxy
  obtain ⟨Γ, hEΓ, hΓ⟩ := key
  have hx₀ : x₀ ∈ Γ.space := Or.inl (hEΓ (mem_insert _ _))
  have hy₀ : y₀ ∈ Γ.space := Or.inl (hEΓ (mem_insert_of_mem _ (mem_insert _ _)))
  have hEΓ' : E ⊆ Γ.space := fun x hx =>
    Or.inl (hEΓ (mem_insert_of_mem _ (mem_insert_of_mem _ hx)))
  -- An arc in the space of the graph lies in the closure of its points that are not vertices, so in
  -- the union of the edges; every point of the space is the end of an arc in it.
  have hedges : Γ.space = ⋃ i, Γ.edge i := by
    refine Subset.antisymm (fun x hx => ?_) (iUnion_subset Γ.edge_subset_space)
    obtain ⟨y, hy, hxy⟩ : ∃ y ∈ Γ.space, x ≠ y := by
      by_cases h : x = x₀
      · exact ⟨y₀, hy₀, h ▸ hxy₀⟩
      · exact ⟨x₀, hx₀, h⟩
    obtain ⟨A, hAΓ, hA⟩ := hΓ x hx y hy hxy
    have hcl : IsClosed (⋃ i, Γ.edge i) := isClosed_iUnion_of_finite fun i => (Γ.isArc i).isClosed
    refine (hA.isConnected.isPreconnected.subset_closure_sdiff
      ⟨x, hA.left_mem, y, hA.right_mem, hxy⟩ Γ.V.finite_toSet).trans (closure_minimal ?_ hcl)
      hA.left_mem
    rintro z ⟨hzA, hzV⟩
    exact (hAΓ hzA).resolve_left hzV
  refine ⟨Γ.space, ⟨Γ.m, Γ.edge, Γ.src, Γ.tgt, Γ.isArc, hedges, Γ.inter_subset⟩, ⟨⟨x₀, hx₀⟩, ?_⟩,
    hEΓ', fun a ha b hb => hΓ a (hEΓ' ha) b (hEΓ' hb)⟩
  refine isPreconnected_of_forall_pair fun x hx y hy => ?_
  by_cases hxy : x = y
  · exact ⟨{x}, singleton_subset_iff.2 hx, rfl, hxy ▸ rfl, isPreconnected_singleton⟩
  · obtain ⟨A, hAΓ, hA⟩ := hΓ x hx y hy hxy
    exact ⟨A, hAΓ, hA.left_mem, hA.right_mem, hA.isConnected.isPreconnected⟩

/-- The ordinary curves `G_{i₁ ... i_k}` of p. 103: for each continuum `C` of step `k`, an ordinary
curve `G ⊆ C`, connected as every curve, containing the points of the boundary of `C` and of
`F ∩ C`, and an arc joining any two of them. The curve of a one-point continuum, which Menger does
not have, is the point. Menger does not say that `G` contains the boundary of `C` and `F ∩ C`, which
follows from the arcs when these are more than one point; when they are one point, his proof of
Satz ε needs it. -/
structure OrdinarySubcurves {F : Set X} (S : MengerSystem F) where
  /-- The ordinary curve chosen in each continuum. -/
  G : (k : ℕ) → Fin (S.m k) → Set X
  isOrdinaryCurve : ∀ k i, (S.C k i).Nontrivial → IsOrdinaryCurve (G k i)
  isConnected : ∀ k i, IsConnected (G k i)
  subset : ∀ k i, G k i ⊆ S.C k i
  special_subset : ∀ k i, S.bd k i ∪ (F ∩ S.C k i) ⊆ G k i
  joins : ∀ k i, ∀ a ∈ S.bd k i ∪ (F ∩ S.C k i), ∀ b ∈ S.bd k i ∪ (F ∩ S.C k i), a ≠ b →
    ∃ A ⊆ G k i, IsArc A a b

/-- `G_k` (p. 103): the union of the ordinary curves of step `k`. -/
def OrdinarySubcurves.union {F : Set X} {S : MengerSystem F} (G : OrdinarySubcurves S) (k : ℕ) :
    Set X :=
  ⋃ i, G.G k i

/-- (`beta:Ck-continuum`, p. 103) "ein Kontinuum `C_k(p)`": the union of the continua of step `k`
containing `p` is compact and connected. -/
theorem MengerSystem.isCompact_star {F : Set X} (S : MengerSystem F) (k : ℕ) (p : X) :
    IsCompact (S.star k p) ∧ IsConnected (S.star k p) := by
  obtain ⟨i, hi⟩ : ∃ i, p ∈ S.C k i := by
    have : p ∈ ⋃ i, S.C k i := by rw [S.iUnion_eq_univ k]; exact mem_univ p
    simpa using this
  have hstar : S.star k p = ⋃ j : {i // p ∈ S.C k i}, S.C k j.1 := by
    ext x
    simp [MengerSystem.star]
  rw [hstar]
  refine ⟨isCompact_iUnion fun j => S.isCompact k j.1, ⟨p, mem_iUnion.2 ⟨⟨i, hi⟩, hi⟩⟩, ?_⟩
  exact isPreconnected_iUnion ⟨p, mem_iInter.2 fun j => j.2⟩ fun j => (S.isConnected k j.1).2

/-- **Satz ε** (`satz:epsilon`, p. 103). "Ist `S = {s₁, s₂, ..., s_r}` eine endliche Menge, welche
`P` und `Q` in `G_k` trennt, dann ist ... `C(S) = Σ C_k(s_i)` eine `P` und `Q` in `K` trennende
Menge." The proof is Menger's (pp. 103-104). Let `G_k - S = G' + G''` be the separation. The sides
`K'` and `K''` are the points outside `C(S)` of the continua of step `k` that have a point in common
with `G'`, respectively with `G''`. If the closures of `K'` and `K''` had a common point `a`, it
would be in a continuum `C'` meeting `G'` and in a continuum `C''` meeting `G''`, both with a point
outside `C(S)`, so that their interiors miss `C(S)`. A continuum is the closure of its interior
(`beta:closure-open`), and every point of `S` is in the interior of `C(S)` (`beta:Ck`), so `C'` and
`C''` have no point of `S`; a continuum of one point outside `C(S)` has none either. The curve of `C'` is connected and misses `S`, so it lies in `G'` ("nun
ist `C' . G' = G_{i₁ ... i_k}`"), and the curve of `C''` lies in `G''`. So `C'` and `C''` are
different, `a` is a boundary point of both, and it lies on both curves, in `G'` and in `G''`: a
contradiction.

The statement needs nothing of the space beyond the system of continua and the curves: it holds
without Menger's standing assumptions (a compact space of regular points with finitely many
components). -/
theorem satz_epsilon {P Q : Set X} (S : MengerSystem (P ∪ Q)) (G : OrdinarySubcurves S) (k : ℕ)
    {T : Finset X} (hT : SeparatesIn (G.union k) T P Q) :
    SeparatesIn univ (⋃ s ∈ T, S.star k s) P Q := by
  obtain ⟨M₁, M₂, hM, h₁, h₂, hP, hQ⟩ := hT
  set CS := ⋃ s ∈ T, S.star k s with hCS
  have hM₁₂ : Disjoint M₁ M₂ := h₂.mono_right subset_closure
  -- A continuum with a point outside `C(S)` has no point of `S`: its interior misses `C(S)`, the
  -- continuum is the closure of its interior, and "jeder Punkt von `S` liegt ja im Innern der zu
  -- `K' + K''` fremden Menge `C(S)`".
  have hout : ∀ i, ∀ x ∈ S.C k i, x ∉ CS → Disjoint (S.C k i) (T : Set X) := by
    intro i x hxi hx
    refine disjoint_left.mpr fun s hsi hsT => hx ?_
    have hSC : CS ∈ 𝓝 s := Filter.mem_of_superset (S.star_mem_nhds_and_diam_le k s).1
      (subset_iUnion₂_of_subset s hsT Subset.rfl)
    by_cases hi : (S.C k i).Nontrivial
    · obtain ⟨-, hcl, -, -⟩ := S.closure_open k i hi
      obtain ⟨y, hyCS, hy⟩ := mem_closure_iff_nhds.mp (hcl.symm ▸ hsi) CS hSC
      obtain ⟨t, htT, hyt⟩ := mem_iUnion₂.mp hyCS
      obtain ⟨j, htj, hyj⟩ := mem_iUnion₂.mp hyt
      by_cases hji : j = i
      · exact mem_iUnion₂.mpr ⟨t, htT, mem_iUnion₂.mpr ⟨i, hji ▸ htj, hxi⟩⟩
      · exact absurd ⟨hy.1, mem_iUnion₂.mpr ⟨j, hji, hyj⟩⟩ hy.2
    · exact not_nontrivial_iff.mp hi hsi hxi ▸ mem_of_mem_nhds hSC
  have hTCS : ∀ s ∈ T, s ∈ CS := fun s hs => by
    obtain ⟨i, hi⟩ := S.exists_mem k s
    exact mem_iUnion₂.mpr ⟨s, hs, mem_iUnion₂.mpr ⟨i, hi, hi⟩⟩
  have hGM : ∀ i, Disjoint (S.C k i) (T : Set X) → G.G k i ⊆ M₁ ∪ M₂ := fun i hi x hx => by
    rw [hM]
    exact ⟨mem_iUnion.mpr ⟨i, hx⟩, disjoint_left.mp hi (G.subset k i hx)⟩
  -- A point of `G_k` in a continuum lies on the curve of the continuum: on the curve of another
  -- continuum, it is a boundary point.
  have hCG : ∀ i, S.C k i ∩ G.union k ⊆ G.G k i := by
    rintro i x ⟨hxi, hx⟩
    obtain ⟨j, hj⟩ := mem_iUnion.mp hx
    by_cases hji : j = i
    · exact hji ▸ hj
    · exact G.special_subset k i (Or.inl ⟨hxi, mem_iUnion₂.mpr ⟨j, hji, G.subset k j hj⟩⟩)
  have hMG : M₁ ∪ M₂ ⊆ G.union k := hM ▸ sdiff_subset
  -- The curve of a continuum without points of `S` lies in the side that the continuum meets.
  have hside₁ : ∀ i, Disjoint (S.C k i) (T : Set X) → (S.C k i ∩ M₁).Nonempty → G.G k i ⊆ M₁ := by
    rintro i hi ⟨x, hxi, hx⟩
    refine ((G.isConnected k i).isPreconnected.subset_or_subset_of_separated h₁ h₂
      (hGM i hi)).resolve_right fun h => disjoint_left.mp hM₁₂ hx (h ?_)
    exact hCG i ⟨hxi, hMG (Or.inl hx)⟩
  have hside₂ : ∀ i, Disjoint (S.C k i) (T : Set X) → (S.C k i ∩ M₂).Nonempty → G.G k i ⊆ M₂ := by
    rintro i hi ⟨x, hxi, hx⟩
    refine ((G.isConnected k i).isPreconnected.subset_or_subset_of_separated h₁ h₂
      (hGM i hi)).resolve_left fun h => disjoint_left.mp hM₁₂ (h ?_) hx
    exact hCG i ⟨hxi, hMG (Or.inr hx)⟩
  -- The two sides `K'` and `K''`. A point of the closure of a side lies in a continuum meeting `G'`
  -- (`G''`), with a point outside `C(S)`.
  let K : Set X → Set X := fun M => ⋃ i ∈ {i | (S.C k i ∩ M).Nonempty}, (S.C k i \ CS)
  have hcl : ∀ M, ∀ a ∈ closure (K M), ∃ i, a ∈ S.C k i ∧ (S.C k i ∩ M).Nonempty ∧
      Disjoint (S.C k i) (T : Set X) := by
    intro M a ha
    rw [(Set.toFinite _).closure_biUnion] at ha
    obtain ⟨i, hi, hai⟩ := mem_iUnion₂.mp ha
    obtain ⟨x, hxi, hx⟩ := closure_nonempty_iff.mp ⟨a, hai⟩
    exact ⟨i, closure_minimal sdiff_subset (S.isClosed k i) hai, hi, hout i x hxi hx⟩
  have hdisj : Disjoint (closure (K M₁)) (closure (K M₂)) := by
    refine disjoint_left.mpr fun a ha₁ ha₂ => ?_
    obtain ⟨i, hai, hi, hiT⟩ := hcl M₁ a ha₁
    obtain ⟨j, haj, hj, hjT⟩ := hcl M₂ a ha₂
    have hG₁ := hside₁ i hiT hi
    have hG₂ := hside₂ j hjT hj
    have hij : i ≠ j := by
      rintro rfl
      obtain ⟨x, hx⟩ := (G.isConnected k i).nonempty
      exact disjoint_left.mp hM₁₂ (hG₁ hx) (hG₂ hx)
    exact disjoint_left.mp hM₁₂
      (hG₁ (G.special_subset k i (Or.inl ⟨hai, mem_iUnion₂.mpr ⟨j, hij.symm, haj⟩⟩)))
      (hG₂ (G.special_subset k j (Or.inl ⟨haj, mem_iUnion₂.mpr ⟨i, hij, hai⟩⟩)))
  -- `K' ⊇ P - P . C(S)`, and the same for `K''`.
  have hK : ∀ M, ∀ x ∈ M, x ∉ CS → x ∈ K M := fun M x hxM hx => by
    obtain ⟨i, hi⟩ := S.exists_mem k x
    exact mem_iUnion₂.mpr ⟨i, ⟨x, hi, hxM⟩, hi, hx⟩
  refine ⟨K M₁, K M₂, ?_, hdisj.mono_right subset_closure, hdisj.mono_left subset_closure,
    fun x hx => hK M₁ x (hP ⟨hx.1, fun h => hx.2 (hTCS x h)⟩) hx.2,
    fun x hx => hK M₂ x (hQ ⟨hx.1, fun h => hx.2 (hTCS x h)⟩) hx.2⟩
  refine Subset.antisymm (union_subset ?_ ?_) fun x hx => ?_
  · exact iUnion₂_subset fun i _ x hx => ⟨mem_univ x, hx.2⟩
  · exact iUnion₂_subset fun i _ x hx => ⟨mem_univ x, hx.2⟩
  · -- The continuum of a point outside `C(S)` has a curve, in `G_k - S`.
    obtain ⟨i, hi⟩ := S.exists_mem k x
    obtain ⟨z, hz⟩ := (G.isConnected k i).nonempty
    rcases hGM i (hout i x hi hx.2) hz with h | h
    · exact Or.inl (mem_iUnion₂.mpr ⟨i, ⟨z, G.subset k i hz, h⟩, hi, hx.2⟩)
    · exact Or.inr (mem_iUnion₂.mpr ⟨i, ⟨z, G.subset k i hz, h⟩, hi, hx.2⟩)

end Menger1927
