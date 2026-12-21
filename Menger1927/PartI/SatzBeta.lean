module

public import ContinuumTheory
public import ContinuumTheory.TopologicalGraph.Union
public import ContinuumTheory.Separation.Components
public import ContinuumTheory.Curve.FiniteComponents
public import Menger1927.PartI.SatzGamma
public import Menger1927.PartI.SatzDelta
public import Menger1927.PartI.SatzEpsilon
public import Mathlib.CategoryTheory.CofilteredSystem
public import Mathlib.CategoryTheory.Functor.OfSequence

/-! # Part I, Satz β (p. 100), and the remark that follows it

* `satz_beta`: a compact space all of whose points are regular, `n`-point connected between finite
  sets `P` and `Q`, contains `n` pairwise disjoint arcs joining `P` and `Q`.
* `exists_separating_of_finite_connectedComponents`: Menger's proof of Satz β (pp. 104-105), in a
  space `K` with finitely many components. If `K` has no `n` disjoint arcs joining `P` and `Q`, then
  for every step `k` of a system of continua, Satz δ gives fewer than `n` points separating `P` and
  `Q` in the space `G_k` of an arc graph, Satz ε turns them into a set `C(S^k)` separating `P` and
  `Q` in `K`, and Satz γ, applied to a nested sequence of such sets, gives `n - 1` points separating
  `P` and `Q` in `K`. `satz_beta` reduces to this case through the union of the components of `K`
  that meet `P ∪ Q`.
* `isIrreduciblyNPointConnected_iUnion_arcs` and `exists_ssubset_nPointConnected`
  (`I:arcs-irreducible`, `I:arcs-reducible`): `n` disjoint arcs are irreducibly `n`-point connected
  between the two `n`-tuples of their end points, and every other compact set of regular points,
  `n`-point connected between them, is reducible: it has a proper subset with the same properties.
-/

@[expose] public section

open Set Topology Filter

namespace Menger1927

variable {X : Type*} [MetricSpace X]

/-- An ordinary curve of a subspace is an ordinary curve of the whole space. -/
private theorem isOrdinaryCurve_image_val {M : Set X} {G : Set M} (h : IsOrdinaryCurve G) :
    IsOrdinaryCurve (((↑) : M → X) '' G) := by
  obtain ⟨m, A, a, b, hA, rfl, hAA⟩ := h
  refine ⟨m, fun i => (↑) '' A i, fun i => a i, fun i => b i, fun i => (hA i).image_val,
    image_iUnion, fun i j hij => ?_⟩
  rw [← image_inter Subtype.val_injective]
  refine (image_mono (hAA i j hij)).trans ((image_inter_subset _ _ _).trans ?_)
  simp only [image_insert_eq, image_singleton, subset_rfl]

/-- A compact connected set `C` of regular points, of more than one point, contains an ordinary
curve, connected, containing a finite set `E ⊆ C` and an arc joining any two points of `E`: Menger's
remark on the ordinary curves of a regular curve (`exists_ordinaryCurve_joining`), applied to a
continuum `C` of the system. -/
private theorem exists_ordinaryCurve_joining_subset {C E : Set X} (hC : IsCompact C)
    (hCc : IsConnected C) (hCn : C.Nontrivial) (hreg : ∀ x ∈ C, IsRegularPoint x) (hE : E.Finite)
    (hEC : E ⊆ C) :
    ∃ G ⊆ C, IsOrdinaryCurve G ∧ IsConnected G ∧ E ⊆ G ∧
      ∀ a ∈ E, ∀ b ∈ E, a ≠ b → ∃ A ⊆ G, IsArc A a b := by
  have := hCn.coe_sort
  obtain ⟨G, hG, hGc, hEG, hjoin⟩ := exists_ordinaryCurve_joining
    (hC.isRegularCurve_subtype hCc hreg) (E := ((↑) : C → X) ⁻¹' E)
    (hE.preimage Subtype.val_injective.injOn)
  refine ⟨(↑) '' G, Subtype.coe_image_subset _ _, isOrdinaryCurve_image_val hG,
    hGc.image _ continuous_subtypeVal.continuousOn, fun x hx => ⟨⟨x, hEC hx⟩, hEG hx, rfl⟩,
    fun a ha b hb hab => ?_⟩
  obtain ⟨A, hAG, hA⟩ := hjoin ⟨a, hEC ha⟩ ha ⟨b, hEC hb⟩ hb
    (fun h => hab (congrArg Subtype.val h))
  exact ⟨(↑) '' A, image_mono hAG, hA.image_val⟩

/-- The ordinary curves of the continua of the system exist, by Menger's remark on the ordinary
curves of a regular curve; the curve of a one-point continuum is the point. -/
private theorem exists_ordinarySubcurves (hreg : ∀ x : X, IsRegularPoint x) {F : Set X}
    (hF : F.Finite) (S : MengerSystem F) : Nonempty (OrdinarySubcurves S) := by
  have hG : ∀ k i, ∃ G : Set X, ((S.C k i).Nontrivial → IsOrdinaryCurve G) ∧ IsConnected G ∧
      G ⊆ S.C k i ∧ S.bd k i ∪ (F ∩ S.C k i) ⊆ G ∧
      ∀ a ∈ S.bd k i ∪ (F ∩ S.C k i), ∀ b ∈ S.bd k i ∪ (F ∩ S.C k i), a ≠ b →
        ∃ A ⊆ G, IsArc A a b := by
    intro k i
    have hsub : S.bd k i ∪ (F ∩ S.C k i) ⊆ S.C k i :=
      union_subset inter_subset_left inter_subset_right
    by_cases hi : (S.C k i).Nontrivial
    · obtain ⟨G, hGC, hG, hGc, hE, hjoin⟩ := exists_ordinaryCurve_joining_subset (S.isCompact k i)
        (S.isConnected k i) hi (fun x _ => hreg x)
        ((S.closure_open k i hi).2.2.2.union (hF.subset inter_subset_left)) hsub
      exact ⟨G, fun _ => hG, hGc, hGC, hE, hjoin⟩
    · exact ⟨S.C k i, fun h => absurd h hi, S.isConnected k i, Subset.rfl, hsub,
        fun a ha b hb hab => absurd ⟨a, hsub ha, b, hsub hb, hab⟩ hi⟩
  choose G hord hconn hsub hsp hjoin using hG
  exact ⟨⟨G, hord, hconn, hsub, hsp, hjoin⟩⟩

/-- `G_k` is the space of an arc graph whose vertices contain `P` and `Q`, which Menger uses
without comment when he applies Satz δ to it: the curves of a step meet pairwise in finite sets,
inside the finite intersections of their continua, and are subdivided at those points
(`IsOrdinaryCurve.exists_arcGraph_iUnion`); the one-point continua are vertices. -/
private theorem exists_arcGraph_union {P Q : Set X} (hP : P.Finite) (hQ : Q.Finite)
    {S : MengerSystem (P ∪ Q)} (G : OrdinarySubcurves S) (k : ℕ) :
    ∃ Γ : ArcGraph X, Γ.space = G.union k ∧ P ∪ Q ⊆ Γ.V := by
  classical
  -- The curves of the continua of more than one point, and the finite set of the points of
  -- `P ∪ Q` and of the one-point continua.
  let K : Fin (S.m k) → Set X := fun i => if (S.C k i).Nontrivial then G.G k i else ∅
  let T : Set X := (P ∪ Q) ∪ ⋃ i ∈ {i | ¬ (S.C k i).Nontrivial}, G.G k i
  have hKG : ∀ i, K i ⊆ G.G k i := fun i => by
    by_cases hi : (S.C k i).Nontrivial
    · simp only [K, ite_eq_left hi, subset_rfl]
    · simp only [K, ite_eq_right hi, empty_subset]
  have hT : T.Finite := (hP.union hQ).union ((Set.toFinite _).biUnion fun i hi =>
    ((not_nontrivial_iff.1 hi).anti (G.subset k i)).finite)
  obtain ⟨Γ, hΓ, hTV⟩ := IsOrdinaryCurve.exists_arcGraph_iUnion (K := K) (fun i => by
      by_cases hi : (S.C k i).Nontrivial
      · simpa only [K, ite_eq_left hi] using G.isOrdinaryCurve k i hi
      · simpa only [K, ite_eq_right hi] using
          ⟨0, Fin.elim0, Fin.elim0, Fin.elim0, fun i => i.elim0, by simp, fun i => i.elim0⟩)
    (fun i j hij => (S.finite_inter k i j hij).subset
      (inter_subset_inter ((hKG i).trans (G.subset k i)) ((hKG j).trans (G.subset k j)))) hT
  refine ⟨Γ, hΓ.trans (Subset.antisymm ?_ ?_), subset_union_left.trans hTV⟩
  · refine union_subset (iUnion_mono hKG) (union_subset (fun x hx => ?_)
      (iUnion₂_subset fun i _ => subset_iUnion (G.G k) i))
    obtain ⟨i, hi⟩ := S.exists_mem k x
    exact mem_iUnion.2 ⟨i, G.special_subset k i (Or.inr ⟨hx, hi⟩)⟩
  · refine iUnion_subset fun i x hx => ?_
    by_cases hi : (S.C k i).Nontrivial
    · exact Or.inl (mem_iUnion.2 ⟨i, by simpa only [K, ite_eq_left hi] using hx⟩)
    · exact Or.inr (Or.inr (mem_iUnion₂.2 ⟨i, hi, hx⟩))

omit [MetricSpace X] in
/-- Kőnig's lemma for families of sets: if every family `𝓕 k` is finite and not empty, and every
member of `𝓕 (k + 1)` lies in a member of `𝓕 k`, there is a nested sequence with its `k`-th set in
`𝓕 k`. -/
private theorem exists_antitone_of_forall_subset {𝓕 : ℕ → Set (Set X)} (hfin : ∀ k, (𝓕 k).Finite)
    (hne : ∀ k, (𝓕 k).Nonempty) (hsub : ∀ k, ∀ C ∈ 𝓕 (k + 1), ∃ C' ∈ 𝓕 k, C ⊆ C') :
    ∃ D : ℕ → Set X, Antitone D ∧ ∀ k, D k ∈ 𝓕 k := by
  choose! f hf hCf using hsub
  -- The maps `C ↦ f k C` of the finite nonempty sets `𝓕 (k + 1) → 𝓕 k` form an inverse system.
  let F := CategoryTheory.Functor.ofOpSequence (C := Type _) (X := fun k => ↥(𝓕 k))
    fun k => TypeCat.ofHom fun C => ⟨f k C, hf k C C.2⟩
  have : ∀ j, Finite (F.obj j) := fun j => (hfin j.unop).to_subtype
  have : ∀ j, Nonempty (F.obj j) := fun j => (hne j.unop).to_subtype
  obtain ⟨D, hD⟩ := nonempty_sections_of_finite_inverse_system F
  refine ⟨fun k => (D (Opposite.op k)).1, antitone_nat_of_succ_le fun k => ?_,
    fun k => (D (Opposite.op k)).2⟩
  have h := hD (CategoryTheory.homOfLE (Nat.le_add_right k 1)).op
  rw [CategoryTheory.Functor.ofOpSequence_map_homOfLE_succ] at h
  exact (hCf k _ (D (Opposite.op (k + 1))).2).trans_eq (congrArg Subtype.val h)

/-- Menger's proof of Satz β (pp. 104-105), for a space with finitely many components: if `K` has
no `n` disjoint arcs joining `P` and `Q`, then `n - 1` points separate `P` and `Q`.

For every step `k`, `G_k` is the space of an arc graph containing no `n` disjoint arcs joining `P`
and `Q`, so Satz δ (`satz_delta_arcGraph`) gives a set `S` of fewer than `n` points separating `P`
and `Q` in `G_k`, and by Satz ε the set `C_k(S)`, the union of the sets `C_k(s)` for `s ∈ S`,
separates `P` and `Q` in `K`. Menger takes the finitely many sets `S` of `n - 1` point-like pieces
of `G_k` separating `P` and `Q` in `G_k`, and says of their sets `C_k(S)`: "Jede dieser Mengen
`C(S_i^k)` ist ferner offenbar in irgend einer der Mengen `C(S_j^{k-1})` enthalten" (p. 105). This
fails, since `G_k` and `G_{k-1}` are chosen independently, and a set separating `P` and `Q` in `G_k`
need not separate them in `G_{k-1}`. For example, let `n = 2`, and let `K` be the union of two arcs
from `p` to `q`, with only their ends in common, of four arcs joining a point `s` to two points `a`,
`a'` of the first and two points `b`, `b'` of the second, of two arcs from `p` to the two points of
`P`, and of two arcs from `q` to the two points of `Q`. Let one continuum of step `k`, far from `p`
and `q`, contain `s`, the four arcs at `s` and the segments `a a'` and `b b'`. If `G_k` leaves out
these two segments, `{s}` separates `P` and `Q` in `G_k`; if `G_{k-1}` is `K`, only `{p}` and `{q}`
do so there, and `C_k(s)` is in neither `C_{k-1}(p)` nor `C_{k-1}(q)`.

Departure from the paper: `S` ranges here over all sets of fewer than `n` points of `K` whose
`C_k(S)` separates `P` and `Q` in `K`. For every `k` there are finitely many sets `C_k(S)`, unions
of continua of step `k`, and `C_{k+1}(S)` lies in `C_k(S)`, which separates `P` and `Q` as well. "Es
existiert daher eine Folge von ineinandergeschachtelten Mengen", by Kőnig's lemma, "deren jede `P`
und `Q` trennt und deren Durchschnitt aus höchstens `n - 1` Punkten besteht": two of `n` points of
the intersection would be in one set `C_k(s)` for every `k`, and its diameter is at most `2 d_k`. By
Satz γ the intersection separates `P` and `Q`. -/
theorem exists_separating_of_finite_connectedComponents [CompactSpace X]
    (hreg : ∀ x : X, IsRegularPoint x) (hcomp : Finite (ConnectedComponents X)) {P Q : Set X}
    (hP : P.Finite) (hQ : Q.Finite) (hPQ : Disjoint P Q) {n : ℕ}
    (hno : ¬ ∃ A : Fin n → Set X, (∀ i, ∃ a ∈ P, ∃ b ∈ Q, IsArc (A i) a b) ∧
      Pairwise (fun i j => Disjoint (A i) (A j))) :
    ∃ E : Finset X, E.card < n ∧ SeparatesIn univ E P Q := by
  classical
  have : LocallyConnectedSpace X := locallyConnectedSpace_of_finite_connectedComponents hreg hcomp
  obtain ⟨S⟩ := exists_mengerSystem hreg hcomp (hP.union hQ)
  -- The ordinary curves `G_{i₁ ... i_k}` (p. 103).
  obtain ⟨G⟩ := exists_ordinarySubcurves hreg (hP.union hQ) S
  -- For every step `k`, a set `S` of fewer than `n` points with `C_k(S)` separating `P` and `Q`.
  have hstep : ∀ k, ∃ E : Finset X, E.card < n ∧ SeparatesIn univ (⋃ s ∈ E, S.star k s) P Q := by
    intro k
    obtain ⟨Γ, hΓ, hPQV⟩ := exists_arcGraph_union hP hQ G k
    have hPV : P ⊆ Γ.V := subset_union_left.trans hPQV
    have hQV : Q ⊆ Γ.V := subset_union_right.trans hPQV
    have hnot : ¬ IsNPointConnected Γ.space P Q n := by
      intro hc
      obtain ⟨A, hA, hdisj⟩ := satz_delta_arcGraph Γ hPV hQV hc
      exact hno ⟨A, fun i => (hA i).2, hdisj⟩
    have hex : ∃ E : Finset X, ↑E ⊆ Γ.space ∧ E.card < n ∧ SeparatesIn Γ.space E P Q := by
      by_contra hcon
      push Not at hcon
      refine hnot ⟨hPV.trans Γ.vertex_subset_space, hQV.trans Γ.vertex_subset_space, hPQ, ?_, ?_,
        fun E hE hcard hsep => hcon E hE hcard hsep⟩
      · rw [hP.isClosed.closure_eq]
        exact inter_subset_left
      · rw [hQ.isClosed.closure_eq]
        exact inter_subset_left
    obtain ⟨E, -, hE, hsep⟩ := hex
    refine ⟨E, hE, satz_epsilon S G k ?_⟩
    rw [← hΓ]
    exact hsep
  -- The finitely many sets `C_k(S)` separating `P` and `Q`, `S` with fewer than `n` points.
  let 𝓕 : ℕ → Set (Set X) := fun k =>
    {C | (∃ E : Finset X, E.card < n ∧ C = ⋃ s ∈ E, S.star k s) ∧ SeparatesIn univ C P Q}
  have hfin : ∀ k, (𝓕 k).Finite := fun k => by
    refine (finite_range fun I : Set (Fin (S.m k)) => ⋃ i ∈ I, S.C k i).subset ?_
    rintro _ ⟨⟨E, -, rfl⟩, -⟩
    refine ⟨{i | ∃ s ∈ E, s ∈ S.C k i}, ?_⟩
    ext x
    simp only [MengerSystem.star, mem_iUnion, mem_ofPred_eq, exists_prop]
    tauto
  -- Each set of step `k + 1` lies in the set of step `k` for the same `S`.
  have hstar : ∀ k s, S.star (k + 1) s ⊆ S.star k s := fun k s x hx => by
    obtain ⟨j, hsj, hxj⟩ := mem_iUnion₂.1 hx
    exact mem_iUnion₂.2 ⟨S.parent k j, S.subset_parent k j hsj, S.subset_parent k j hxj⟩
  have hsub : ∀ k, ∀ C ∈ 𝓕 (k + 1), ∃ C' ∈ 𝓕 k, C ⊆ C' := by
    rintro k _ ⟨⟨E, hE, rfl⟩, hsep⟩
    have hle := iUnion₂_mono fun s (_ : s ∈ E) => hstar k s
    exact ⟨_, ⟨⟨E, hE, rfl⟩, hsep.superset hle⟩, hle⟩
  obtain ⟨D, hDanti, hD⟩ := exists_antitone_of_forall_subset hfin
    (fun k => by obtain ⟨E, hE, hsep⟩ := hstep k; exact ⟨_, ⟨E, hE, rfl⟩, hsep⟩) hsub
  choose hDE hDsep using hD
  choose E hEcard hDE using hDE
  have hDc : ∀ k, IsClosed (D k) := fun k => by
    rw [hDE k]
    exact E k |>.finite_toSet.isClosed_biUnion fun s _ => (S.isCompact_star k s).1.isClosed
  -- The intersection has fewer than `n` points: at a step `k` with `2 d_k` less than the distances
  -- between `n` given points, two of them lie in one of the at most `n - 1` sets `C_k(s)`.
  have hcard : (⋂ k, D k).encard < n := by
    by_contra hcon
    obtain ⟨T, hTD, hTn⟩ := exists_subset_encard_eq (not_lt.1 hcon)
    obtain ⟨T, rfl⟩ := (finite_of_encard_eq_coe hTn).exists_finset_coe
    rw [encard_coe_eq_coe_finsetCard, Nat.cast_inj] at hTn
    have hmesh : Tendsto (fun k => 2 * S.mesh k) atTop (𝓝 0) := by
      simpa [MengerSystem.mesh] using S.tendsto_diam.const_mul 2
    obtain ⟨k, hk⟩ : ∃ k, ∀ x ∈ T, ∀ y ∈ T, x ≠ y → 2 * S.mesh k < dist x y := by
      refine Filter.Eventually.exists (f := atTop) ?_
      simp only [Filter.eventually_all_finset, Filter.eventually_imp_distrib_left]
      exact fun x _ y _ hxy => hmesh.eventually (gt_mem_nhds (dist_pos.2 hxy))
    have hTk : ∀ x ∈ T, ∃ s ∈ E k, x ∈ S.star k s := fun x hx => by
      simpa only [hDE k, mem_iUnion, exists_prop] using mem_iInter.1 (hTD hx) k
    choose! g hgE hg using hTk
    obtain ⟨x, hx, y, hy, hxy, hgxy⟩ := Finset.exists_ne_map_eq_of_card_lt_of_maps_to
      (hTn ▸ hEcard k) (f := g) hgE
    refine absurd ((Metric.dist_le_diam_of_mem (S.isCompact_star k (g x)).1.isBounded (hg x hx)
      (hgxy ▸ hg y hy)).trans (S.star_mem_nhds_and_diam_le k (g x)).2) (not_le.2 (hk x hx y hy hxy))
  obtain ⟨T, hT⟩ := (finite_of_encard_le_coe hcard.le).exists_finset_coe
  refine ⟨T, ?_, ?_⟩
  · rwa [← hT, encard_coe_eq_coe_finsetCard, Nat.cast_lt] at hcard
  · rw [hT]
    exact satz_gamma hcomp hP.isClosed hQ.isClosed hDc hDanti hDsep

/-- **Satz β** (`satz:beta`, p. 100). "Ist `K` ein kompakter regulär eindimensionaler Raum, welcher
zwischen den beiden endlichen Mengen `P` und `Q` `n`-punktig zusammenhängend ist, dann enthält `K`
`n` paarweise fremde Bögen, von denen jeder einen Punkt von `P` und einen Punkt von `Q` verbindet."
A regular one-dimensional space is one all of whose points are regular (p. 99).

Menger's proof (pp. 104-105) starts from a space with finitely many components ("Es sei `K` eine
regulär-eindimensionale Menge mit endlich vielen Komponenten"), which the system of continua and
Satz γ need, while the statement has no such hypothesis. Departure from the paper: the proof first
reduces to that case. The union `Y` of the finitely many components of `K` meeting `P ∪ Q` is
compact, all its points are regular, and it has finitely many components; arcs in `Y` are arcs in
`K`; and a finite set of regular points separating `P` and `Q` in `Y` separates them in `K`
(`SeparatesIn.univ_of_unionComponents`). That last step uses the regularity of the separating
points, since the other components of `K` may accumulate on `Y`. In `Y` the argument is Menger's
(`exists_separating_of_finite_connectedComponents`), where the sets `S` whose `C_k(S)` form the
nested sequence are those with `C_k(S)` separating `P` and `Q` in `K`, not those separating `P` and
`Q` in `G_k`. -/
theorem satz_beta [CompactSpace X] (hreg : ∀ x : X, IsRegularPoint x) {P Q : Set X}
    (hP : P.Finite) (hQ : Q.Finite) {n : ℕ} (h : IsNPointConnected univ P Q n) :
    ∃ A : Fin n → Set X, (∀ i, ∃ a ∈ P, ∃ b ∈ Q, IsArc (A i) a b) ∧
      Pairwise (fun i j => Disjoint (A i) (A j)) := by
  classical
  by_contra hno
  obtain ⟨-, -, hPQ, -, -, hsep⟩ := h
  -- `Y`: the union of the finitely many components of `K` meeting `P ∪ Q`.
  set Y : Set X := ⋃ x ∈ P ∪ Q, connectedComponent x with hYdef
  have hYc : IsClosed Y := (hP.union hQ).isClosed_biUnion fun x _ => isClosed_connectedComponent
  have hYcomp : ∀ y ∈ Y, connectedComponent y ⊆ Y := by
    intro y hy
    obtain ⟨x, hx, hyx⟩ := mem_iUnion₂.1 hy
    rw [← connectedComponent_eq hyx]
    exact subset_iUnion₂ (s := fun x (_ : x ∈ P ∪ Q) => connectedComponent x) x hx
  have hPQY : P ∪ Q ⊆ Y := fun x hx => mem_iUnion₂.2 ⟨x, hx, mem_connectedComponent⟩
  have hPY : P ⊆ Y := subset_union_left.trans hPQY
  have hQY : Q ⊆ Y := subset_union_right.trans hPQY
  have : CompactSpace Y := isCompact_iff_compactSpace.mp hYc.isCompact
  -- The components of `Y` are those of `K` meeting `P ∪ Q`.
  have hcompY : Finite (ConnectedComponents Y) := by
    have : Finite ↥(P ∪ Q) := (hP.union hQ).to_subtype
    refine Finite.of_surjective
      (fun z : ↥(P ∪ Q) => (ConnectedComponents.mk (⟨z, hPQY z.2⟩ : Y))) fun c => ?_
    obtain ⟨y, rfl⟩ := ConnectedComponents.surjective_coe c
    obtain ⟨x, hx, hyx⟩ := mem_iUnion₂.1 y.2
    refine ⟨⟨x, hx⟩, ConnectedComponents.coe_eq_coe'.2 ?_⟩
    have hpre : IsPreconnected (((↑) : Y → X) ⁻¹' connectedComponent x) := by
      rw [← IsInducing.subtypeVal.isPreconnected_image, Subtype.image_preimage_coe,
        inter_eq_right.2 (subset_iUnion₂ (s := fun x (_ : x ∈ P ∪ Q) => connectedComponent x) x hx)]
      exact isPreconnected_connectedComponent
    exact hpre.subset_connectedComponent hyx (mem_connectedComponent : x ∈ connectedComponent x)
  have hregY : ∀ y : Y, IsRegularPoint y := fun y => (hreg y).subtype
  obtain ⟨E, hEcard, hEsep⟩ := exists_separating_of_finite_connectedComponents hregY hcompY
    (hP.preimage Subtype.val_injective.injOn) (hQ.preimage Subtype.val_injective.injOn)
    (hPQ.preimage _) (by
      rintro ⟨A, hA, hdisj⟩
      refine hno ⟨fun i => (↑) '' A i, fun i => ?_, fun i j hij =>
        (disjoint_image_iff Subtype.val_injective).2 (hdisj hij)⟩
      obtain ⟨a, ha, b, hb, hab⟩ := hA i
      exact ⟨a, ha, b, hb, hab.image_val⟩)
  -- The separating set of `Y` separates `P` and `Q` in `Y`, hence in `K`.
  have h1 : SeparatesIn Y ((↑) '' (E : Set Y)) P Q := by
    rw [← separatesIn_univ_preimage_val_iff hPY hQY, preimage_image_eq _ Subtype.val_injective]
    exact hEsep
  have h2 := h1.univ_of_unionComponents hYc hYcomp (E.finite_toSet.image _) fun e _ => hreg e
  refine hsep (E.map (Function.Embedding.subtype _)) (subset_univ _) (by rwa [Finset.card_map]) ?_
  rwa [Finset.coe_map, Function.Embedding.coe_subtype]

/-- `n` disjoint arcs are `n`-point connected between the `n`-tuples of their end points: a set of
fewer than `n` points misses one of the arcs, which is connected and joins the two sides. -/
private theorem isNPointConnected_iUnion_arcs {n : ℕ} {A : Fin n → Set X} {a b : Fin n → X}
    (hA : ∀ i, IsArc (A i) (a i) (b i)) (hdisj : Pairwise (fun i j => Disjoint (A i) (A j))) :
    IsNPointConnected (⋃ i, A i) (range a) (range b) n := by
  classical
  refine ⟨range_subset_iff.2 fun i => mem_iUnion.2 ⟨i, (hA i).left_mem⟩,
    range_subset_iff.2 fun i => mem_iUnion.2 ⟨i, (hA i).right_mem⟩, ?_, ?_, ?_, ?_⟩
  · rw [disjoint_left]
    rintro _ ⟨i, rfl⟩ ⟨j, hj⟩
    by_cases hij : i = j
    · subst hij
      exact (hA i).ne hj.symm
    · exact disjoint_left.1 (hdisj hij) (hA i).left_mem (hj ▸ (hA j).right_mem)
  · rw [(finite_range a).isClosed.closure_eq]
    exact inter_subset_left
  · rw [(finite_range b).isClosed.closure_eq]
    exact inter_subset_left
  · intro E _ hcard hsep
    -- Some arc misses `E`.
    obtain ⟨i, hi⟩ : ∃ i, Disjoint (A i) E := by
      by_contra hcon
      push Not at hcon
      have hmeet : ∀ i, ∃ e ∈ E, e ∈ A i := fun i => by
        obtain ⟨e, he₁, he₂⟩ := not_disjoint_iff.1 (hcon i)
        exact ⟨e, he₂, he₁⟩
      choose f hfE hfA using hmeet
      have hinj : Function.Injective f := fun i j hij => by
        by_contra hne
        exact disjoint_left.1 (hdisj hne) (hfA i) (hij ▸ hfA j)
      have := Finset.card_le_card_of_injOn f (s := Finset.univ) (fun i _ => hfE i) hinj.injOn
      simp only [Finset.card_univ, Fintype.card_fin] at this
      omega
    obtain ⟨M₁, M₂, hM, h₁, h₂, hA₁, hB₂⟩ := hsep
    have ha := hA₁ ⟨⟨i, rfl⟩, disjoint_left.1 hi (hA i).left_mem⟩
    have hb := hB₂ ⟨⟨i, rfl⟩, disjoint_left.1 hi (hA i).right_mem⟩
    rcases (hA i).isConnected.isPreconnected.subset_or_subset_of_separated h₁ h₂
        (fun z hz => hM ▸ ⟨mem_iUnion.2 ⟨i, hz⟩, disjoint_left.1 hi hz⟩) with hAi | hAi
    · exact disjoint_left.1 h₁ (subset_closure (hAi (hA i).right_mem)) hb
    · exact disjoint_left.1 h₁ (subset_closure ha) (hAi (hA i).left_mem)

/-- (`I:arcs-irreducible`, p. 100, first part) "So wie der einfache Bogen zwischen seinen
Endpunkten irreduzibel zusammenhängend ist, so sind `n` Bögen irreduzibel `n`-punktig
zusammenhängend zwischen den beiden `n`-Tupeln ihrer Endpunkte."

Menger gives no proof. A set of fewer than `n` points misses one of the arcs, which joins the two
sides of any separation: the union is `n`-point connected. A proper subset `M'` containing both
`n`-tuples misses a point `x` of some arc `A i` other than its ends; the arc `A i` minus `x` falls
in two pieces, and the `n - 1` other ends `b j`, `j ≠ i`, separate the `n`-tuples in `M'`, the
piece of `A i` from `x` to `b i` on one side and the rest on the other. A proper subset missing an
end point is not `n`-point connected between the `n`-tuples by definition. -/
theorem isIrreduciblyNPointConnected_iUnion_arcs {n : ℕ} {A : Fin n → Set X} {a b : Fin n → X}
    (hA : ∀ i, IsArc (A i) (a i) (b i)) (hdisj : Pairwise (fun i j => Disjoint (A i) (A j))) :
    IsIrreduciblyNPointConnected (⋃ i, A i) (range a) (range b) n := by
  classical
  refine ⟨isNPointConnected_iUnion_arcs hA hdisj, fun M' hM' hc => ?_⟩
  obtain ⟨haM, hbM, -, -, -, hsep⟩ := hc
  obtain ⟨x, hxM, hxM'⟩ := exists_of_ssubset hM'
  obtain ⟨i, hxi⟩ := mem_iUnion.1 hxM
  have hxa : x ≠ a i := fun h => hxM' (h ▸ haM ⟨i, rfl⟩)
  have hxb : x ≠ b i := fun h => hxM' (h ▸ hbM ⟨i, rfl⟩)
  obtain ⟨A₁, A₂, h₁, h₂, h₁₂, h₁₂'⟩ := (hA i).exists_split hxi hxa hxb
  -- The other ends `b j`, `j ≠ i`.
  set E : Finset X := (Finset.univ.erase i).image b with hE
  have hEcard : E.card < n := by
    refine Finset.card_image_le.trans_lt ?_
    rw [Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ, Fintype.card_fin]
    have := i.2
    omega
  have hEM : (E : Set X) ⊆ M' := by
    intro y hy
    obtain ⟨j, -, rfl⟩ := Finset.mem_image.1 hy
    exact hbM ⟨j, rfl⟩
  have hmemE : ∀ j, j ≠ i → b j ∈ (E : Set X) := fun j hj =>
    Finset.mem_coe.2 (Finset.mem_image.2 ⟨j, Finset.mem_erase.2 ⟨hj, Finset.mem_univ j⟩, rfl⟩)
  -- `L`: the first piece of `A i` and the other arcs.
  set L : Set X := A₁ ∪ ⋃ j ∈ {j | j ≠ i}, A j with hL
  have hLc : IsClosed L :=
    h₁.isClosed.union ((Set.toFinite _).isClosed_biUnion fun j _ => (hA j).isClosed)
  have hA₂i : A₂ ⊆ A i := h₁₂ ▸ subset_union_right
  have hLA₂ : ∀ y ∈ M', y ∈ L → y ∈ A₂ → False := by
    intro y hyM hyL hy₂
    rcases hyL with hy₁ | hy
    · have : y ∈ A₁ ∩ A₂ := ⟨hy₁, hy₂⟩
      rw [h₁₂', mem_singleton_iff] at this
      exact hxM' (this ▸ hyM)
    · obtain ⟨j, hj, hyj⟩ := mem_iUnion₂.1 hy
      exact disjoint_left.1 (hdisj hj) hyj (hA₂i hy₂)
  refine hsep E hEM hEcard ⟨(M' ∩ L) \ E, (M' ∩ A₂) \ E, ?_, ?_, ?_, ?_, ?_⟩
  · rw [← union_sdiff_distrib, ← inter_union_distrib_left]
    congr 1
    refine inter_eq_left.2 fun y hy => ?_
    obtain ⟨j, hyj⟩ := mem_iUnion.1 (hM'.1 hy)
    by_cases hji : j = i
    · subst hji
      rw [← h₁₂] at hyj
      rcases hyj with h | h
      · exact Or.inl (Or.inl h)
      · exact Or.inr h
    · exact Or.inl (Or.inr (mem_iUnion₂.2 ⟨j, hji, hyj⟩))
  · rw [disjoint_left]
    intro y hycl hy
    exact hLA₂ y hy.1.1 (closure_minimal (sdiff_subset.trans inter_subset_right) hLc hycl) hy.1.2
  · rw [disjoint_left]
    intro y hy hycl
    exact hLA₂ y hy.1.1 hy.1.2
      (closure_minimal (sdiff_subset.trans inter_subset_right) h₂.isClosed hycl)
  · rintro _ ⟨⟨j, rfl⟩, hjE⟩
    refine ⟨⟨haM ⟨j, rfl⟩, ?_⟩, hjE⟩
    by_cases hji : j = i
    · subst hji
      exact Or.inl h₁.left_mem
    · exact Or.inr (mem_iUnion₂.2 ⟨j, hji, (hA j).left_mem⟩)
  · rintro _ ⟨⟨j, rfl⟩, hjE⟩
    by_cases hji : j = i
    · subst hji
      exact ⟨⟨hbM ⟨j, rfl⟩, h₂.right_mem⟩, hjE⟩
    · exact absurd (hmemE j hji) hjE

/-- (`I:arcs-reducible`, p. 100) "Jede andere zwischen den beiden `n`-Tupeln
`n`-punktig zusammenhängende regulär-eindimensionale Menge ist hingegen hinsichtlich dieser
Eigenschaften reduzibel, da sie nach Satz β `n` fremde Bögen zwischen den beiden `n`-Tupeln
enthält": a compact set `M`, all of whose points are regular in `M`, `n`-point connected between
two sets of `n` points, is either the union of `n` disjoint arcs joining them or has a proper
subset, compact and with all its points regular in it, that is `n`-point connected between them.
The properties with respect to which `M` is reducible are those of the remark: being regular
one-dimensional and `n`-point connected, so the proper part is again regular one-dimensional.

By Satz β, applied to the subspace `M`, it contains `n` disjoint arcs joining `P` and `Q`; their
`2 n` end points are distinct, so they are the points of `P` and of `Q`, and their union is
`n`-point connected between `P` and `Q` (`isIrreduciblyNPointConnected_iUnion_arcs`). That union
is compact, as a finite union of arcs, and all its points are regular, as the points of the space
of a finite graph (`IsOrdinaryCurve.exists_arcGraph`, `ArcGraph.isRegularPoint`). -/
theorem exists_ssubset_nPointConnected {M P Q : Set X} (hM : IsCompact M)
    (hreg : ∀ x : M, IsRegularPoint x) {n : ℕ} (hP : P.encard = n) (hQ : Q.encard = n)
    (h : IsNPointConnected M P Q n) :
    (∃ A : Fin n → Set X, (∀ i, ∃ a ∈ P, ∃ b ∈ Q, IsArc (A i) a b) ∧
      Pairwise (fun i j => Disjoint (A i) (A j)) ∧ M = ⋃ i, A i) ∨
      ∃ M' ⊂ M, IsCompact M' ∧ (∀ x : M', IsRegularPoint x) ∧ IsNPointConnected M' P Q n := by
  classical
  have hPM : P ⊆ M := h.1
  have hQM : Q ⊆ M := h.2.1
  have : CompactSpace M := isCompact_iff_compactSpace.mp hM
  have hPf : P.Finite := finite_of_encard_eq_coe hP
  have hQf : Q.Finite := finite_of_encard_eq_coe hQ
  obtain ⟨A', hA', hdisj'⟩ := satz_beta hreg (hPf.preimage Subtype.val_injective.injOn)
    (hQf.preimage Subtype.val_injective.injOn)
    ((isNPointConnected_univ_preimage_val_iff hPM hQM).2 h)
  choose a' ha' b' hb' hab' using hA'
  set A : Fin n → Set X := fun i => (↑) '' A' i with hAdef
  set a : Fin n → X := fun i => a' i with hadef
  set b : Fin n → X := fun i => b' i with hbdef
  have hA : ∀ i, IsArc (A i) (a i) (b i) := fun i => (hab' i).image_val
  have hdisj : Pairwise (fun i j => Disjoint (A i) (A j)) := fun i j hij =>
    (disjoint_image_iff Subtype.val_injective).2 (hdisj' hij)
  -- The end points of the arcs are the points of `P` and of `Q`.
  have hinja : Function.Injective a := fun i j hij => by
    by_contra hne
    exact disjoint_left.1 (hdisj hne) (hA i).left_mem (hij ▸ (hA j).left_mem)
  have hinjb : Function.Injective b := fun i j hij => by
    by_contra hne
    exact disjoint_left.1 (hdisj hne) (hA i).right_mem (hij ▸ (hA j).right_mem)
  have hrange : ∀ {c : Fin n → X} {R : Set X}, Function.Injective c → range c ⊆ R →
      R.encard = n → range c = R := by
    intro c R hc hcR hR
    refine (finite_range c).eq_of_subset_of_encard_le hcR ?_
    rw [hc.encard_range, ENat.card_eq_coe_fintype_card, Fintype.card_fin, hR]
  have hra : range a = P := hrange hinja (range_subset_iff.2 fun i => ha' i) hP
  have hrb : range b = Q := hrange hinjb (range_subset_iff.2 fun i => hb' i) hQ
  have hconn := (isIrreduciblyNPointConnected_iUnion_arcs hA hdisj).1
  rw [hra, hrb] at hconn
  by_cases hMA : M = ⋃ i, A i
  · exact Or.inl ⟨A, fun i => ⟨a i, ha' i, b i, hb' i, hA i⟩, hdisj, hMA⟩
  · -- The union of the arcs is compact, and the space of an arc graph, so its points are regular.
    have hord : IsOrdinaryCurve (⋃ i, A i) := ⟨n, A, a, b, hA, rfl, fun i j hij => by
      rw [(hdisj hij).inter_eq]
      exact empty_subset _⟩
    obtain ⟨Γ, hΓ, -⟩ := hord.exists_arcGraph finite_empty (empty_subset _)
    have hregA : ∀ x : ↥(⋃ i, A i), IsRegularPoint x := hΓ ▸ Γ.isRegularPoint
    exact Or.inr ⟨⋃ i, A i,
      (iUnion_subset fun i => Subtype.coe_image_subset _ _).ssubset_of_ne (Ne.symm hMA),
      isCompact_iUnion fun i => (hA i).isCompact, hregA, hconn⟩

end Menger1927
