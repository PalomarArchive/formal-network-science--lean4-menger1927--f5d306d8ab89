module

public import ContinuumTheory
public import ContinuumTheory.TopologicalGraph.Union
public import ContinuumTheory.Separation.Components
public import ContinuumTheory.Curve.FiniteComponents
public import Menger1927.PartI.SatzGamma
public import Menger1927.PartI.SatzDelta
public import Menger1927.PartI.SatzEpsilon

/-! # Part I, Satz β (p. 100), and the remark that follows it

* `satz_beta`: a compact space all of whose points are regular, `n`-point connected between finite
  sets `P` and `Q`, contains `n` pairwise disjoint arcs joining `P` and `Q`.
* `exists_separating_of_finite_connectedComponents`: Menger's proof of Satz β (pp. 104-105), in a
  space `K` with finitely many components. If `K` has no `n` disjoint arcs joining `P` and `Q`, then
  for every step `k` of a system of continua, Satz δ gives fewer than `n` points separating `P` and
  `Q` in the space `G_k` of an arc graph, Satz ε turns them into a set `C(S^k)` separating `P` and
  `Q` in `K`, and Satz γ, applied to a nested sequence of closed sets built from these, gives
  `n - 1` points separating `P` and `Q` in `K`. `satz_beta` reduces to this case through the union
  of the components of `K` that meet `P ∪ Q`.
* `isIrreduciblyNPointConnected_iUnion_arcs` and `exists_ssubset_nPointConnected` (`I:arcs-irreducible`, `I:arcs-reducible`):
  `n` disjoint arcs are irreducibly `n`-point connected between the two `n`-tuples of their end
  points, and every other compact set of regular points, `n`-point connected between them, is
  reducible: it has a proper subset with the same properties.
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

/-- (`beta:ordinary-sub`, p. 103, applied to a continuum `C` of the system) A compact connected set
`C` of regular points contains an ordinary curve joining any two points of a finite set `E ⊆ C` by
an arc. -/
private theorem exists_ordinaryCurve_joining_subset {C E : Set X} (hC : IsCompact C)
    (hCc : IsConnected C) (hreg : ∀ x ∈ C, IsRegularPoint x) (hE : E.Finite) (hEC : E ⊆ C) :
    ∃ G ⊆ C, IsOrdinaryCurve G ∧ ∀ a ∈ E, ∀ b ∈ E, a ≠ b → ∃ A ⊆ G, IsArc A a b := by
  obtain ⟨G, hG, hjoin⟩ := exists_ordinaryCurve_joining
    (hC.isRegularCurve_subtype hCc hreg) (E := ((↑) : C → X) ⁻¹' E)
    (hE.preimage Subtype.val_injective.injOn)
  refine ⟨(↑) '' G, Subtype.coe_image_subset _ _, isOrdinaryCurve_image_val hG,
    fun a ha b hb hab => ?_⟩
  obtain ⟨A, hAG, hA⟩ := hjoin ⟨a, hEC ha⟩ ha ⟨b, hEC hb⟩ hb
    (fun h => hab (congrArg Subtype.val h))
  exact ⟨(↑) '' A, image_mono hAG, hA.image_val⟩

/-- The continua of every step cover the space. -/
private theorem MengerSystem.iUnion_C_eq_univ {F : Set X} (S : MengerSystem F) (k : ℕ) :
    ⋃ i, S.C k i = univ := by
  induction k with
  | zero => exact S.iUnion_zero
  | succ k ih =>
    refine eq_univ_of_forall fun x => ?_
    obtain ⟨i, hi⟩ := mem_iUnion.1 (ih ▸ mem_univ x)
    rw [S.eq_iUnion_children k i] at hi
    obtain ⟨j, -, hj⟩ := mem_iUnion₂.1 hi
    exact mem_iUnion.2 ⟨j, hj⟩

/-- The boundary of a continuum of the system is finite. -/
private theorem MengerSystem.bd_finite {F : Set X} (S : MengerSystem F) (k : ℕ)
    (i : Fin (S.m k)) : (S.bd k i).Finite := by
  refine ((Set.toFinite {j | j ≠ i}).biUnion fun j hj =>
    S.finite_inter k i j (Ne.symm hj)).subset ?_
  rintro x ⟨hxi, hx⟩
  obtain ⟨j, hj, hxj⟩ := mem_iUnion₂.1 hx
  exact mem_iUnion₂.2 ⟨j, hj, hxi, hxj⟩

/-- `G_k` is the space of an arc graph whose vertices contain `P` and `Q`, which Menger uses
without comment when he applies Satz δ to it: the curves of a step meet pairwise in finite sets,
inside the finite intersections of their continua, and are subdivided at those points
(`IsOrdinaryCurve.exists_arcGraph_iUnion`). -/
private theorem exists_arcGraph_union {P Q : Set X} (hP : P.Finite) (hQ : Q.Finite)
    {S : MengerSystem (P ∪ Q)} (G : OrdinarySubcurves S) (k : ℕ) :
    ∃ Γ : ArcGraph X, Γ.space = G.union k ∧ P ∪ Q ⊆ Γ.V := by
  set T := ⋃ i, (S.bd k i ∪ ((P ∪ Q) ∩ S.C k i)) with hTdef
  have hT : T.Finite := finite_iUnion fun i =>
    (MengerSystem.bd_finite S k i).union ((hP.union hQ).subset inter_subset_left)
  obtain ⟨Γ, hΓ, hTV⟩ := IsOrdinaryCurve.exists_arcGraph_iUnion (G.isOrdinaryCurve k)
    (fun i j hij => (S.finite_inter k i j hij).subset
      (inter_subset_inter (G.subset k i) (G.subset k j))) hT
  refine ⟨Γ, ?_, fun x hx => hTV ?_⟩
  · rw [hΓ, OrdinarySubcurves.union, hTdef]
    simp only [union_assoc, iUnion_union_distrib]
  · obtain ⟨i, hi⟩ := mem_iUnion.1 ((MengerSystem.iUnion_C_eq_univ S k) ▸ mem_univ x)
    exact mem_iUnion.2 ⟨i, Or.inr ⟨hx, hi⟩⟩

omit [MetricSpace X] in
/-- A finite set of at most `N` points lies in the range of a map `Fin N → X`. -/
private theorem exists_fin_range_superset {N : ℕ} (E : Finset X) (hE : E.card ≤ N) (x₀ : X) :
    ∃ s : Fin N → X, (E : Set X) ⊆ range s := by
  refine ⟨fun j => E.toList.getD j x₀, fun e he => ?_⟩
  obtain ⟨i, hi, hie⟩ := List.getElem_of_mem (Finset.mem_toList.2 he)
  refine ⟨⟨i, lt_of_lt_of_le hi (by rw [Finset.length_toList]; exact hE)⟩, ?_⟩
  simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi, hie]

/-- Menger's proof of Satz β (pp. 104-105), for a space with finitely many components: if `K` has
no `n` disjoint arcs joining `P` and `Q`, then `n - 1` points separate `P` and `Q`.

For every step `k`, `G_k` is the space of an arc graph containing no `n` disjoint arcs joining `P`
and `Q`, so Satz δ (`satz_delta_arcGraph`) gives fewer than `n` points of `G_k` separating `P` and
`Q` in `G_k`, and Satz ε a set `C(S^k)`, the union of the sets `C_k(s)` for `n - 1` points `s`
(repeated if needed), separating `P` and `Q` in `K`. Menger takes these sets nested ("jede dieser
Mengen `C(S_i^k)` ist ferner offenbar in irgend einer der Mengen `C(S_j^{k-1})` enthalten"), but the
curves `G_k` are chosen independently at each step, and nothing relates the separating sets of
`G_k` to those of `G_{k-1}`. The nested sequence is obtained instead by compactness: along a
subsequence `k_l` the `n - 1` points converge to points `x_1, ..., x_{n-1}`, and the closures
`D_m` of the unions of the sets `C(S^{k_l})`, `l ≥ m`, are closed, nested, and separate `P` and
`Q`, as supersets of a separating set. Their intersection, which separates `P` and `Q` by Satz γ,
consists of points among the `x_j`, since `C(S^k)` lies within `2 d_k` of the points of `S^k` and
`d_k` tends to `0`. -/
theorem exists_separating_of_finite_connectedComponents [CompactSpace X]
    (hreg : ∀ x : X, IsRegularPoint x) (hcomp : Finite (ConnectedComponents X)) {P Q : Set X}
    (hP : P.Finite) (hQ : Q.Finite) (hPQ : Disjoint P Q) {n : ℕ} (hn : 1 ≤ n)
    (hno : ¬ ∃ A : Fin n → Set X, (∀ i, ∃ a ∈ P, ∃ b ∈ Q, IsArc (A i) a b) ∧
      Pairwise (fun i j => Disjoint (A i) (A j))) :
    ∃ E : Finset X, E.card < n ∧ SeparatesIn univ E P Q := by
  classical
  have : LocallyConnectedSpace X := locallyConnectedSpace_of_finite_connectedComponents hreg hcomp
  obtain ⟨S⟩ := exists_mengerSystem hreg hcomp (hP.union hQ)
  -- The ordinary curves `G_{i₁ ... i_k}` (p. 103).
  have hG : ∀ k i, ∃ G ⊆ S.C k i, IsOrdinaryCurve G ∧
      ∀ a ∈ S.bd k i ∪ ((P ∪ Q) ∩ S.C k i), ∀ b ∈ S.bd k i ∪ ((P ∪ Q) ∩ S.C k i), a ≠ b →
        ∃ A ⊆ G, IsArc A a b := fun k i =>
    exists_ordinaryCurve_joining_subset (S.isCompact k i) (S.isConnected k i) (fun x _ => hreg x)
      ((MengerSystem.bd_finite S k i).union ((hP.union hQ).subset inter_subset_left))
      (union_subset inter_subset_left inter_subset_right)
  choose Gc hGsub hGord hGjoin using hG
  let G : OrdinarySubcurves S := ⟨Gc, hGord, hGsub, hGjoin⟩
  -- For every step `k`, fewer than `n` points `S^k` with `C(S^k)` separating `P` and `Q` in `K`.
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
  choose E hEcard hEsep using hstep
  -- For `n = 1` the separating sets are empty.
  rcases Nat.lt_or_ge n 2 with hn2 | hn2
  · have hE0 : E 0 = ∅ := Finset.card_eq_zero.1 (by have := hEcard 0; omega)
    have h0 := hEsep 0
    rw [hE0] at h0
    exact ⟨∅, by simp; omega, by simpa using h0⟩
  rcases isEmpty_or_nonempty X with hX | ⟨⟨x₀⟩⟩
  · have h0 := hEsep 0
    rw [Set.eq_empty_of_isEmpty (⋃ s ∈ E 0, S.star 0 s)] at h0
    exact ⟨∅, by simp; omega, by simpa using h0⟩
  -- The sets `S^k`, listed as `n - 1` points, repeated if needed.
  set N := n - 1 with hN
  have hs : ∀ k, ∃ s : Fin N → X, (E k : Set X) ⊆ range s := fun k =>
    exists_fin_range_superset (E k) (by have := hEcard k; omega) x₀
  choose s hs using hs
  set Cs : ℕ → Set X := fun k => ⋃ j, S.star k (s k j) with hCs
  have hCsep : ∀ k, SeparatesIn univ (Cs k) P Q := fun k =>
    (hEsep k).superset (iUnion₂_subset fun e he => by
      obtain ⟨j, rfl⟩ := hs k he
      exact subset_iUnion (fun j => S.star k (s k j)) j)
  -- A subsequence along which the `n - 1` points converge.
  obtain ⟨x, φ, hφ, hlim⟩ := CompactSpace.tendsto_subseq s
  have hlimj : ∀ j, Tendsto (fun l => s (φ l) j) atTop (𝓝 (x j)) := fun j =>
    tendsto_pi_nhds.1 hlim j
  -- The nested closed sets `D_m`.
  set D : ℕ → Set X := fun m => closure (⋃ (l) (_ : m ≤ l), Cs (φ l)) with hD
  have hDanti : Antitone D := fun m m' hmm' => closure_mono (iUnion₂_subset fun l hl =>
    subset_iUnion₂ (s := fun l (_ : m ≤ l) => Cs (φ l)) l (hmm'.trans hl))
  have hDsep : ∀ m, SeparatesIn univ (D m) P Q := fun m =>
    (hCsep (φ m)).superset
      ((subset_iUnion₂ (s := fun l (_ : m ≤ l) => Cs (φ l)) m le_rfl).trans subset_closure)
  have hsepI := satz_gamma hcomp hP.isClosed hQ.isClosed (fun m => isClosed_closure) hDanti hDsep
  -- Every point of the intersection of the `D_m` is one of the limit points `x_j`.
  have hsub : (⋂ m, D m) ⊆ range x := by
    intro y hy
    by_contra hyx
    obtain ⟨ε, hε, hεx⟩ :=
      Metric.mem_nhds_iff.1 ((Set.finite_range x).isClosed.isOpen_compl.mem_nhds hyx)
    have hxj : ∀ j, ε ≤ dist (x j) y := fun j => by
      by_contra h
      push Not at h
      exact hεx (Metric.mem_ball.2 h) ⟨j, rfl⟩
    have hmesh : Tendsto (fun l => 2 * S.mesh (φ l)) atTop (𝓝 0) := by
      have : Tendsto (fun l => S.mesh (φ l)) atTop (𝓝 0) := S.tendsto_diam.comp hφ.tendsto_atTop
      simpa using this.const_mul 2
    have hev : ∀ᶠ l in atTop, (∀ j, dist (s (φ l) j) (x j) < ε / 3) ∧
        2 * S.mesh (φ l) < ε / 3 := by
      refine (Filter.eventually_all.2 fun j => ?_).and (hmesh.eventually (gt_mem_nhds ?_))
      · exact (hlimj j).eventually (Metric.ball_mem_nhds _ (by positivity))
      · positivity
    obtain ⟨L, hL⟩ := Filter.eventually_atTop.1 hev
    have hDL : D L ⊆ {z | ε / 3 ≤ dist z y} := by
      refine closure_minimal ?_ (isClosed_le continuous_const (continuous_id.dist continuous_const))
      intro z hz
      obtain ⟨l, hl, hzl⟩ := mem_iUnion₂.1 hz
      obtain ⟨j, hzj⟩ := mem_iUnion.1 hzl
      obtain ⟨hsj, hml⟩ := hL l hl
      obtain ⟨hnhds, hdiam⟩ := S.star_mem_nhds_and_diam_le (φ l) (s (φ l) j)
      have hzs : dist z (s (φ l) j) ≤ 2 * S.mesh (φ l) :=
        (Metric.dist_le_diam_of_mem Metric.isBounded_of_compactSpace hzj
          (mem_of_mem_nhds hnhds)).trans hdiam
      have h1 := hxj j
      have h2 := dist_triangle (x j) z y
      have h3 := dist_triangle (x j) (s (φ l) j) z
      have h4 := hsj j
      rw [dist_comm] at h4
      rw [dist_comm] at hzs
      show ε / 3 ≤ dist z y
      linarith
    have : ε / 3 ≤ dist y y := hDL (mem_iInter.1 hy L)
    rw [dist_self] at this
    linarith
  refine ⟨Finset.univ.image x, ?_, ?_⟩
  · calc (Finset.univ.image x).card ≤ (Finset.univ : Finset (Fin N)).card := Finset.card_image_le
      _ = N := by simp
      _ < n := by omega
  · rw [Finset.coe_image, Finset.coe_univ, image_univ]
    exact hsepI.superset hsub

/-- **Satz β** (`satz:beta`, p. 100). "Ist `K` ein kompakter regulär eindimensionaler Raum, welcher
zwischen den beiden endlichen Mengen `P` und `Q` `n`-punktig zusammenhängend ist, dann enthält `K`
`n` paarweise fremde Bögen, von denen jeder einen Punkt von `P` und einen Punkt von `Q` verbindet."
A regular one-dimensional space is one all of whose points are regular (p. 99).

Menger's proof (pp. 104-105) starts from a space with finitely many components ("Es sei `K` eine
regulär-eindimensionale Menge mit endlich vielen Komponenten"), which the system of continua and
Satz γ need, while the statement has no such hypothesis. The proof reduces to that case:
the union `Y` of the finitely many components of `K` meeting `P ∪ Q` is compact, all its points are
regular, and it has finitely many components; arcs in `Y` are arcs in `K`; and a finite set of
regular points separating `P` and `Q` in `Y` separates them in `K`
(`SeparatesIn.univ_of_unionComponents`). That last step uses the regularity of the separating
points, since the other components of `K` may accumulate on `Y`. In `Y` the argument is Menger's
(`exists_separating_of_finite_connectedComponents`), but for the nested sequence of separating sets
to which he applies Satz γ. He takes each set `C(S^k)` inside one of the sets `C(S^{k-1})`
("offenbar"), which nothing in the construction ensures: the curves `G_k` are chosen independently
at each step, and a separating set of `G_k` need not lie near one of `G_{k-1}`. The nested sequence
is instead obtained by compactness: along a subsequence of steps the `n - 1` points of `S^k`
converge, the closures `D_m` of the unions of the later sets `C(S^k)` are closed, nested and
separating, and their intersection, which separates by Satz γ, lies in the `n - 1` limit
points. -/
theorem satz_beta [CompactSpace X] (hreg : ∀ x : X, IsRegularPoint x) {P Q : Set X}
    (hP : P.Finite) (hQ : Q.Finite) {n : ℕ} (h : IsNPointConnected univ P Q n) :
    ∃ A : Fin n → Set X, (∀ i, ∃ a ∈ P, ∃ b ∈ Q, IsArc (A i) a b) ∧ Pairwise (fun i j => Disjoint (A i) (A j)) := by
  classical
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · exact ⟨fun i => i.elim0, fun i => i.elim0, fun i => i.elim0⟩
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
    (hPQ.preimage _) hn (by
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
    (∃ A : Fin n → Set X, (∀ i, ∃ a ∈ P, ∃ b ∈ Q, IsArc (A i) a b) ∧ Pairwise (fun i j => Disjoint (A i) (A j)) ∧
      M = ⋃ i, A i) ∨
      ∃ M' ⊂ M, IsCompact M' ∧ (∀ x : M', IsRegularPoint x) ∧ IsNPointConnected M' P Q n := by
  classical
  have hPM : P ⊆ M := h.1
  have hQM : Q ⊆ M := h.2.1
  have : CompactSpace M := isCompact_iff_compactSpace.mp hM
  have hPf : P.Finite := finite_of_encard_eq_coe hP
  have hQf : Q.Finite := finite_of_encard_eq_coe hQ
  obtain ⟨A', hA', hdisj'⟩ := satz_beta hreg (hPf.preimage Subtype.val_injective.injOn)
    (hQf.preimage Subtype.val_injective.injOn) ((isNPointConnected_univ_preimage_val_iff hPM hQM).2 h)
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
  have hconn := isNPointConnected_iUnion_arcs hA hdisj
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
