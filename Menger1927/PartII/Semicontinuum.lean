module

public import ContinuumTheory.Continuum.Semicontinuum
public import ContinuumTheory.Curve.ArcConnected
public import DimensionTheory.ZeroDimensional.Basic
public import Menger1927.External.HahnMazurkiewicz.IntervalImage
public import Menger1927.PartI.SatzEpsilon
public import Menger1927.PartII.Defs
public import Mathlib.Topology.InductiveDimension.Functions

/-! # Part II (p. 111): curves as a semicontinuum of arcs and a zero-dimensional set

"Schliesslich bemerken wir, dass die oben implizit verwendete Darstellung der Baumkurven als Summe
eines Semikontinuums, das sich aus abzählbar vielen Bögen zusammensetzt, und einer
nulldimensionalen Menge allgemein für reguläre Kurven gilt. Sogar jede im kleinen zusammenhängende
Kurve, zu deren sämtlichen Punkten beliebig kleine Umgebungen mit abzählbaren Begrenzungen
existieren, oder, wie wir statt dessen auch sagen, jede stetig durchlaufbare halbreguläre Kurve, ist
Summe eines Semikontinuums bestehend aus abzählbar vielen Bögen und einer nulldimensionalen Menge."

* `theorem_II_semicontinuum` (`II:semicontinuum`): the locally connected semiregular curves.
* `semicontinuum_of_isRegularCurve` (`II:semicontinuum-regular`): the regular curves, for which the
  paper sketches a proof. Its steps, for a system of continua as on p. 102 (`MengerSystem`): the
  arcs between the boundary points of each continuum (`MengerSystem.exists_countable_arcs`), their
  sum is a semicontinuum (`MengerSystem.isSemicontinuum_sUnion`), and its complement is
  zero-dimensional (`MengerSystem.zeroDimensionalSpace_compl_sUnion`).

The decomposition is stated as the paper's "Summe": a countable family of arcs whose union is a
semicontinuum, and a set of dimension `0` whose union with it is the curve. The complement of the
semicontinuum has dimension at most `0`, and may be empty: for an arc, the arcs of the paper's
sketch may cover the whole curve.

The paper's two names for the curves of `theorem_II_semicontinuum`, "im kleinen zusammenhängend"
and "stetig durchlaufbar", agree by the Hahn–Mazurkiewicz theorem
(`External.HahnMazurkiewicz.locallyConnectedSpace_iff_isIntervalImage`, `II:hahn-mazurkiewicz`);
the statement uses the first.
-/

@[expose] public section

open Set Topology TopologicalSpace

namespace Menger1927

/-- In a space with at most one point, the empty family of arcs has the empty union, a
semicontinuum, and the complement is zero-dimensional. -/
private theorem exists_arcs_of_subsingleton (X : Type*) [TopologicalSpace X] [Subsingleton X] :
    ∃ 𝒜 : Set (Set X), 𝒜.Countable ∧ (∀ A ∈ 𝒜, ∃ a b, IsArc A a b) ∧
      IsSemicontinuum (⋃₀ 𝒜) ∧ smallInductiveDimension ↥(⋃₀ 𝒜)ᶜ ≤ 0 := by
  have : DiscreteTopology ↥(⋃₀ (∅ : Set (Set X)))ᶜ := inferInstance
  exact ⟨∅, countable_empty, fun _ h => absurd h (notMem_empty _), fun _ h => absurd h (by simp),
    smallInductiveDimension_le_iff.2 (inferInstance : ZeroDimensionalSpace _)⟩

/-- If the complement of a set `S` of a nonempty space has dimension at most `0`, the space is the
union of `S` and of a set of dimension `0`: the complement of `S`, or one point when the complement
is empty. -/
private theorem exists_smallInductiveDimension_eq_zero {X : Type*} [TopologicalSpace X] [Nonempty X]
    {S : Set X} (h : smallInductiveDimension ↥Sᶜ ≤ 0) :
    ∃ Z : Set X, smallInductiveDimension Z = 0 ∧ S ∪ Z = univ := by
  have key : ∀ Z : Set X, Z.Nonempty → smallInductiveDimension Z ≤ 0 →
      smallInductiveDimension Z = 0 := fun Z hZ hZ0 => by
    refine hZ0.antisymm (not_lt.1 fun hlt => ?_)
    have : smallInductiveDimension Z = ⊥ := WithBot.lt_coe_bot.1 hlt
    exact not_isEmpty_iff.2 hZ.to_subtype (smallInductiveDimension_eq_bot.1 this)
  rcases (Sᶜ).eq_empty_or_nonempty with hS | hS
  · obtain ⟨x⟩ := ‹Nonempty X›
    refine ⟨{x}, key _ (singleton_nonempty x) (smallInductiveDimension_le_iff.2
      (inferInstance : ZeroDimensionalSpace ({x} : Set X))), ?_⟩
    rw [compl_empty_iff.1 hS, univ_union]
  · exact ⟨Sᶜ, key _ hS h, union_compl_self S⟩

/-- A family of arcs whose union is a semicontinuum with a complement of dimension at most `0`
represents a nonempty space as the sum of the semicontinuum and of a zero-dimensional set. -/
private theorem exists_arcs_union_eq_univ {X : Type*} [TopologicalSpace X] [Nonempty X]
    (h : ∃ 𝒜 : Set (Set X), 𝒜.Countable ∧ (∀ A ∈ 𝒜, ∃ a b, IsArc A a b) ∧
      IsSemicontinuum (⋃₀ 𝒜) ∧ smallInductiveDimension ↥(⋃₀ 𝒜)ᶜ ≤ 0) :
    ∃ 𝒜 : Set (Set X), 𝒜.Countable ∧ (∀ A ∈ 𝒜, ∃ a b, IsArc A a b) ∧
      IsSemicontinuum (⋃₀ 𝒜) ∧ smallInductiveDimension ↥(⋃₀ 𝒜)ᶜ ≤ 0 ∧
      ∃ Z : Set X, smallInductiveDimension Z = 0 ∧ ⋃₀ 𝒜 ∪ Z = univ := by
  obtain ⟨𝒜, h₁, h₂, h₃, h₄⟩ := h
  exact ⟨𝒜, h₁, h₂, h₃, h₄, exists_smallInductiveDimension_eq_zero h₄⟩

/-- (`II:semicontinuum`, p. 111) Every locally connected curve all of whose points are semiregular
(have arbitrarily small neighbourhoods with countable frontiers) is the union of a semicontinuum
made of countably many arcs and of a zero-dimensional set: there are a countable family `𝒜` of arcs
whose union is a semicontinuum and a set of small inductive dimension `0` that together make up the
curve. The complement of the semicontinuum has dimension at most `0`.

The paper gives no argument for these curves, and its argument for the regular ones uses that the
frontiers are finite. The argument here: the open sets with countable frontiers form a base, which
contains a countable base; the points of the frontiers of its members form a countable set, and an
arc is drawn from a fixed point of the curve to each of them, and to one more point. The union of
these arcs is a semicontinuum, because they have a common point, and it contains the frontiers of a
base, so its complement is zero-dimensional. -/
theorem theorem_II_semicontinuum {X : Type*} [MetricSpace X] (hX : IsCurve X)
    [LocallyConnectedSpace X] (hsr : ∀ x : X, IsSemiregularPoint x) :
    ∃ 𝒜 : Set (Set X), 𝒜.Countable ∧ (∀ A ∈ 𝒜, ∃ a b, IsArc A a b) ∧
      IsSemicontinuum (⋃₀ 𝒜) ∧ smallInductiveDimension ↥(⋃₀ 𝒜)ᶜ ≤ 0 ∧
      ∃ Z : Set X, smallInductiveDimension Z = 0 ∧ ⋃₀ 𝒜 ∪ Z = univ := by
  obtain ⟨hcpt, hconn, -⟩ := hX
  refine exists_arcs_union_eq_univ ?_
  rcases subsingleton_or_nontrivial X with hs | hnt
  · exact exists_arcs_of_subsingleton X
  -- A countable base of open sets with countable frontiers.
  have hbase : IsTopologicalBasis {V : Set X | IsOpen V ∧ (frontier V).Countable} :=
    isTopologicalBasis_of_isOpen_of_nhds (fun V hV => hV.1) fun x U hxU hU => by
      obtain ⟨V, hV, hxV, hVU, hVc⟩ := hsr x U (hU.mem_nhds hxU)
      exact ⟨V, ⟨hV, hVc⟩, hxV, hVU⟩
  obtain ⟨B, hBsub, hBc, hB⟩ := hbase.exists_countable
  -- The points of their frontiers, and a point `q` besides the base point `p`.
  obtain ⟨p, q, hpq⟩ := exists_pair_ne X
  set E : Set X := insert q (⋃ V ∈ B, frontier V) with hE
  have hEc : E.Countable := (hBc.biUnion fun V hV => (hBsub hV).2).insert q
  have harc : ∀ x : X, ∃ A, x ≠ p → IsArc A p x := fun x => by
    by_cases hx : x = p
    · exact ⟨∅, fun h => absurd hx h⟩
    obtain ⟨A, -, hA⟩ := isOpen_univ.exists_isArc_of_isConnected isConnected_univ (mem_univ p)
      (mem_univ x) (Ne.symm hx)
    exact ⟨A, fun _ => hA⟩
  choose A hA using harc
  refine ⟨A '' (E \ {p}), (hEc.mono sdiff_subset).image A, ?_, ?_, ?_⟩
  · rintro _ ⟨x, hx, rfl⟩
    exact ⟨p, x, hA x hx.2⟩
  · refine isSemicontinuum_sUnion_of_mem (p := p) ?_
    rintro _ ⟨x, hx, rfl⟩
    exact ⟨(hA x hx.2).isCompact, (hA x hx.2).isConnected, (hA x hx.2).left_mem⟩
  · -- The union of the arcs contains the points of `E`, `p` on the arc to `q`.
    have hEsub : E ⊆ ⋃₀ (A '' (E \ {p})) := fun x hx => by
      by_cases hxp : x = p
      · subst hxp
        exact ⟨_, mem_image_of_mem A ⟨mem_insert _ _, hpq.symm⟩, (hA q hpq.symm).left_mem⟩
      · exact ⟨_, mem_image_of_mem A ⟨hx, hxp⟩, (hA x hxp).right_mem⟩
    refine smallInductiveDimension_le_iff.2 (hB.zeroDimensionalSpace_subtype fun V hV => ?_)
    exact disjoint_compl_right_iff_subset.2
      (((subset_biUnion_of_mem hV).trans (subset_insert q _)).trans hEsub)

/-! ## Regular curves: the argument of the paper -/

namespace MengerSystem

variable {X : Type*} [MetricSpace X] {F : Set X} (S : MengerSystem F)

/-- The boundary of a continuum of a step is finite. -/
theorem finite_bd (k : ℕ) (i : Fin (S.m k)) : (S.bd k i).Finite := by
  rw [bd, inter_iUnion₂]
  exact finite_iUnion fun j => finite_iUnion fun hj => S.finite_inter k i j (Ne.symm hj)

/-- A continuum of a step without its boundary is open: the complement of the union of the other
continua of the step. -/
theorem isOpen_sdiff_bd (k : ℕ) (i : Fin (S.m k)) : IsOpen (S.C k i \ S.bd k i) := by
  have hU : IsClosed (⋃ (j) (_ : j ≠ i), S.C k j) :=
    isClosed_iUnion_of_finite fun j => isClosed_iUnion_of_finite fun _ => S.isClosed k j
  convert hU.isOpen_compl using 1
  ext x
  refine ⟨fun hx h => hx.2 ⟨hx.1, h⟩, fun hx => ?_⟩
  obtain ⟨j, hj⟩ := S.exists_mem k x
  by_cases hji : j = i
  · subst hji
    exact ⟨hj, fun h => hx h.2⟩
  · exact absurd (mem_iUnion₂.2 ⟨j, hji, hj⟩) hx

/-- A point of two continua of a step is a boundary point of the first. -/
theorem mem_bd {k : ℕ} {i j : Fin (S.m k)} {p : X} (hij : i ≠ j) (hi : p ∈ S.C k i)
    (hj : p ∈ S.C k j) : p ∈ S.bd k i :=
  ⟨hi, mem_iUnion₂.2 ⟨j, hij.symm, hj⟩⟩

/-- A boundary point of a continuum of a step is a boundary point of every continuum of the step
that contains it. -/
theorem mem_bd_of_mem {k : ℕ} {i j : Fin (S.m k)} {p : X} (hi : p ∈ S.bd k i)
    (hj : p ∈ S.C k j) : p ∈ S.bd k j := by
  by_cases hij : i = j
  · exact hij ▸ hi
  · exact S.mem_bd (Ne.symm hij) hj hi.1

/-- A boundary point of a step is a boundary point of every later step: two continua of the step
that contain it have children that contain it. -/
theorem exists_mem_bd_of_le {k m : ℕ} (hkm : k ≤ m) {i : Fin (S.m k)} {p : X}
    (hp : p ∈ S.bd k i) : ∃ j, p ∈ S.bd m j := by
  induction m, hkm using Nat.le_induction with
  | base => exact ⟨i, hp⟩
  | succ m _ ih =>
    obtain ⟨j, hpj, hj⟩ := ih
    obtain ⟨l, hlj, hpl⟩ := mem_iUnion₂.1 hj
    rw [S.eq_iUnion_children m j] at hpj
    rw [S.eq_iUnion_children m l] at hpl
    obtain ⟨j', hj', hpj'⟩ := mem_iUnion₂.1 hpj
    obtain ⟨l', hl', hpl'⟩ := mem_iUnion₂.1 hpl
    exact ⟨j', S.mem_bd (fun h => hlj (by rw [← hj', ← hl', h])) hpj' hpl'⟩

/-- In a connected space, if the continua of a step that contain `p` have no boundary point but
`p`, then they cover the space: their union and the union of the other continua of the step are
closed and disjoint. -/
theorem star_eq_univ [ConnectedSpace X] {k : ℕ} {p : X}
    (h : ∀ i, p ∈ S.C k i → S.bd k i ⊆ {p}) : S.star k p = univ := by
  set N := ⋃ (i) (_ : p ∉ S.C k i), S.C k i
  have hN : IsClosed N :=
    isClosed_iUnion_of_finite fun i => isClosed_iUnion_of_finite fun _ => S.isClosed k i
  have hst : IsClosed (S.star k p) :=
    isClosed_iUnion_of_finite fun i => isClosed_iUnion_of_finite fun _ => S.isClosed k i
  have hcompl : (S.star k p)ᶜ = N := by
    ext x
    constructor
    · intro hx
      obtain ⟨i, hi⟩ := S.exists_mem k x
      exact mem_iUnion₂.2 ⟨i, fun hp => hx (mem_iUnion₂.2 ⟨i, hp, hi⟩), hi⟩
    · intro hx hx'
      obtain ⟨j, hpj, hxj⟩ := mem_iUnion₂.1 hx
      obtain ⟨i, hpi, hxi⟩ := mem_iUnion₂.1 hx'
      have hij : i ≠ j := fun hij => hpj (hij ▸ hpi)
      exact hpj (h i hpi (S.mem_bd hij hxi hxj) ▸ hxj)
  obtain ⟨i, hi⟩ := S.exists_mem k p
  exact IsClopen.eq_univ ⟨hst, isClosed_compl_iff.1 (hcompl ▸ hN)⟩
    ⟨p, mem_iUnion₂.2 ⟨i, hi, hi⟩⟩

/-- (p. 111) "in jedem dieser Kontinua je zwei Begrenzungspunkte durch einen Teilbogen zu
verbinden": in a space all of whose points are regular, there is a countable family of arcs, each
an arc in a continuum of the system between two of its boundary points, that contains such an arc
for every continuum and any two of its boundary points. The continua are countably many, and the
boundary of each is finite. -/
theorem exists_countable_arcs (hreg : ∀ x : X, IsRegularPoint x) :
    ∃ 𝒜 : Set (Set X), 𝒜.Countable ∧
      (∀ A ∈ 𝒜, ∃ k i, A ⊆ S.C k i ∧ ∃ a ∈ S.bd k i, ∃ b ∈ S.bd k i, IsArc A a b) ∧
      ∀ k i, ∀ a ∈ S.bd k i, ∀ b ∈ S.bd k i, a ≠ b → ∃ A ∈ 𝒜, IsArc A a b := by
  have hjoin : ∀ k i, ∀ a b : X, ∃ A, a ∈ S.bd k i → b ∈ S.bd k i → a ≠ b →
      A ⊆ S.C k i ∧ IsArc A a b := by
    intro k i a b
    by_cases h : a ∈ S.bd k i ∧ b ∈ S.bd k i ∧ a ≠ b
    · obtain ⟨A, hA, hab⟩ := (S.isCompact k i).exists_isArc_subset_of_isRegularPoint
        (S.isConnected k i) (fun x _ => hreg x) h.1.1 h.2.1.1 h.2.2
      exact ⟨A, fun _ _ _ => ⟨hA, hab⟩⟩
    · exact ⟨∅, fun ha hb hab => absurd ⟨ha, hb, hab⟩ h⟩
  choose arc harc using hjoin
  refine ⟨⋃ (k) (i), (fun q : X × X => arc k i q.1 q.2) ''
    {q | q.1 ∈ S.bd k i ∧ q.2 ∈ S.bd k i ∧ q.1 ≠ q.2}, ?_, ?_, ?_⟩
  · refine countable_iUnion fun k => countable_iUnion fun i => Finite.countable (Finite.image _ ?_)
    exact ((S.finite_bd k i).prod (S.finite_bd k i)).subset fun q hq => ⟨hq.1, hq.2.1⟩
  · intro A hA
    obtain ⟨k, i, ⟨a, b⟩, ⟨ha, hb, hab⟩, rfl⟩ := mem_iUnion₂.1 hA
    exact ⟨k, i, (harc k i a b ha hb hab).1, a, ha, b, hb, (harc k i a b ha hb hab).2⟩
  · intro k i a ha b hb hab
    exact ⟨_, mem_iUnion₂.2 ⟨k, i, (a, b), ⟨ha, hb, hab⟩, rfl⟩, (harc k i a b ha hb hab).2⟩

variable {S} {𝒜 : Set (Set X)}

/-- The sum of the arcs contains the boundary points of the continua of every step, in a connected
space with more than one point. A boundary point `p` of a step is one of every later step, and at a
step whose continua are small, the continua that contain `p` do not cover the space, so that one of
them has another boundary point; an arc of the family joins it to `p`. -/
theorem bd_subset_sUnion [CompactSpace X] [ConnectedSpace X] [Nontrivial X]
    (h𝒜 : ∀ k i, ∀ a ∈ S.bd k i, ∀ b ∈ S.bd k i, a ≠ b → ∃ A ∈ 𝒜, IsArc A a b)
    (k : ℕ) (i : Fin (S.m k)) : S.bd k i ⊆ ⋃₀ 𝒜 := by
  intro p hp
  obtain ⟨q, hqp⟩ := exists_ne p
  -- A later step whose continua have diameters less than half the distance from `p` to `q`.
  obtain ⟨m, hkm, hm⟩ : ∃ m ≥ k, S.mesh m < dist p q / 2 :=
    ((Filter.eventually_ge_atTop k).and (S.tendsto_diam.eventually_lt_const
      (half_pos (dist_pos.2 hqp.symm)))).exists
  obtain ⟨j, hpj⟩ := S.exists_mem_bd_of_le hkm hp
  -- One of its continua contains `p` and has another boundary point.
  obtain ⟨l, hpl, x, hx, hxp⟩ : ∃ l, p ∈ S.C m l ∧ ∃ x ∈ S.bd m l, x ≠ p := by
    by_contra! hcon
    have huniv := S.star_eq_univ (k := m) (p := p) fun l hl x hx => hcon l hl x hx
    have h1 := Metric.dist_le_diam_of_mem (Metric.isBounded_of_compactSpace (s := S.star m p))
      (huniv ▸ mem_univ p) (huniv ▸ mem_univ q)
    linarith [(S.star_mem_nhds_and_diam_le m p).2]
  obtain ⟨A, hA, hAx⟩ := h𝒜 m l p (S.mem_bd_of_mem hpj hpl) x hx hxp.symm
  exact ⟨A, hA, hAx.left_mem⟩

/-- Any two boundary points of the continua of one step lie in a continuum contained in the sum of
the arcs: the continua of the step that contain a boundary point so joined to `a`, and the other
continua of the step, have disjoint unions, which are closed and cover the connected space. -/
theorem exists_isConnected_of_mem_bd [CompactSpace X] [ConnectedSpace X] [Nontrivial X]
    (h𝒜 : ∀ k i, ∀ a ∈ S.bd k i, ∀ b ∈ S.bd k i, a ≠ b → ∃ A ∈ 𝒜, IsArc A a b)
    {k : ℕ} {i j : Fin (S.m k)} {a b : X} (ha : a ∈ S.bd k i) (hb : b ∈ S.bd k j) :
    ∃ K ⊆ ⋃₀ 𝒜, IsCompact K ∧ IsConnected K ∧ a ∈ K ∧ b ∈ K := by
  -- `Z`: the boundary points of the step that are joined to `a`.
  set Z : Set X := {z | (∃ l, z ∈ S.bd k l) ∧
    ∃ K ⊆ ⋃₀ 𝒜, IsCompact K ∧ IsConnected K ∧ a ∈ K ∧ z ∈ K} with hZ
  have haZ : a ∈ Z := ⟨⟨i, ha⟩, {a}, singleton_subset_iff.2 (bd_subset_sUnion h𝒜 k i ha),
    isCompact_singleton, isConnected_singleton, rfl, rfl⟩
  -- The boundary points of a continuum that meets `Z` lie in `Z`.
  have hstep : ∀ l, ∀ z ∈ S.C k l, z ∈ Z → ∀ x ∈ S.bd k l, x ∈ Z := by
    intro l z hzl hz x hx
    by_cases hzx : z = x
    · exact hzx ▸ hz
    obtain ⟨⟨l', hl'⟩, K, hKU, hKc, hKconn, haK, hzK⟩ := hz
    obtain ⟨A, hA, hAzx⟩ := h𝒜 k l z (S.mem_bd_of_mem hl' hzl) x hx hzx
    exact ⟨⟨l, hx⟩, K ∪ A, union_subset hKU (subset_sUnion_of_mem hA), hKc.union hAzx.isCompact,
      hKconn.union ⟨z, hzK, hAzx.left_mem⟩ hAzx.isConnected, Or.inl haK, Or.inr hAzx.right_mem⟩
  set V := ⋃ (l) (_ : (S.C k l ∩ Z).Nonempty), S.C k l
  set W := ⋃ (l) (_ : ¬ (S.C k l ∩ Z).Nonempty), S.C k l
  have hV : IsClosed V :=
    isClosed_iUnion_of_finite fun l => isClosed_iUnion_of_finite fun _ => S.isClosed k l
  have hW : IsClosed W :=
    isClosed_iUnion_of_finite fun l => isClosed_iUnion_of_finite fun _ => S.isClosed k l
  have hcompl : Vᶜ = W := by
    ext x
    constructor
    · intro hx
      obtain ⟨l, hl⟩ := S.exists_mem k x
      exact mem_iUnion₂.2 ⟨l, fun h => hx (mem_iUnion₂.2 ⟨l, h, hl⟩), hl⟩
    · intro hx hx'
      obtain ⟨l, hl, hxl⟩ := mem_iUnion₂.1 hx
      obtain ⟨l', ⟨z, hzl', hz⟩, hxl'⟩ := mem_iUnion₂.1 hx'
      have hne : l' ≠ l := fun h => hl (h ▸ ⟨z, hzl', hz⟩)
      exact hl ⟨x, hxl, hstep l' z hzl' hz x (S.mem_bd hne hxl' hxl)⟩
  have huniv : V = univ := IsClopen.eq_univ ⟨hV, isClosed_compl_iff.1 (hcompl ▸ hW)⟩
    ⟨a, mem_iUnion₂.2 ⟨i, ⟨a, ha.1, haZ⟩, ha.1⟩⟩
  obtain ⟨l, ⟨z, hzl, hz⟩, hbl⟩ := mem_iUnion₂.1 (huniv ▸ mem_univ b : b ∈ V)
  exact (hstep l z hzl hz b (S.mem_bd_of_mem hb hbl)).2

/-- (p. 111) "Die Summe aller dieser Bögen ist ein Semikontinuum": in a compact connected space, the
union of arcs between boundary points of the continua of the system, one at least for any two
boundary points of each continuum, is a semicontinuum. Two arcs of the family end in boundary points
of one step, the later of theirs, and these lie in a continuum contained in the union
(`exists_isConnected_of_mem_bd`). -/
theorem isSemicontinuum_sUnion [CompactSpace X] [ConnectedSpace X]
    (h𝒜arc : ∀ A ∈ 𝒜, ∃ k i, ∃ a ∈ S.bd k i, ∃ b ∈ S.bd k i, IsArc A a b)
    (h𝒜 : ∀ k i, ∀ a ∈ S.bd k i, ∀ b ∈ S.bd k i, a ≠ b → ∃ A ∈ 𝒜, IsArc A a b) :
    IsSemicontinuum (⋃₀ 𝒜) := by
  rintro x ⟨A, hA, hxA⟩ y ⟨B, hB, hyB⟩
  obtain ⟨k, i, a, ha, a', -, hAa⟩ := h𝒜arc A hA
  obtain ⟨l, j, b, hb, b', -, hBb⟩ := h𝒜arc B hB
  have : Nontrivial X := ⟨a, a', hAa.ne⟩
  obtain ⟨i', ha'⟩ := S.exists_mem_bd_of_le (le_max_left k l) ha
  obtain ⟨j', hb'⟩ := S.exists_mem_bd_of_le (le_max_right k l) hb
  obtain ⟨K, hKU, hKc, hKconn, haK, hbK⟩ := exists_isConnected_of_mem_bd h𝒜 ha' hb'
  exact ⟨A ∪ K ∪ B, union_subset (union_subset (subset_sUnion_of_mem hA) hKU)
    (subset_sUnion_of_mem hB), (hAa.isCompact.union hKc).union hBb.isCompact,
    (hAa.isConnected.union ⟨a, hAa.left_mem, haK⟩ hKconn).union ⟨b, Or.inr hbK, hBb.left_mem⟩
      hBb.isConnected, Or.inl (Or.inl hxA), Or.inr hyB⟩

/-- (p. 111) "mit nulldimensionalem Komplement": in a compact connected space with more than one
point, the complement of the union of the arcs is zero-dimensional. A point of the complement is a
boundary point of no continuum of the system, so at every step it lies in the open set `C \ bd C`
of one continuum `C`, whose frontier is contained in `bd C`, hence in the union of the arcs; the
diameters of the continua tend to `0`. -/
theorem zeroDimensionalSpace_compl_sUnion [CompactSpace X] [ConnectedSpace X] [Nontrivial X]
    (h𝒜 : ∀ k i, ∀ a ∈ S.bd k i, ∀ b ∈ S.bd k i, a ≠ b → ∃ A ∈ 𝒜, IsArc A a b) :
    ZeroDimensionalSpace ↥(⋃₀ 𝒜)ᶜ := by
  refine zeroDimensionalSpace_of_forall_exists_frontier_disjoint fun x hx N hN => ?_
  obtain ⟨ε, hε, hεN⟩ := Metric.mem_nhds_iff.1 hN
  obtain ⟨k, hk⟩ := (S.tendsto_diam.eventually_lt_const hε).exists
  obtain ⟨i, hi⟩ := S.exists_mem k x
  refine ⟨S.C k i \ S.bd k i, S.isOpen_sdiff_bd k i,
    ⟨hi, fun h => hx (bd_subset_sUnion h𝒜 k i h)⟩, fun y hy => hεN ?_, ?_⟩
  · refine (Metric.dist_le_diam_of_mem (S.isCompact k i).isBounded hy.1 hi).trans_lt
      (lt_of_le_of_lt ?_ hk)
    exact le_ciSup (f := fun i => Metric.diam (S.C k i)) (finite_range _).bddAbove i
  · refine disjoint_compl_right_iff_subset.2 fun y hy => bd_subset_sUnion h𝒜 k i ?_
    rw [(S.isOpen_sdiff_bd k i).frontier_eq] at hy
    by_contra hyb
    exact hy.2 ⟨closure_minimal sdiff_subset (S.isClosed k i) hy.1, hyb⟩

end MengerSystem

/-- (`II:semicontinuum-regular`, p. 111) "Liegt z. B. eine reguläre Kurve vor, so hat man nur ein
System von Kontinua mit den oben (S. 102) angegebenen Eigenschaften zu bilden und in jedem dieser
Kontinua je zwei Begrenzungspunkte durch einen Teilbogen zu verbinden. Die Summe aller dieser
Bögen ist ein Semikontinuum mit nulldimensionalem Komplement": every regular curve is the union of a
semicontinuum made of countably many arcs, with a complement of dimension at most `0`, and of a set
of dimension `0`.

The proof is the paper's: the system of continua of p. 102 (`exists_mengerSystem`), the arcs between
the boundary points of its continua (`MengerSystem.exists_countable_arcs`), and the two properties
of their sum, for which the paper gives no argument (`MengerSystem.isSemicontinuum_sUnion`,
`MengerSystem.zeroDimensionalSpace_compl_sUnion`). A one-point space, which `IsRegularCurve` allows,
has no arcs and is zero-dimensional. -/
theorem semicontinuum_of_isRegularCurve {X : Type*} [MetricSpace X] (hX : IsRegularCurve X) :
    ∃ 𝒜 : Set (Set X), 𝒜.Countable ∧ (∀ A ∈ 𝒜, ∃ a b, IsArc A a b) ∧
      IsSemicontinuum (⋃₀ 𝒜) ∧ smallInductiveDimension ↥(⋃₀ 𝒜)ᶜ ≤ 0 ∧
      ∃ Z : Set X, smallInductiveDimension Z = 0 ∧ ⋃₀ 𝒜 ∪ Z = univ := by
  obtain ⟨⟨hcpt, hconn, -⟩, hreg⟩ := hX
  refine exists_arcs_union_eq_univ ?_
  rcases subsingleton_or_nontrivial X with hs | hnt
  · exact exists_arcs_of_subsingleton X
  obtain ⟨S⟩ := exists_mengerSystem hreg inferInstance (finite_empty (α := X))
  obtain ⟨𝒜, hc, harc, hjoin⟩ := S.exists_countable_arcs hreg
  refine ⟨𝒜, hc, fun A hA => ?_, MengerSystem.isSemicontinuum_sUnion (fun A hA => ?_) hjoin,
    smallInductiveDimension_le_iff.2 (MengerSystem.zeroDimensionalSpace_compl_sUnion hjoin)⟩
  · obtain ⟨-, -, -, a, -, b, -, h⟩ := harc A hA
    exact ⟨a, b, h⟩
  · obtain ⟨k, i, -, h⟩ := harc A hA
    exact ⟨k, i, h⟩

end Menger1927
