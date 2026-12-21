module

public import Menger1927.PartIII.Defs
public import Menger1927.External.Menger1924.Covering
public import ContinuumTheory.Order.DerivedSetLocal

/-! # Part III (pp. 114-115): the points of genus `≧ α` at a point of type `(α, n)`

"Es sei `α` eine isolierte Zahl der ersten oder zweiten Zahlenklasse. Ist `p` ein Punkt von einem
Typus `(α, n)` in der Kurve `K`, dann ist der Punkt `p` von einem Typus `≧ (1, n)` für die Menge
aller Punkte von `K`, deren Geschlecht `≧ α` ist."

## Readings

* "`p` ist von einem Typus `≧ (1, n)` für die Menge `G`" is read as the paper itself spells out its
  negation on p. 114: "dass die Menge aller Punkte von einem Geschlecht `≧ α` in `p` von einem Typus
  `< (1, n)` sei, d. h. ..., dass beliebig kleine Umgebungen von `p` existieren, deren Begrenzungen
  weniger als `n` Punkte enthalten, in denen `K` ein Geschlecht `≧ α` besitzt." So the conclusion
  is that `p` does not have arbitrarily small open neighbourhoods whose frontiers contain fewer
  than `n` points of `G`.
* The points of genus `≧ α` include those that are not semiregular (genus `⊤`). The proof needs
  them in `G`: it gives each point of the boundary outside `G` a small neighbourhood whose boundary
  has an empty derived set of order `α - 1`, which a point that is not semiregular lacks.
* In the remark of p. 115, "die Menge aller Punkte von einem Typus `≧ (α, 2)`" is read as the
  points of genus `> α` (whose types, when they have one, exceed `(α, 2)`; those of limit genus, and
  those that are not semiregular, are of higher genus than `α`) together with the points of type
  `(α, m)`, `m ≥ 2`. It is a subset of the points of genus `≧ α`: the remark strengthens the
  Theorem.

## The proof (pp. 114-115)

The paper derives a contradiction from a neighbourhood `U ⋐ Z(p)` whose boundary `B(U)` has,
outside a set `A` of at most `n - 1` points, only points of genus `< α`. It assigns to each
`q ∈ B(U) - A` a neighbourhood `U(q)` "so dass die `α`-te Ableitung der Begrenzung von `U(q)` leer
ist", selects `U₁, U₂, …` by the covering theorem (`External.Menger1924.exists_countable_cover`),
and shows `B^α(V) ⊆ A` for `V = U + ΣUₙ`. The contradiction needs the `(α - 1)`-th derived sets:
the hypothesis on `Z(p)` bounds `B^(α-1)` from below, and an `α`-th derived set with fewer than
`n` points contradicts nothing (a point of genus `α` has arbitrarily small neighbourhoods with
`B^α = ∅`). With `α - 1` throughout, which the hypothesis allows (a point of genus `< α` has genus
`≦ α - 1`, `α` being isolated), the argument goes through.

## References

* K. Menger, *Zur allgemeinen Kurventheorie*, Fund. Math. 10 (1927), 96-115, pp. 114-115.
-/

@[expose] public section

open Set Topology Ordinal

universe u

namespace Menger1927

/-! ### The neighbourhood `V = U + ΣUₙ` -/

section Union

variable {X : Type u} [MetricSpace X] {U₀ A s : Set X} {U : X → Set X}

/-- Condition 2) of the covering theorem, near a point `x` outside the finite set `A`: some
neighbourhood of `x` meets the closures of only finitely many of the selected sets. -/
theorem exists_isOpen_disjoint_closure (hA : A.Finite)
    (h2 : ∀ W : Set X, IsOpen W → A ⊆ W → {q ∈ s | ¬ U q ⊆ W}.Finite) {x : X} (hx : x ∉ A) :
    ∃ O, IsOpen O ∧ x ∈ O ∧ {q ∈ s | ¬ Disjoint (closure (U q)) O}.Finite := by
  obtain ⟨W, O, hW, hO, hAW, hxO, hWO⟩ :=
    hA.isCompact.separation_of_notMem hx
  refine ⟨O, hO, hxO, (h2 W hW hAW).subset fun q hq => ⟨hq.1, fun hqW => hq.2 ?_⟩⟩
  exact (hWO.closure_left hO).mono_left (closure_mono hqW)

/-- (p. 115) `B(V) ⊆ A + ΣB(Uₙ)` for `V = U + ΣUₙ`: the boundary of `V` lies in the union of `A`
and of the boundaries of the selected sets `Uₙ`, "mit Rücksicht auf die Bedingungen 1) und 2)". -/
theorem frontier_union_biUnion_subset (hU₀ : IsOpen U₀) (hA : A.Finite)
    (hU : ∀ q ∈ s, IsOpen (U q)) (h1 : frontier U₀ \ A ⊆ ⋃ q ∈ s, U q)
    (h2 : ∀ W : Set X, IsOpen W → A ⊆ W → {q ∈ s | ¬ U q ⊆ W}.Finite) :
    frontier (U₀ ∪ ⋃ q ∈ s, U q) ⊆ A ∪ ⋃ q ∈ s, frontier (U q) := by
  intro x hx
  by_contra hcon
  rw [mem_union, not_or] at hcon
  obtain ⟨hxA, hxU⟩ := hcon
  rw [(hU₀.union (isOpen_biUnion hU)).frontier_eq] at hx
  obtain ⟨O, hO, hxO, hfin⟩ := exists_isOpen_disjoint_closure hA h2 hxA
  have hcl : x ∈ closure (U₀ ∪ ⋃ q ∈ {q ∈ s | ¬ Disjoint (closure (U q)) O}, U q) := by
    refine closure_mono ?_ (hO.inter_closure ⟨hxO, hx.1⟩)
    rintro y ⟨hyO, hy | hy⟩
    · exact Or.inl hy
    · obtain ⟨q, hq, hyq⟩ := mem_iUnion₂.1 hy
      exact Or.inr (mem_iUnion₂.2 ⟨q, ⟨hq, not_disjoint_iff.2 ⟨y, subset_closure hyq, hyO⟩⟩, hyq⟩)
  rw [closure_union, hfin.closure_biUnion] at hcl
  rcases hcl with h | h
  · have hxF : x ∈ frontier U₀ := by
      rw [hU₀.frontier_eq]
      exact ⟨h, fun h' => hx.2 (Or.inl h')⟩
    exact hx.2 (Or.inr (h1 ⟨hxF, hxA⟩))
  · obtain ⟨q, hq, hxq⟩ := mem_iUnion₂.1 h
    refine hxU (mem_iUnion₂.2 ⟨q, hq.1, ?_⟩)
    rw [(hU q hq.1).frontier_eq]
    exact ⟨hxq, fun h' => hx.2 (Or.inr (mem_iUnion₂.2 ⟨q, hq.1, h'⟩))⟩

/-- (p. 115) `B^β(V) ⊆ A + ΣB^β(Uₙ)` for `V = U + ΣUₙ`: the derived sets of the boundary of `V` lie
in the union of `A` and of those of the boundaries of the selected sets, "mit Rücksicht auf die
Bedingung 2)". -/
theorem transfiniteDerivedSet_frontier_union_biUnion_subset (hU₀ : IsOpen U₀) (hA : A.Finite)
    (hU : ∀ q ∈ s, IsOpen (U q)) (h1 : frontier U₀ \ A ⊆ ⋃ q ∈ s, U q)
    (h2 : ∀ W : Set X, IsOpen W → A ⊆ W → {q ∈ s | ¬ U q ⊆ W}.Finite) (β : Ordinal.{u}) :
    transfiniteDerivedSet (frontier (U₀ ∪ ⋃ q ∈ s, U q)) β ⊆
      A ∪ ⋃ q ∈ s, transfiniteDerivedSet (frontier (U q)) β := by
  intro x hx
  by_cases hxA : x ∈ A
  · exact Or.inl hxA
  obtain ⟨O, hO, hxO, hfin⟩ := exists_isOpen_disjoint_closure hA h2 hxA
  have hsub : frontier (U₀ ∪ ⋃ q ∈ s, U q) ∩ (O ∩ Aᶜ) ⊆
      ⋃ q ∈ hfin.toFinset, frontier (U q) := by
    rintro y ⟨hy, hyO, hyA⟩
    obtain ⟨q, hq, hyq⟩ := mem_iUnion₂.1
      ((frontier_union_biUnion_subset hU₀ hA hU h1 h2 hy).resolve_left hyA)
    exact mem_iUnion₂.2 ⟨q, hfin.mem_toFinset.2
      ⟨hq, not_disjoint_iff.2 ⟨y, frontier_subset_closure hyq, hyO⟩⟩, hyq⟩
  have h := transfiniteDerivedSet_inter_subset_of_isOpen (hO.inter hA.isClosed.isOpen_compl) hsub β
    ⟨hx, hxO, hxA⟩
  rw [transfiniteDerivedSet_biUnion_finset _ fun _ _ => isClosed_frontier] at h
  obtain ⟨q, hq, hxq⟩ := mem_iUnion₂.1 h
  exact Or.inr (mem_iUnion₂.2 ⟨q, (hfin.mem_toFinset.1 hq).1, hxq⟩)

end Union

variable {X : Type u} [MetricSpace X]

/-- (p. 114) A point `q` of genus `< α`, for an isolated `α = β + 1`, has inside each of its
neighbourhoods an open neighbourhood `U(q)` whose boundary has an empty derived set of order
`α - 1 = β`. -/
theorem genusLE_of_genus_lt {X : Type u} [TopologicalSpace X] {q : X} {β : Ordinal.{u}}
    (h : genus q < ((β + 1 : Ordinal.{u}) : WithTop Ordinal.{u})) : GenusLE q β := by
  obtain ⟨γ, hγ, hγβ⟩ := WithTop.lt_iff_exists_coe.1 h
  rw [← genus_le_coe_iff, hγ]
  rw [hγ] at h
  exact WithTop.coe_le_coe.2 (Order.lt_add_one_iff.1 (WithTop.coe_lt_coe.1 h))

/-- **Theorem** (`thm:III-type`, p. 114) Let `α` be an isolated ordinal of the first or second
number class. If `p` is a point of type `(α, n)` of the curve, then `p` is of type `≧ (1, n)` for
the set of the points of genus `≧ α`: it does not have arbitrarily small open neighbourhoods whose
frontiers contain fewer than `n` points of genus `≧ α`.

The proof is the paper's (pp. 114-115), with the derived sets of order `α - 1` in place of those of
order `α`; see the module docstring. -/
theorem theorem_III_type (hX : IsCurve X) {α : Ordinal.{u}} (_hiso : ∃ β : Ordinal.{u}, α = β + 1)
    (_hα : α < ω₁) {p : X} {n : ℕ} (hp : HasType p α n) :
    ¬ ∀ U ∈ 𝓝 p, ∃ V, IsOpen V ∧ p ∈ V ∧ V ⊆ U ∧
      (frontier V ∩ {q : X | (α : WithTop Ordinal.{u}) ≤ genus q}).encard < n := by
  intro hsmall
  have := hX.1
  obtain ⟨-, β, rfl, htype⟩ := hp
  -- `n = m + 1`, and `Z` is a neighbourhood of `p` such that the boundary of each neighbourhood of
  -- `p` in `Z` has at least `n` points in its derived set of order `β = α - 1`.
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := by
    refine Nat.exists_eq_succ_of_ne_zero fun h0 => ?_
    obtain ⟨V, -, -, -, hV⟩ := hsmall univ Filter.univ_mem
    rw [h0, Nat.cast_zero] at hV
    exact absurd hV not_lt_zero
  have hZ : ¬ DerivedFrontierLE p β m := fun h => by
    have := (htype m).1 h
    exact absurd (Nat.cast_le.1 this) (by omega)
  refine hZ fun Z hZp => ?_
  -- A neighbourhood `U₀` of `p` with closure in `Z`, whose boundary has, outside a set `A` of at
  -- most `n - 1` points, only points of genus `< α`.
  obtain ⟨Z', hZ'p, hZ'c, hZ'⟩ := exists_mem_nhds_isClosed_subset (interior_mem_nhds.2 hZp)
  obtain ⟨U₀, hU₀, hpU₀, hU₀Z, hlt⟩ := hsmall Z' hZ'p
  set A := frontier U₀ ∩ {q : X | ((β + 1 : Ordinal.{u}) : WithTop Ordinal.{u}) ≤ genus q} with hAdef
  have hA : A.Finite := finite_of_encard_le_coe hlt.le
  have hAm : A.encard ≤ m := by
    rw [Nat.cast_add, Nat.cast_one] at hlt
    exact (ENat.lt_add_one_iff (ENat.natCast_ne_top m)).1 hlt
  have hclZ : closure U₀ ⊆ interior Z := (hZ'c.closure_subset_iff.2 hU₀Z).trans hZ'
  -- The neighbourhoods `U(q)`.
  have hUq : ∀ q : X, ∃ W : Set X, q ∈ frontier U₀ \ A → IsOpen W ∧ q ∈ W ∧ W ⊆ interior Z ∧
      (∀ a ∈ A, W ⊆ Metric.ball q (dist q a)) ∧ transfiniteDerivedSet (frontier W) β = ∅ := by
    intro q
    by_cases hq : q ∈ frontier U₀ \ A
    · have hN : interior Z ∩ ⋂ a ∈ A, Metric.ball q (dist q a) ∈ 𝓝 q := by
        refine Filter.inter_mem (isOpen_interior.mem_nhds (hclZ (frontier_subset_closure hq.1)))
          ((Filter.biInter_mem hA).2 fun a ha => Metric.ball_mem_nhds q (dist_pos.2 ?_))
        rintro rfl
        exact hq.2 ha
      have hgenus : GenusLE q β := genusLE_of_genus_lt (not_le.1 fun h => hq.2 ⟨hq.1, h⟩)
      obtain ⟨W, hWo, hqW, hWN, hW⟩ := hgenus _ hN
      exact ⟨W, fun _ => ⟨hWo, hqW, hWN.trans inter_subset_left, fun a ha =>
        (hWN.trans inter_subset_right).trans (biInter_subset_of_mem ha), hW⟩⟩
    · exact ⟨∅, fun h => absurd h hq⟩
  choose U hU using hUq
  -- The selection by the covering theorem, and `V = U₀ + ΣUₙ`.
  obtain ⟨s, -, hsF, h1, h2⟩ := External.Menger1924.exists_countable_cover
    (isClosed_frontier (s := U₀)).isCompact hA U (fun q hq => ⟨(hU q hq).1, (hU q hq).2.1⟩)
    fun q hq => (hU q hq).2.2.2.1
  have hUs : ∀ q ∈ s, IsOpen (U q) := fun q hq => (hU q (hsF hq)).1
  refine ⟨U₀ ∪ ⋃ q ∈ s, U q, hU₀.union (isOpen_biUnion hUs), Or.inl hpU₀, union_subset
    ((subset_closure.trans hclZ).trans interior_subset)
    (iUnion₂_subset fun q hq => (hU q (hsF hq)).2.2.1.trans interior_subset),
    (encard_le_encard ?_).trans hAm⟩
  refine (transfiniteDerivedSet_frontier_union_biUnion_subset hU₀ hA hUs h1 h2 β).trans
    (union_subset subset_rfl (iUnion₂_subset fun q hq => ?_))
  rw [(hU q (hsF hq)).2.2.2.2]
  exact empty_subset A

/-- (`III:remark-type2`, p. 115) "Es sei noch erwähnt, dass man mit Hilfe derselben Methode zeigen
kann, dass in einem Punkt vom Typus `(α, n)` nicht nur die Menge aller Punkte von einem Geschlecht
`≧ α`, sondern sogar die Menge aller Punkte von einem Typus `≧ (α, 2)` einen Typus `≧ (1, n)`
besitzt." At a point `p` of type `(α, n)`, `α` isolated below `ω₁`, there are no arbitrarily small
open neighbourhoods whose frontiers contain fewer than `n` points that are of genus `> α` or of
type `(α, m)` with `m ≥ 2`. The paper gives no proof. -/
theorem theorem_III_remark_type2 (hX : IsCurve X) {α : Ordinal.{u}}
    (hiso : ∃ β : Ordinal.{u}, α = β + 1) (hα : α < ω₁) {p : X} {n : ℕ} (hp : HasType p α n) :
    ¬ ∀ U ∈ 𝓝 p, ∃ V, IsOpen V ∧ p ∈ V ∧ V ⊆ U ∧
      (frontier V ∩ {q : X | (α : WithTop Ordinal.{u}) < genus q ∨
        ∃ m : ℕ∞, 2 ≤ m ∧ HasType q α m}).encard < n := by
  sorry

end Menger1927
