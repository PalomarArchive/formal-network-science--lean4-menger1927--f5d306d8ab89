module

public import Mathlib.Topology.MetricSpace.HausdorffDistance
public import Mathlib.Topology.MetricSpace.Thickening
public import Mathlib.Data.Set.Countable

/-! # Menger 1924: a covering theorem (Überdeckungssatz)

K. Menger, *Einige Überdeckungssätze der Punktmengenlehre*, Sitzungsberichte der Akademie der
Wissenschaften in Wien 133 (1924), p. 423; also *Über die Dimension von Punktmengen II*,
Monatshefte für Mathematik und Physik 34 (1924), p. 142, and *Grundzüge einer Theorie der Kurven*,
Math. Ann. 95 (1925), p. 288. Menger 1927 uses it on p. 114 (footnote 3), "einem vielfach
verwendbaren Überdeckungssatz zufolge": to each point `q` of `B(U) - A`, where `B(U)` is the
boundary of an open set of a curve and `A` a finite subset, a neighbourhood `U(q)` is assigned, and
countably many `U(q)` are selected, `U₁, U₂, …`, such that

1) `B(U) - A ⊆ ⋃ Uₙ`, and
2) every neighbourhood of `A` contains almost all `Uₙ`.

## The source

Satz I a (p. 423) says that a union of countably many compact sets has the property `E`: when to
each of its points a sequence of open sets contracting to that point is assigned, countably many of
these open sets cover the union, with diameters that tend to `0` when there are infinitely many.
Its proof covers each of the compact sets by finitely many of the open sets (Borel's theorem) and
puts the finite systems in one sequence. `B(U) - A` is such a union.

The conclusion of Satz I a is 1) and "the diameters tend to `0`". Condition 2) is not part of it,
and does not follow from it: infinitely many small sets can accumulate at a point of `B(U) - A`.
The proof of Satz I a gives 2) when the compact sets are the parts of `F - A` between two distances
from `A`, and the `U(q)` are small compared with the distance from `q` to `A`.

## Readings

* The form stated is the one the paper uses: `B(U)` is a compact set `F` (a closed subset of a
  compact curve), `A` is finite, and the selected sets are those of a countable set `s ⊆ F - A` of
  points; "almost all" means all but finitely many, so a finite selection is allowed (and needed
  when `A = ∅`, where the empty set is a neighbourhood of `A`).
* Condition 2) can fail for arbitrary `U(q)`: for `F = [0, 1]`, `A = {0}` and
  `U(q) = (q/2, 2q) ∪ (9/10, 1]`, infinitely many `U(q)` are needed to cover `F - A`, and each
  contains the point `1`. The paper chooses the `U(q)` among arbitrarily small neighbourhoods of
  `q`, so it may take them small near `A`. The smallness assumed here is that `U(q)` lies within the
  distance from `q` to each point of `A`: `U(q) ⊆ ball q (dist q a)` for every `a ∈ A`, which for
  nonempty `A` says `U(q) ⊆ ball q (infDist q A)` and for empty `A` says nothing.
-/

@[expose] public section

open Set Metric

namespace External.Menger1924

/-- (`III:covering`, p. 114, footnote 3) In a metric space, let `F` be compact and `A` finite, and
assign to each point `q` of `F - A` an open set `U q` containing `q` and contained, for each
`a ∈ A`, in the ball about `q` of radius `dist q a`. Then there is a countable set `s ⊆ F - A`
such that 1) the sets `U q`, `q ∈ s`, cover `F - A`, and 2) every open set containing `A` contains
`U q` for all but finitely many `q ∈ s`.

The proof is that of Satz I a of the source (p. 423): `F - A` is the union of the compact sets of
its points whose distance from `A` lies between `1 / (k + 1)` and `1 / k`, finitely many `U q` cover
each of them by Borel's theorem, and `s` collects these finite systems. An open set containing `A`
contains the points at distance less than some `δ > 0` from `A`, hence every `U q` with
`2 dist(q, A) ≤ δ`, which leaves out finitely many of the systems. -/
theorem exists_countable_cover {X : Type*} [MetricSpace X] {F A : Set X} (hF : IsCompact F)
    (hA : A.Finite) (U : X → Set X) (hU : ∀ q ∈ F \ A, IsOpen (U q) ∧ q ∈ U q)
    (hsmall : ∀ q ∈ F \ A, ∀ a ∈ A, U q ⊆ Metric.ball q (dist q a)) :
    ∃ s : Set X, s.Countable ∧ s ⊆ F \ A ∧ F \ A ⊆ ⋃ q ∈ s, U q ∧
      ∀ W : Set X, IsOpen W → A ⊆ W → {q ∈ s | ¬ U q ⊆ W}.Finite := by
  rcases A.eq_empty_or_nonempty with rfl | hne
  · obtain ⟨t, htF, ht⟩ := hF.elim_nhds_subcover U
      fun q hq => (hU q ⟨hq, notMem_empty q⟩).1.mem_nhds (hU q ⟨hq, notMem_empty q⟩).2
    exact ⟨t, t.countable_toSet, fun q hq => ⟨htF q hq, notMem_empty q⟩,
      sdiff_subset.trans ht, fun W _ _ => t.finite_toSet.subset fun q hq => hq.1⟩
  have hpos : ∀ q ∈ F \ A, 0 < infDist q A := fun q hq =>
    (hA.isClosed.notMem_iff_infDist_pos hne).1 hq.2
  let K : ℕ → Set X := fun k => {q ∈ F | 1 ≤ (k + 1) * infDist q A ∧ k * infDist q A ≤ 1}
  have hK : ∀ k, IsCompact (K k) := fun k =>
    hF.of_isClosed_subset (hF.isClosed.inter ((isClosed_le continuous_const
      (continuous_const.mul (continuous_infDist_pt A))).inter (isClosed_le
      (continuous_const.mul (continuous_infDist_pt A)) continuous_const))) fun q hq => hq.1
  have hKA : ∀ k, K k ⊆ F \ A := fun k q hq => ⟨hq.1, fun hqA => by
    have h := hq.2.1
    rw [infDist_zero_of_mem hqA, mul_zero] at h
    exact absurd h (by norm_num)⟩
  have hcov : ∀ q ∈ F \ A, ∃ k, q ∈ K k := fun q hq => by
    have h := hpos q hq
    refine ⟨⌊1 / infDist q A⌋₊, hq.1, ?_, ?_⟩
    · exact ((div_lt_iff₀ h).1 (Nat.lt_floor_add_one (1 / infDist q A))).le
    · exact (le_div_iff₀ h).1 (Nat.floor_le (by positivity))
  choose t htK ht using fun k => (hK k).elim_nhds_subcover U
    fun q hq => (hU q (hKA k hq)).1.mem_nhds (hU q (hKA k hq)).2
  refine ⟨⋃ k, (t k : Set X), countable_iUnion fun k => (t k).countable_toSet,
    iUnion_subset fun k q hq => hKA k (htK k q hq), fun q hq => ?_, fun W hW hAW => ?_⟩
  · obtain ⟨k, hk⟩ := hcov q hq
    obtain ⟨q', hq', h⟩ := mem_iUnion₂.1 (ht k hk)
    exact mem_iUnion₂.2 ⟨q', mem_iUnion.2 ⟨k, hq'⟩, h⟩
  · obtain ⟨δ, hδ, hδW⟩ := hA.isCompact.exists_thickening_subset_open hW hAW
    obtain ⟨N, hN⟩ := exists_nat_gt (2 / δ)
    refine ((finite_lt_nat N).biUnion fun k _ => (t k).finite_toSet).subset ?_
    rintro q ⟨hq, hqW⟩
    obtain ⟨k, hk⟩ := mem_iUnion.1 hq
    refine mem_biUnion (x := k) ?_ hk
    obtain ⟨x, hxU, hxW⟩ := not_subset.1 hqW
    obtain ⟨a, haA, ha⟩ := hA.isCompact.exists_infDist_eq_dist hne q
    have hxq := mem_ball.1 (hsmall q (hKA k (htK k q hk)) a haA hxU)
    have hxa : δ ≤ dist x a := by
      by_contra hlt
      exact hxW (hδW (mem_thickening_iff.2 ⟨a, haA, not_le.1 hlt⟩))
    have h2 : δ < 2 * infDist q A := by
      rw [ha, two_mul]
      exact hxa.trans_lt ((dist_triangle x q a).trans_lt (by linarith))
    have hk1 : (k : ℝ) * infDist q A ≤ 1 := (htK k q hk).2.2
    have hkN : (k : ℝ) < N := by
      refine lt_of_le_of_lt ?_ hN
      rw [le_div_iff₀ hδ]
      nlinarith [(Nat.cast_nonneg k : (0 : ℝ) ≤ k)]
    exact_mod_cast hkN

end External.Menger1924
