module

public import Menger1927.PartIII.Defs
public import Menger1927.External.Cantor1883.Rank
public import Menger1927.External.Hurewicz1926.Fundamentalsatz
public import ContinuumTheory.Continuum.Condensed
public import ContinuumTheory.Order.GenusBounds
public import Menger1927.PartIII.GenusCurves

/-! # Part III (pp. 112-114): the genus of the points of a curve

The genus of a semiregular point is an ordinal of the first or second number class, the regular
points are those of genus `1`, and a point of isolated genus `α` has arbitrarily small
neighbourhoods whose boundaries have finite `(α - 1)`-th derived sets (p. 112). The types `(α, n)`
are `ℵ₁` in number and totally ordered (p. 112).

From Hurewicz's Fundamentalsatz (`External.Hurewicz1926.fundamentalsatz`), applied to the system of
open sets whose boundaries have empty `α`-th derived sets, Menger derives the Theorem of p. 113: for
every ordinal `α`, the points of genus `> α` form, if there are any, an `F_σ` that contains a
continuum through each of its points. Hence a single point of genus `> α` gives a condensed set of
them (pp. 113-114). The curves of genus `≦ α` are characterized by decompositions into finitely many
small closed neighbourhoods whose pairwise intersections have empty `α`-th derived sets (p. 114).

## Readings

* "The curve `K`" is a metric space `X` with `IsCurve X`. The package's `IsCurve` admits a
  one-point space, while Menger's curves are the one-dimensional continua (p. 97), which have more
  than one point; `Nontrivial X` is added where the claim needs it (`III:genus1`).
* "Genus `> α`" includes the points that are not semiregular, whose genus is `⊤`: these are among
  the points to which the system of p. 113 does not contract.
* A Teilkontinuum (Kontinuum) is a compact connected set with more than one point.
* On p. 114 the characterization is stated for "Kurven von einem Geschlecht `< α`" right after the
  definition of the curves of genus `≦ α`; it is read with `≦`. The literal reading is recorded as
  `GenusCurvesLiteral`, and `not_genusCurvesLiteral` states that it is false. The "Umgebungen" of
  the decomposition are read as closures of open sets; `not_genusCurves_open` refutes the reading
  with open sets.

## References

* K. Menger, *Zur allgemeinen Kurventheorie*, Fund. Math. 10 (1927), 96-115, pp. 112-114.
* K. Menger, *Bericht über die Dimensionstheorie*, Jahresbericht der Deutschen
  Mathematiker-Vereinigung 35 (1926), p. 129.
-/

@[expose] public section

open Set Topology Ordinal Cardinal

universe u

namespace Menger1927

variable {X : Type u} [MetricSpace X]

/-- (`III:genus-countable`, p. 112) "Das Geschlecht ist also eine für jeden halbregulären Punkt
bestimmte Ordinalzahl der ersten oder zweiten Zahlenklasse": the genus of a semiregular point of a
curve is an ordinal below `ω₁`.

As in the paper, this comes from Cantor's theorem (`III:cantor`): every countable frontier has an
empty derived set of some order below `ω₁`. The order depends on the neighbourhood, and the paper
does not say why one order below `ω₁` serves arbitrarily small neighbourhoods: it is the supremum of
the orders found for a countable basis of neighbourhoods (`genus_lt_omega_one_of_forall`). -/
theorem theorem_III_genus_countable (hX : IsCurve X) {p : X} (hp : IsSemiregularPoint p) :
    genus p < ((ω₁ : Ordinal.{u}) : WithTop Ordinal.{u}) := by
  have : CompactSpace X := hX.1
  refine genus_lt_omega_one_of_forall fun U hU => ?_
  obtain ⟨V, hVo, hpV, hVU, hVc⟩ := hp U hU
  obtain ⟨α, hα, h, -⟩ :=
    External.Cantor1883.exists_isLeast_iteratedDerivedSet_eq_empty isClosed_frontier hVc
  exact ⟨V, hVo, hpV, hVU, α, hα,
    (transfiniteDerivedSet_eq_iteratedDerivedSet isClosed_frontier α).trans h⟩

/-- (`III:genus1`, p. 112) "Die regulären Punkte sind die Punkte vom Geschlecht 1." In a curve
with more than one point, a point is regular exactly when its genus is `1`. (In the one-point
space, which the package's `IsCurve` admits, the point is regular of genus `0`.)

A frontier is compact, so its first derived set is empty exactly when it is finite; and the genus is
not `0`, since in a connected space only the empty set and the whole space are open with an empty
frontier. -/
theorem theorem_III_genus_one (hX : IsCurve X) [Nontrivial X] (p : X) :
    IsRegularPoint p ↔ genus p = 1 := by
  have : CompactSpace X := hX.1
  have : ConnectedSpace X := hX.2.1
  exact genus_eq_one_iff_isRegularPoint.symm

/-- (`III:isolated-genus`, p. 112) "Ist das Geschlecht `α` des Punktes `p` eine isolierte Zahl,
dann existieren beliebig kleine Umgebungen von `p`, deren Begrenzungen endliche `(α - 1)`-te
Ableitungen besitzen." For a point of genus `β + 1` of a curve, every neighbourhood contains an open
neighbourhood whose frontier has a finite `β`-th derived set.

The `β`-th derived set of a frontier is compact, and an infinite compact set has an accumulation
point, so it is finite when the `(β + 1)`-th derived set is empty. -/
theorem theorem_III_isolated_genus (hX : IsCurve X) {p : X} {β : Ordinal.{u}}
    (hp : genus p = ((β + 1 : Ordinal.{u}) : WithTop Ordinal.{u})) :
    ∀ U ∈ 𝓝 p, ∃ V, IsOpen V ∧ p ∈ V ∧ V ⊆ U ∧ (transfiniteDerivedSet (frontier V) β).Finite := by
  have : CompactSpace X := hX.1
  exact genusLE_add_one_iff.1 ((genus_le_coe_iff p (β + 1)).1 hp.le)

set_option linter.unusedVariables false in
/-- (`III:boundary-rank`, p. 112) "obwohl die Ordnung der ersten nicht-leeren Ableitung der
einzelnen Umgebungsbegrenzungen stets eine isolierte Zahl ist": the frontier of an open set of a
curve, when countable, has a least ordinal `α` with empty `α`-th derived set, below `ω₁`, and `α`
is not a limit ordinal (`III:cantor` for compact sets).

The scan has "der ersten nicht-leeren Ableitung"; the first nonempty derived set is the boundary
itself, of order `0`, so the clause is read as the first *empty* derived set, the one that
`III:cantor` concerns, and that Menger names in his *Bericht über die Dimensionstheorie* (1926),
p. 129: "die erste leere Ableitung einer kompakten Menge". The frontier is compact, so Cantor's
theorem applies in its form for compact sets (`III:cantor-compact`). -/
theorem theorem_III_boundary_rank (hX : IsCurve X) {U : Set X} (hU : IsOpen U)
    (hc : (frontier U).Countable) :
    ∃ α : Ordinal.{u}, α < ω₁ ∧ IsLeast {β | transfiniteDerivedSet (frontier U) β = ∅} α ∧
      ¬ Order.IsSuccLimit α := by
  have : CompactSpace X := hX.1
  simp only [transfiniteDerivedSet_eq_iteratedDerivedSet isClosed_frontier]
  exact External.Cantor1883.exists_isLeast_iteratedDerivedSet_eq_empty_of_isCompact
    isClosed_frontier.isCompact hc

/-- (`III:types`, p. 112) "Die halbregulären Punkte zerfallen also in `ℵ₁` Typen und je zwei
Punkte sind ihrem Typus nach mit einander vergleichbar": the types `(α, n)`, `α` isolated below
`ω₁` and `1 ≤ n ≤ ω`, are `ℵ₁` in number, and any two of them are comparable in the lexicographic
order. The type `(β + 1, n)` is given by the pair of `β < ω₁`, for which there are `ℵ₁` choices,
and of `1 ≤ n ≤ ω`, for which there are `ℵ₀`.

The footnote compares p. 129 of the *Bericht über die Dimensionstheorie* (1926), where Menger counts
"`ℵ₁` Typen von Punkten der Ordnung `ℵ₀`". A semiregular point of isolated genus has exactly one of
these types (`theorem_III_type_unique`). A point of limit genus has none: the paper only remarks
that a type could be defined for such points ("Man könnte auch für solche Punkte ein Typus
definieren"). -/
theorem theorem_III_types :
    #(typeSet.{u}) = ℵ₁ ∧ ∀ s ∈ typeSet.{u}, ∀ t ∈ typeSet.{u}, s ≤ t ∨ t ≤ s := by
  refine ⟨?_, fun s _ t _ => le_total s t⟩
  let f : Iio (ω₁ : Ordinal.{u}) × Ici (1 : ℕ∞) → Ordinal.{u} ×ₗ ℕ∞ :=
    fun p => toLex ((p.1 : Ordinal.{u}) + 1, (p.2 : ℕ∞))
  have hf : Function.Injective f := by
    rintro ⟨β, m⟩ ⟨γ, n⟩ h
    obtain ⟨h₁, h₂⟩ := Prod.ext_iff.1 (toLex.injective h)
    exact Prod.ext (Subtype.ext (Order.add_one_inj.1 h₁)) (Subtype.ext h₂)
  have hrange : typeSet.{u} = range f := by
    ext t
    constructor
    · rintro ⟨β, hβ, n, hn, rfl⟩
      exact ⟨(⟨β, (Order.lt_add_one_iff.2 le_rfl).trans hβ⟩, ⟨n, hn⟩), rfl⟩
    · rintro ⟨⟨β, n⟩, rfl⟩
      exact ⟨β, (isSuccLimit_omega 1).add_one_lt β.2, n, n.2, rfl⟩
  have hinf : Infinite (Ici (1 : ℕ∞)) :=
    Infinite.of_injective (fun n : ℕ => ⟨((n + 1 : ℕ) : ℕ∞), by simp⟩) fun m n h =>
      Nat.succ_injective (Nat.cast_injective (R := ℕ∞) (congrArg Subtype.val h))
  have h₁ : #(Iio (ω₁ : Ordinal.{u})) = ℵ₁ := by
    rw [cardinalMk_Iio, card_omega, lift_aleph, Ordinal.lift_one]
  have h₂ : #(Ici (1 : ℕ∞)) = ℵ₀ := mk_eq_aleph0 _
  rw [hrange, mk_range_eq _ hf, mk_prod, h₁, h₂, lift_aleph0, lift_aleph, Ordinal.lift_one]
  exact Cardinal.mul_eq_left (aleph0_le_aleph 1) (aleph0_le_aleph 1) aleph0_ne_zero

/-- (`III:type-order`, p. 112) "Wir setzen `(α, m) > (β, n)`, wenn entweder `α > β`, oder `α = β`
und `m > n` gilt": the order on `Ordinal ×ₗ ℕ∞` is this one. -/
theorem theorem_III_type_order (α β : Ordinal.{u}) (m n : ℕ∞) :
    toLex (β, n) < toLex (α, m) ↔ β < α ∨ (β = α ∧ n < m) :=
  Prod.Lex.toLex_lt_toLex

/-- (`III:type-unique`, p. 112) The semiregular points of isolated genus fall into the types: a
point of a curve of genus `β + 1` has exactly one type `(β + 1, n)`, and that type is one of the
paper's types (`β + 1 < ω₁` and `1 ≤ n`): `n = 0` would give genus at most `β`. -/
theorem theorem_III_type_unique (hX : IsCurve X) {p : X} {β : Ordinal.{u}}
    (hp : genus p = ((β + 1 : Ordinal.{u}) : WithTop Ordinal.{u})) :
    (∃! n : ℕ∞, HasType p (β + 1) n) ∧
      ∀ n : ℕ∞, HasType p (β + 1) n → toLex (β + 1, n) ∈ typeSet.{u} := by
  have : CompactSpace X := hX.1
  refine ⟨existsUnique_hasType hp, fun n hn => ⟨β, ?_, n, hn.one_le, rfl⟩⟩
  -- A point with a genus is semiregular, so its genus is below `ω₁`.
  have hs : IsSemiregularPoint p := by
    by_contra h
    exact WithTop.coe_ne_top (hp.symm.trans ((genus_eq_top_iff p).2 h))
  exact WithTop.coe_lt_coe.1 (hp ▸ theorem_III_genus_countable hX hs)

set_option linter.unusedVariables false in
/-- (`III:system`, p. 113) "Betrachten wir nun das System aller Umgebungen, deren Begrenzungen für
eine bestimmte Ordinalzahl `α` eine leere `α`-te Ableitung haben. Das System dieser Umgebungen
erfüllt die beiden Bedingungen des angeführten Satzes. Die Punkte, auf welche sich Umgebungen
dieses Systems nicht zusammenziehen, sind aber die Punkte von einem Geschlecht `> α`." In a curve,
the system of open sets whose frontiers have empty `α`-th derived sets is a nonempty system of open
sets that satisfies conditions 1) and 2) of the Fundamentalsatz, and the points to which it does
not contract are the points of genus `> α`.

The paper gives no argument. Condition 1) holds because the frontier of `U₁ ∪ U₂` lies in the union
of the two frontiers, and the `α`-th derived set of a union of two closed sets is the union of
theirs; condition 2) because a subset has smaller derived sets. The system contracts to `p` exactly
when `p` has genus at most `α`. -/
theorem theorem_III_system (hX : IsCurve X) (α : Ordinal.{u}) :
    (genusSystem X α).Nonempty ∧ (∀ U ∈ genusSystem X α, IsOpen U) ∧
      (∀ U₁ ∈ genusSystem X α, ∀ U₂ ∈ genusSystem X α, U₁ ∪ U₂ ∈ genusSystem X α) ∧
      (∀ U ∈ genusSystem X α, ∀ V : Set X, IsOpen V → frontier V ⊆ frontier U →
        V ∈ genusSystem X α) ∧
      {p : X | ¬ ContractsTo (genusSystem X α) p} =
        {p : X | (α : WithTop Ordinal.{u}) < genus p} := by
  refine ⟨⟨∅, isOpen_empty, by rw [frontier_empty, transfiniteDerivedSet_empty]⟩, fun U hU => hU.1,
    fun U₁ h₁ U₂ h₂ => ⟨h₁.1.union h₂.1, ?_⟩, fun U hU V hV hVU => ⟨hV, ?_⟩, ?_⟩
  · have hsub : frontier (U₁ ∪ U₂) ⊆ frontier U₁ ∪ frontier U₂ :=
      (frontier_union_subset U₁ U₂).trans
        (union_subset_union inter_subset_left inter_subset_right)
    refine subset_empty_iff.1 ((transfiniteDerivedSet_mono hsub α).trans ?_)
    rw [transfiniteDerivedSet_union isClosed_frontier isClosed_frontier, h₁.2, h₂.2, union_empty]
  · exact subset_empty_iff.1 ((transfiniteDerivedSet_mono hVU α).trans hU.2.subset)
  · ext p
    rw [mem_ofPred_eq, mem_ofPred_eq, coe_lt_genus_iff, not_iff_not]
    refine forall₂_congr fun W _ => ⟨?_, ?_⟩
    · rintro ⟨V, ⟨hVo, hV⟩, hpV, hVW⟩
      exact ⟨V, hVo, hpV, hVW, hV⟩
    · rintro ⟨V, hVo, hpV, hVW, hV⟩
      exact ⟨V, ⟨hVo, hV⟩, hpV, hVW⟩

/-- **Theorem** (`thm:III-genus`, p. 113) "Für jede Ordinalzahl `α` ist die Menge aller Punkte von
einem Geschlecht `> α` entweder leer oder ein `F_σ`, das zu jedem seiner Punkte ein ihn
enthaltendes Teilkontinuum enthält." In a curve, for every ordinal `α`, the set of points of genus
`> α` is empty, or an `F_σ` containing, for each of its points, a continuum with more than one point
that contains it. -/
theorem theorem_III_genus (hX : IsCurve X) (α : Ordinal.{u}) :
    {p : X | (α : WithTop Ordinal.{u}) < genus p} = ∅ ∨
      (IsFσ {p : X | (α : WithTop Ordinal.{u}) < genus p} ∧
        ∀ p ∈ {p : X | (α : WithTop Ordinal.{u}) < genus p},
          ∃ C ⊆ {p : X | (α : WithTop Ordinal.{u}) < genus p},
            p ∈ C ∧ IsCompact C ∧ IsConnected C ∧ C.Nontrivial) := by
  have : CompactSpace X := hX.1
  obtain ⟨hne, hopen, h₁, h₂, hset⟩ := theorem_III_system hX α
  -- The points to which the system does not contract are the points of genus `> α`.
  have hset' : External.Hurewicz1926.nonContractionSet (genusSystem X α) =
      {p : X | (α : WithTop Ordinal.{u}) < genus p} := hset
  rw [← hset']
  exact Or.inr (External.Hurewicz1926.fundamentalsatz (genusSystem X α) hopen hne h₁ h₂)

/-- (`III:condensed`, pp. 113-114) "Aus der Existenz eines einzigen Punktes von einem Geschlecht
`> α` folgt also die Existenz einer kondensierten Menge solcher Punkte." If a curve has a point of
genus `> α`, it has a nonempty set of points of genus `> α` every point of which is a condensation
point of the set. -/
theorem theorem_III_condensed (hX : IsCurve X) (α : Ordinal.{u})
    (h : ∃ p : X, (α : WithTop Ordinal.{u}) < genus p) :
    ∃ C ⊆ {p : X | (α : WithTop Ordinal.{u}) < genus p}, C.Nonempty ∧ IsCondensedSet C := by
  obtain ⟨p, hp⟩ := h
  rcases theorem_III_genus hX α with h0 | ⟨-, hC⟩
  · exact (eq_empty_iff_forall_notMem.1 h0 p hp).elim
  -- A continuum with more than one point is a condensed set.
  obtain ⟨C, hCsub, hpC, -, hCconn, hCnt⟩ := hC p hp
  exact ⟨C, hCsub, ⟨p, hpC⟩, hCconn.isPreconnected.isCondensedSet hCnt⟩

/-- (`III:genus-continuum`, p. 114) "Jeder Punkt von einem Geschlecht `> α` ist sogar in einem
Kontinuum enthalten, das nur aus Punkten von einem Geschlecht `> α` besteht." -/
theorem theorem_III_genus_continuum (hX : IsCurve X) (α : Ordinal.{u}) {p : X}
    (hp : (α : WithTop Ordinal.{u}) < genus p) :
    ∃ C ⊆ {q : X | (α : WithTop Ordinal.{u}) < genus q},
      p ∈ C ∧ IsCompact C ∧ IsConnected C ∧ C.Nontrivial := by
  rcases theorem_III_genus hX α with h0 | ⟨-, hC⟩
  · exact (eq_empty_iff_forall_notMem.1 h0 p hp).elim
  · exact hC p hp

/-- (`III:genus-curves`, p. 114) "Die Kurven von einem Geschlecht `≦ α` sind dadurch
charakterisiert, dass sie für jedes `ε > 0` Summe von endlich vielen Umgebungen `< ε` sind, die zu
je zweien Durchschnitte haben, deren `α`-te Ableitungen leer sind." A curve has genus at most `α`
exactly when, for every `ε > 0`, it is the union of the closures of finitely many open sets of
diameter `< ε`, any two of which have closures whose intersection has empty `α`-th derived set.

The scan reads "von einem Geschlecht `< α`", in the sentence after the definition of the curves of
genus `≦ α`; this statement reads `≦`, and `not_genusCurvesLiteral` states that the literal reading
is false. The "Umgebungen" are read as the closures of open sets (`HasGenusDecomposition`), as in
the characterization of the regular curves in *Kurven*, p. 300, which has "abgeschlossenen
Umgebungen `< ε`, die zu je zweien höchstens endliche Durchschnitte haben". With open sets, no curve
of more than one point has the property (`not_genusCurves_open`). -/
theorem theorem_III_genus_curves (hX : IsCurve X) (α : Ordinal.{u}) :
    IsCurveOfGenusLE X α ↔ HasGenusDecomposition X α := by
  have : CompactSpace X := hX.1
  refine ⟨fun h => hasGenusDecomposition_of_forall_genusLE fun x =>
    (genus_le_coe_iff x α).1 (h.2 x), fun h => ⟨hX, fun x =>
    (genus_le_coe_iff x α).2 (genusLE_of_hasGenusDecomposition h x)⟩⟩

/-- (`III:genus-curves-literal`, p. 114) The characterization of p. 114 as printed, with
"Geschlecht `< α`": a curve all of whose points have genus `< α` is one with the decompositions of
`HasGenusDecomposition X α`, and conversely. -/
def GenusCurvesLiteral : Prop :=
  ∀ (X : Type) [MetricSpace X], IsCurve X → ∀ α : Ordinal.{0},
    ((∀ x : X, genus x < (α : WithTop Ordinal.{0})) ↔ HasGenusDecomposition X α)

/-- (`III:genus-curves-literal`, p. 114) The printed "`< α`" is a misprint: the literal
characterization fails for `α = 1` on the unit interval (a regular curve, which has the
decompositions with finite pairwise intersections, but whose points have genus `1`), and for
`α = 2` on the harmonic fan (whose vertex has genus `2`). -/
theorem not_genusCurvesLiteral : ¬ GenusCurvesLiteral := by
  intro h
  obtain ⟨hX, hdec, hlt⟩ := unitInterval_genusCurvesLiteral_counterexample
  exact hlt ((h unitInterval hX 1).2 hdec 0)

/-- (`III:genus-curves-literal`, p. 114) With open sets for the "Umgebungen", which they are
elsewhere in the paper (on p. 99, `Ū_k(p) - U_{k+1}(p)` is called closed), the condition of p. 114
fails for every `α` and every curve of more than one point: when a connected space is the union of
finitely many open sets smaller than itself, two of them meet in a nonempty open set, and all
derived sets of that set contain it. -/
theorem not_genusCurves_open (hX : IsCurve X) [Nontrivial X] (α : Ordinal.{u}) :
    ¬ ∀ ε > 0, ∃ (m : ℕ) (U : Fin m → Set X), (∀ i, IsOpen (U i)) ∧
      (∀ i, Metric.diam (U i) < ε) ∧ (⋃ i, U i) = Set.univ ∧
      ∀ i j, i ≠ j → transfiniteDerivedSet (U i ∩ U j) α = ∅ := by
  intro h
  have : CompactSpace X := hX.1
  have : ConnectedSpace X := hX.2.1
  obtain ⟨x, y, hxy⟩ := exists_pair_ne X
  obtain ⟨m, U, hU, hdiam, hcov, hempty⟩ := h (dist x y) (dist_pos.2 hxy)
  obtain ⟨i, hi⟩ := mem_iUnion.1 (hcov ▸ mem_univ x : x ∈ ⋃ i, U i)
  -- `U i` meets no other of the sets, so it is the whole space.
  have hdisj : ∀ j, i ≠ j → U i ∩ U j = ∅ := fun j hij =>
    eq_empty_of_subset (subset_transfiniteDerivedSet_of_isOpen ((hU i).inter (hU j)) subset_rfl
      (fun _ _ => inferInstance) α) (hempty i j hij)
  have hcompl : (U i)ᶜ = ⋃ (j) (_ : i ≠ j), U j := by
    ext z
    refine ⟨fun hz => ?_, fun hz hzi => ?_⟩
    · obtain ⟨j, hj⟩ := mem_iUnion.1 (hcov ▸ mem_univ z : z ∈ ⋃ i, U i)
      exact mem_iUnion₂.2 ⟨j, fun hij => hz (hij ▸ hj), hj⟩
    · obtain ⟨j, hij, hj⟩ := mem_iUnion₂.1 hz
      exact eq_empty_iff_forall_notMem.1 (hdisj j hij) z ⟨hzi, hj⟩
  have hclopen : IsClopen (U i) :=
    ⟨isOpen_compl_iff.1 (hcompl ▸ isOpen_iUnion fun j => isOpen_iUnion fun _ => hU j), hU i⟩
  have huniv : U i = Set.univ := hclopen.eq_univ ⟨x, hi⟩
  refine absurd (hdiam i) (not_lt.2 ?_)
  rw [huniv]
  exact Metric.dist_le_diam_of_mem isCompact_univ.isBounded (mem_univ x) (mem_univ y)

end Menger1927
