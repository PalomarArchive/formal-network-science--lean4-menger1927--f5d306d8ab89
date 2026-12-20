module

public import Mathlib.Analysis.Complex.Circle
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Data.Set.Card
public import Mathlib.Order.ConditionallyCompleteLattice.WithTop
public import Mathlib.SetTheory.Cardinal.Aleph
public import Mathlib.Topology.CantorBendixson
public import Mathlib.Topology.Connected.PathConnected
public import Mathlib.Topology.Connected.TotallyDisconnected
public import Mathlib.Topology.InductiveDimension.Functions
public import Mathlib.Topology.MetricSpace.Bounded
public import Mathlib.Topology.UnitInterval

/-! # Menger 1927: the statements of record

Karl Menger, *Zur allgemeinen Kurventheorie*, Fundamenta Mathematicae 10 (1927), 96-115,
<https://doi.org/10.4064/fm-10-1-96-115>.

The paper's main results, with `sorry` proofs, in Mathlib's vocabulary, in the namespace
`Menger1927Challenge` (formalize-math-paper, Phase 3). This module imports only Lean and Mathlib:
Palomar accepts nothing else in a Challenge but Tau Ceti and CSLib, which mark the entry as having
qualified statement dependencies. The notions of continuum theory that the statements use are
defined below, between the markers of the shared definitions, in the namespace `Menger1927.Spec`;
the paper's sponge and carpet are defined there too, in the namespace `Menger1927`. The statements
name both by their full names.

## Conventions

* Spaces are metric spaces (Mathlib's `MetricSpace`), and a subset of a space is a space with the
  subspace topology. `ℝ³` is `EuclideanSpace ℝ (Fin 3)`, and the plane `EuclideanSpace ℝ (Fin 2)`.
* A neighbourhood (Umgebung) of a point is an open set containing it, and its boundary (Begrenzung)
  is its frontier. "The point has arbitrarily small neighbourhoods with a property" means that
  every neighbourhood of the point (every member of `𝓝 x`) contains an open neighbourhood of the
  point with that property.
* The order of a point (pp. 96-97). `x` is of order at most `n` (`OrderLE x n`) when it has
  arbitrarily small neighbourhoods whose boundaries have at most `n` points, and of order `n`
  (`HasOrder x n`) when `n` is the least such number. It is regular (`IsRegularPoint x`) when it
  has arbitrarily small neighbourhoods with finite boundaries, and of order `ω`
  (`HasOrderOmega x`) when it is regular and of order at most no natural number. For `n ∈ ℕ∞`,
  with `ω` as `⊤`, `OrderLEENat x n` and `HasOrderENat x n` are `OrderLE x n` and `HasOrder x n`
  for finite `n`, and for `n = ω` say that `x` is regular, or of order `ω`. A branch point
  (`IsBranchPoint x`) is a point that is not of order at most `2`.
* A curve (`IsCurve X`, pp. 96-97) is a compact connected space in which every point has arbitrarily
  small neighbourhoods with totally disconnected boundaries. The definition admits the one-point
  space. Menger's curves are the one-dimensional continua, which have more than one point, and
  the statements that need it ask `Nontrivial X`; `intro_one_dim` ties the definition to Mathlib's
  small inductive dimension. A regular curve (`IsRegularCurve X`) is a curve all of whose points
  are regular.
* An arc from `a` to `b` (`IsArc A a b`) is the image of a topological embedding of `[0, 1]`: a
  Mathlib `Path a b` that is an embedding. A topological `n`-leg (`n`-Bein) with vertex `p`
  (`IsLeg p L` with `L : Fin n → Set X`, p. 98) is a family of `n` arcs, each ending in `p`, any
  two of which meet only in `p`; with `L : ℕ → Set X`, a sequence of such arcs.
* A set `E` separates `A` and `B` in `M` (`SeparatesIn M E A B`) when `M \ E` is the union of two
  sets, each closed in `M \ E` and disjoint from the other, one containing `A \ E` and the other
  `B \ E`. `M` is `n`-point connected between `A` and `B` (`IsNPointConnected M A B n`, p. 100) when
  `A` and `B` are disjoint subsets of `M`, each closed in `M`, and no subset of `M` with fewer than
  `n` points separates them in `M`.
* An ordinary one-dimensional space (`IsOrdinaryCurve K`, p. 101) is the union of finitely many
  arcs, any two of which meet at most in end points common to both: a finite graph realized by
  arcs.
* A topological image of a space `Y` in a set `K` (a subset of `K` homeomorphic to `Y`) is a
  topological embedding of `Y` into `K` (`IsEmbedding`). The spaces `Y` that are embedded range
  over the metric spaces of `Type`, which contains a homeomorphic copy of every separable metric
  space. A set that is "stetig durchlaufbar" is a continuous image of `[0, 1]` (`IsIntervalImage`,
  with Mathlib's `unitInterval`). "Eindimensional" is small inductive dimension `1` (Mathlib's
  `smallInductiveDimension`).
* A tree curve (Baumkurve, `IsTreeCurve X`, p. 108) is a regular curve that contains no
  topological circle, that is, no topological embedding of Mathlib's `Circle`
  (`ContainsCircle X`). A tree curve of order `n` is one all of whose points are of order at most
  `n` (`OrderLEENat`); since every point of a tree curve is regular, the tree curves of order `ω`
  are all the tree curves.
* The sponge (p. 106). The unit cube `[0, 1]³` is divided into `27` closed cubes of side `1/3`; the
  `7` of them that are disjoint from the edges of the cube are removed, and the construction is
  repeated in each of the `20` others, and so on. In the definitions, the cubes of the `n`-th
  ternary subdivision of `[0, 1]^d` are named by their addresses `w : Fin n → Fin d → Fin 3`
  (`ternaryCube w`, of side `3⁻ⁿ`), the cubes kept at the `n`-th step (`spongeCubes n`) are those
  whose digits `w k ∈ {0, 1, 2}³` all have at most one coordinate equal to `1` (`spongeDigits`),
  their union is Menger's `I_n` (`spongeStep n`), and the sponge (`mengerSponge`) is the
  intersection of the sets `I_n`, `n ≥ 1`.
* Sierpiński's carpet (p. 106). The same construction in the unit square, which removes at each
  step the innermost of the nine subsquares, of digits `(1, 1)`, without its boundary
  (`carpetDigits`, `carpetSquares n`, `carpetStep n`, `sierpinskiCarpet`).
* Derived sets, genus and type (pp. 111-112). Ordinals are Mathlib's `Ordinal`, and `ω₁` is the
  first uncountable ordinal. The `α`-th derived set of a set `M` (`transfiniteDerivedSet M α`) is
  `M` for `α = 0`, the set of accumulation points of the previous one at a successor, and the
  intersection of the previous ones at a limit; Menger counts from the first derived set, and the
  two conventions agree on the closed sets that the paper derives. A point has genus at most `α`
  (`GenusLE x α`) when it has arbitrarily small neighbourhoods whose boundaries have empty `α`-th
  derived sets; its genus (`genus x`, in `WithTop Ordinal`) is the least such `α`, and `⊤` when
  there is none. Menger defines the genus for the semiregular points only, those with arbitrarily
  small neighbourhoods with countable boundaries; "the points of genus `> α`" here include the
  points of genus `⊤`. A point of genus `α = β + 1` is of type `(α, n)` (`HasType x α n`) when `n`
  is the least number such that the point has arbitrarily small neighbourhoods whose boundaries
  have `β`-th derived sets of at most `n` points, and `n = ⊤` (Menger's `ω`) when there is none.
* A continuum (Kontinuum, Teilkontinuum) is a compact connected set with more than one point. An
  `F_σ` set (`IsFσ`) is a countable union of closed sets.

## The statements

Introduction (p. 97).

* `intro_one_dim`: a compact connected metric space with more than one point has small inductive
  dimension `1` if and only if it is a curve: the one-dimensional continua are the curves. This
  ties `IsCurve` to Mathlib's notion of dimension.

Part I (pp. 97-105).

* `theorem_I_leg` (the Theorem, p. 98, first sentence): a regular curve contains, at every point
  `p` of order `n`, a topological `n`-leg with vertex `p`: `n` arcs ending in `p` and otherwise
  disjoint.
* `theorem_I_omega` (p. 98, second sentence): a regular curve contains, at every point `p` of order
  `ω`, a sequence of arcs ending in `p` and otherwise disjoint, whose diameters tend to `0`.
* `theorem_I_order` (p. 98, third sentence): the order of a point `p` of a regular curve is the
  largest `n` such that the curve contains an `n`-leg with vertex `p`. It is stated for every
  natural number `m`: the curve contains an `m`-leg with vertex `p` if and only if `p` is of order
  at most no number below `m`. For a point of order `n`, this holds exactly when `m ≤ n`; for a
  point of order `ω`, for every `m`.
* `satz_beta` (Satz β, p. 100): a compact space all of whose points are regular (a regular
  one-dimensional space, p. 99) that is `n`-point connected between two finite sets `P` and `Q`
  contains `n` pairwise disjoint arcs, each joining a point of `P` and a point of `Q`.
* `satz_delta` (Satz δ, p. 101): an ordinary one-dimensional space `K` that is `n`-point connected
  between two finite sets `P` and `Q` contains `n` pairwise disjoint arcs, each joining a point of
  `P` and a point of `Q`. It is Satz β for finite graphs, in the form known today as Menger's
  theorem.

Part II (pp. 105-111).

* `mengerSponge_universal` (p. 106): the sponge is a curve and a continuous image of `[0, 1]`, and
  every compact metric space of dimension `1` has a topological embedding into it.
* `ncard_spongeCubes` (p. 106): the `n`-th step of the construction of the sponge has `20ⁿ` cubes.
  This ties the definition of the sponge to the construction that the paper describes.
* `theorem_II_carpet` (pp. 106-107): every subset of the plane without interior points has a
  topological embedding into Sierpiński's carpet.
* `theorem_II_trees_universal` (p. 108): for every `n ∈ ℕ ∪ {ω}` there is a tree curve of order
  `n` in the plane into which every tree curve of order `n` has a topological embedding (for
  `n = ω`, every tree curve).
* `theorem_II_trees_iff` (p. 108, with p. 111): for `n ≥ 2`, a tree curve `Y` contains a
  topological image of every tree curve of order `n` (for `n = ω`, of every tree curve) if and only
  if it has a subset `B'` that is a tree curve, whose branch points are all of order `n` in `B'`,
  and whose points of order `n` are dense in `B'`. For `n = 2` the condition says that `B'` is an
  arc. The paper prints the condition without the clause on the branch points: that `B'` is a tree
  curve in which the points of order `n` are dense. That condition is not sufficient for `n ≥ 4`.
  The clause comes from Menger's derivation on p. 111: a universal tree curve of order `n`
  contains a copy of his tree `B_n`, whose branch points are all of order `n` and dense.
  For `n = 1` the statement fails (the tree curves of order at most `1` are the points), and the
  paper's `n` are those of its trees `B_n`, `n ≥ 3`.

Part III (pp. 111-115).

* `theorem_III_genus_one` (p. 112): in a curve with more than one point, the regular points are
  the points of genus `1`.
* `theorem_III_genus` (the Theorem of p. 113): in a curve, for every ordinal `α`, the set of the
  points of genus `> α` is either empty or an `F_σ` that contains, for each of its points, a
  continuum through that point made of points of genus `> α`.
* `theorem_III_type` (the Theorem of p. 114): let `α` be an isolated ordinal below `ω₁`, and `p` a
  point of type `(α, n)`, `n` finite, of a curve. Then `p` is of type `≥ (1, n)` for the set `G` of
  the points of genus `≥ α`, which the paper spells out on p. 114 by its negation: `p` does not
  have arbitrarily small neighbourhoods whose boundaries contain fewer than `n` points of `G`.
-/

@[expose] public section

open Set Topology

-- BEGIN SHARED DEFINITIONS
namespace Menger1927.Spec

universe u

/-! ### Arcs, separation and the order of a point -/

/-- `A` is an arc from `a` to `b`: the image of a topological embedding `γ` of the unit interval
with `γ 0 = a` and `γ 1 = b`. -/
def IsArc {X : Type*} [TopologicalSpace X] (A : Set X) (a b : X) : Prop :=
  ∃ γ : Path a b, IsEmbedding γ ∧ range γ = A

/-- A leg with vertex `p` (Menger's topological `n`-Bein when `ι = Fin n`): arcs `L i`, each ending
in `p`, any two of which meet only in `p`. -/
def IsLeg {X : Type*} [TopologicalSpace X] {ι : Type*} (p : X) (L : ι → Set X) : Prop :=
  (∀ i, ∃ q, IsArc (L i) q p) ∧ Pairwise fun i j => L i ∩ L j = {p}

/-- The set `E` separates `A` and `B` in `M`: `M \ E` is the union of two sets `M₁` and `M₂`, each
closed in `M \ E` and disjoint from the other, with `A \ E ⊆ M₁` and `B \ E ⊆ M₂`. -/
def SeparatesIn {X : Type*} [TopologicalSpace X] (M E A B : Set X) : Prop :=
  ∃ M₁ M₂ : Set X, M₁ ∪ M₂ = M \ E ∧ Disjoint (closure M₁) M₂ ∧ Disjoint M₁ (closure M₂) ∧
    A \ E ⊆ M₁ ∧ B \ E ⊆ M₂

/-- `M` is `n`-point connected between `A` and `B` (`n`-punktig zusammenhängend): `A` and `B` are
disjoint subsets of `M`, each closed in `M`, and no subset of `M` with fewer than `n` points
separates them in `M`. -/
def IsNPointConnected {X : Type*} [TopologicalSpace X] (M A B : Set X) (n : ℕ) : Prop :=
  A ⊆ M ∧ B ⊆ M ∧ Disjoint A B ∧ closure A ∩ M ⊆ A ∧ closure B ∩ M ⊆ B ∧
    ∀ E : Finset X, ↑E ⊆ M → E.card < n → ¬ SeparatesIn M E A B

/-- `x` is of order at most `n`: every neighbourhood of `x` contains an open neighbourhood of `x`
whose frontier has at most `n` points. -/
def OrderLE {X : Type*} [TopologicalSpace X] (x : X) (n : ℕ) : Prop :=
  ∀ U ∈ 𝓝 x, ∃ V, IsOpen V ∧ x ∈ V ∧ V ⊆ U ∧ (frontier V).encard ≤ n

/-- `x` is of order `n`: of order at most `n` and of order at most no smaller number. -/
def HasOrder {X : Type*} [TopologicalSpace X] (x : X) (n : ℕ) : Prop :=
  OrderLE x n ∧ ∀ m < n, ¬ OrderLE x m

/-- `x` is regular: every neighbourhood of `x` contains an open neighbourhood of `x` with finite
frontier. -/
def IsRegularPoint {X : Type*} [TopologicalSpace X] (x : X) : Prop :=
  ∀ U ∈ 𝓝 x, ∃ V, IsOpen V ∧ x ∈ V ∧ V ⊆ U ∧ (frontier V).Finite

/-- `x` is of increasing order (order `ω`): regular, and of order at most no natural number. -/
def HasOrderOmega {X : Type*} [TopologicalSpace X] (x : X) : Prop :=
  IsRegularPoint x ∧ ∀ n : ℕ, ¬ OrderLE x n

/-- `x` is a branch point (Verzweigungspunkt): a point that is not of order at most `2`. -/
def IsBranchPoint {X : Type*} [TopologicalSpace X] (x : X) : Prop :=
  ¬ OrderLE x 2

/-- `x` is of order at most `n`, for `n ∈ ℕ ∪ {ω}` with `ω` as `⊤`: `OrderLE x n` for finite `n`,
and for `n = ω` that `x` is regular (a regular point is of finite order or of order `ω`). -/
def OrderLEENat {X : Type u} [TopologicalSpace X] (x : X) (n : ℕ∞) : Prop :=
  (n = ⊤ → IsRegularPoint x) ∧ ∀ m : ℕ, (m : ℕ∞) = n → OrderLE x m

/-- `x` is of order `n`, for `n ∈ ℕ ∪ {ω}` with `ω` as `⊤`: `HasOrder x n` for finite `n`, and
`HasOrderOmega x` for `n = ω`. -/
def HasOrderENat {X : Type u} [TopologicalSpace X] (x : X) (n : ℕ∞) : Prop :=
  (n = ⊤ → HasOrderOmega x) ∧ ∀ m : ℕ, (m : ℕ∞) = n → HasOrder x m

/-! ### Curves -/

/-- A curve: a compact connected space in which every neighbourhood of every point contains an open
neighbourhood of that point whose frontier is totally disconnected. The one-point space is a curve
in this sense; Menger's curves, the `1`-dimensional continua, have more than one point, and the
statements that need it say so. -/
def IsCurve (X : Type*) [TopologicalSpace X] : Prop :=
  CompactSpace X ∧ ConnectedSpace X ∧
    ∀ x : X, ∀ U ∈ 𝓝 x, ∃ V, IsOpen V ∧ x ∈ V ∧ V ⊆ U ∧ IsTotallyDisconnected (frontier V)

/-- A regular curve: a curve all of whose points are regular. -/
def IsRegularCurve (X : Type*) [TopologicalSpace X] : Prop :=
  IsCurve X ∧ ∀ x : X, IsRegularPoint x

/-- `K` is an ordinary one-dimensional space: the union of finitely many arcs `A i` from `a i` to
`b i`, any two of which meet at most in end points common to both. -/
def IsOrdinaryCurve {X : Type*} [TopologicalSpace X] (K : Set X) : Prop :=
  ∃ (m : ℕ) (A : Fin m → Set X) (a b : Fin m → X), (∀ i, IsArc (A i) (a i) (b i)) ∧
    K = ⋃ i, A i ∧ ∀ i j, i ≠ j → A i ∩ A j ⊆ ({a i, b i} : Set X) ∩ {a j, b j}

/-- `X` contains a topological circle (*einen topologischen Kreis als Teil*): a subset
homeomorphic to a circle, given as a topological embedding of Mathlib's `Circle`, the unit circle
of `ℂ`. -/
def ContainsCircle (X : Type*) [TopologicalSpace X] : Prop :=
  ∃ f : Circle → X, IsEmbedding f

/-- A tree curve (Menger's *Baumkurve*, pp. 98 and 108, a dendrite in present terms): a regular
curve that contains no topological circle. -/
def IsTreeCurve (X : Type*) [TopologicalSpace X] : Prop :=
  IsRegularCurve X ∧ ¬ ContainsCircle X

/-- `X` is a continuous image of the unit interval (*stetig durchlaufbar*, "continuously
traversable"). -/
def IsIntervalImage (X : Type*) [TopologicalSpace X] : Prop :=
  ∃ f : unitInterval → X, Continuous f ∧ Function.Surjective f

/-! ### `F_σ` sets, derived sets, genus and type (pp. 111-113) -/

/-- An `F_σ` set: a countable union of closed sets. -/
def IsFσ {X : Type*} [TopologicalSpace X] (s : Set X) : Prop :=
  ∃ T : Set (Set X), (∀ t ∈ T, IsClosed t) ∧ T.Countable ∧ s = ⋃₀ T

/-- (p. 111) The `α`-th derived set `M^α` of a set `M`: `M^0 = M`, `M^(β + 1)` is the derived set
of `M^β` (the set of its accumulation points), and for a limit ordinal `γ`, `M^γ` is the
intersection of the sets `M^β`, `β < γ`. Menger starts from `M¹`, the first derived set; for a
closed set `M` the sets `M^α`, `α ≥ 0`, decrease, so the limit stages do not depend on whether
`M^0` takes part in the intersection, and every set that the paper derives is closed. -/
noncomputable def transfiniteDerivedSet {X : Type u} [TopologicalSpace X] (M : Set X)
    (α : Ordinal.{u}) : Set X :=
  Ordinal.limitRecOn (motive := fun _ => Set X) α M (fun _ s => derivedSet s)
    (fun γ _ f => ⋂ (β : Ordinal.{u}) (h : β < γ), f β h)

/-- (pp. 111-112) `x` has genus at most `α` (Geschlecht `≦ α`): every neighbourhood of `x`
contains an open neighbourhood of `x` whose frontier has empty `α`-th derived set. -/
def GenusLE {X : Type u} [TopologicalSpace X] (x : X) (α : Ordinal.{u}) : Prop :=
  ∀ U ∈ 𝓝 x, ∃ V, IsOpen V ∧ x ∈ V ∧ V ⊆ U ∧ transfiniteDerivedSet (frontier V) α = ∅

/-- (p. 112) The genus of `x` (Geschlecht): the least ordinal `α` such that `x` has genus at most
`α`, and `⊤` when there is none. -/
noncomputable def genus {X : Type u} [TopologicalSpace X] (x : X) : WithTop Ordinal.{u} :=
  ⨅ (α : Ordinal.{u}) (_ : GenusLE x α), (α : WithTop Ordinal.{u})

/-- `x` has arbitrarily small open neighbourhoods whose frontiers have `β`-th derived sets of at
most `n` points. For `β + 1` the genus of `x`, Menger's type `(β + 1, n)` asks for the least such
`n`. -/
def DerivedFrontierLE {X : Type u} [TopologicalSpace X] (x : X) (β : Ordinal.{u}) (n : ℕ) :
    Prop :=
  ∀ U ∈ 𝓝 x, ∃ V, IsOpen V ∧ x ∈ V ∧ V ⊆ U ∧ (transfiniteDerivedSet (frontier V) β).encard ≤ n

/-- (p. 112) `x` is of type `(α, n)` (Typus): the genus of `x` is the isolated ordinal
`α = β + 1`, and `n` is the least natural number such that `x` has arbitrarily small open
neighbourhoods whose frontiers have `β`-th derived sets of at most `n` points, or `n = ⊤` (Menger's
`ω`) when there is no such number. Both cases are the single condition that, for every natural
number `m`, such neighbourhoods with at most `m` points exist exactly when `n ≤ m`. -/
def HasType {X : Type u} [TopologicalSpace X] (x : X) (α : Ordinal.{u}) (n : ℕ∞) : Prop :=
  genus x = α ∧ ∃ β : Ordinal.{u}, α = β + 1 ∧ ∀ m : ℕ, (DerivedFrontierLE x β m ↔ n ≤ m)

end Menger1927.Spec

namespace Menger1927

/-! ### The ternary subdivision of the unit cube (pp. 106-107) -/

/-- The coordinate `i` of the lower corner of the cube with address `w` in the `n`-th ternary
subdivision of the unit cube of `ℝ^d`: `∑_{k < n} w k i / 3^(k+1)`. -/
noncomputable def ternaryCorner {d n : ℕ} (w : Fin n → Fin d → Fin 3) (i : Fin d) : ℝ :=
  ∑ k : Fin n, ((w k i : ℕ) : ℝ) / 3 ^ ((k : ℕ) + 1)

/-- The closed cube of side `3⁻ⁿ` with address `w` in the `n`-th ternary subdivision of the unit
cube `[0, 1]^d`: the product of the intervals `[c i, c i + 3⁻ⁿ]`, `c = ternaryCorner w`. The entry
`w k ∈ {0, 1, 2}^d` of the address chooses one of the `3^d` subcubes of side `3^-(k+1)` of the cube
of the address `w 0, …, w (k - 1)`; the empty address gives the unit cube. -/
def ternaryCube {d n : ℕ} (w : Fin n → Fin d → Fin 3) : Set (EuclideanSpace ℝ (Fin d)) :=
  {x | ∀ i, ternaryCorner w i ≤ x i ∧ x i ≤ ternaryCorner w i + (3 ^ n : ℝ)⁻¹}

/-! ### The sponge (p. 106) -/

/-- The digits of the subcubes kept at each step of the construction of p. 106: the triples
`d ∈ {0, 1, 2}³` with at most one coordinate equal to `1`. The subcube `ternaryCube ![d]` of the
unit cube meets an edge of the unit cube exactly when at most one coordinate of `d` is `1`
(`spongeDigits_iff` in `Menger1927.PartII.Sponge`): the subcubes removed, Menger's seven inner
cubes, are those disjoint from the edges. The same rule applied inside each kept cube is the
repetition of the construction in it. -/
def spongeDigits : Finset (Fin 3 → Fin 3) :=
  Finset.univ.filter fun d => (Finset.univ.filter fun i => d i = 1).card ≤ 1

/-- The cubes of the `n`-th step of the construction of p. 106: the cubes of side `3⁻ⁿ` whose
address has all its digits in `spongeDigits`. -/
def spongeCubes (n : ℕ) : Set (Set (EuclideanSpace ℝ (Fin 3))) :=
  {C | ∃ w : Fin n → Fin 3 → Fin 3, (∀ k, w k ∈ spongeDigits) ∧ C = ternaryCube w}

/-- Menger's `I_n` (p. 106): the union of the cubes of the `n`-th step. Removing the seven inner
closed cubes from a cube and adding back the parts of the boundaries of the twenty others that were
removed leaves the union of those twenty closed cubes (`spongeStepPaper_eq` in
`Menger1927.PartII.Sponge`). -/
def spongeStep (n : ℕ) : Set (EuclideanSpace ℝ (Fin 3)) :=
  ⋃₀ spongeCubes n

/-- The sponge `∏_{n=1}^∞ I_n` of p. 106 (Menger's universal curve, now called the Menger sponge):
the intersection of the sets `I_n`, `n ≥ 1`. -/
def mengerSponge : Set (EuclideanSpace ℝ (Fin 3)) :=
  ⋂ n : ℕ, spongeStep (n + 1)

/-! ### The carpet (pp. 106-107) -/

/-- The digits of the squares kept at each step of Sierpiński's construction (p. 106): every
`d ∈ {0, 1, 2}²` but `(1, 1)`, the digits of the innermost of the nine subsquares, the one
disjoint from the boundary of the square. -/
def carpetDigits : Finset (Fin 2 → Fin 3) :=
  Finset.univ.filter fun d => d ≠ fun _ => 1

/-- The squares of the `n`-th step of Sierpiński's construction: the closed squares of side `3⁻ⁿ`
whose address has all its digits in `carpetDigits`. -/
def carpetSquares (n : ℕ) : Set (Set (EuclideanSpace ℝ (Fin 2))) :=
  {C | ∃ w : Fin n → Fin 2 → Fin 3, (∀ k, w k ∈ carpetDigits) ∧ C = ternaryCube w}

/-- The union of the squares of the `n`-th step. Removing the open innermost subsquare (*ohne
seine Begrenzung*) from a closed square leaves the union of the eight other closed subsquares
(`carpetStepPaper_eq` in `Menger1927.PartII.Carpet`). -/
def carpetStep (n : ℕ) : Set (EuclideanSpace ℝ (Fin 2)) :=
  ⋃₀ carpetSquares n

/-- Sierpiński's curve of p. 106 (now called the Sierpiński carpet): the unit square from which the
open innermost subsquare is removed, then the same in each of the eight remaining squares, and so
on; the intersection of the sets `carpetStep n`, `n ≥ 1`. -/
def sierpinskiCarpet : Set (EuclideanSpace ℝ (Fin 2)) :=
  ⋂ n : ℕ, carpetStep (n + 1)

end Menger1927
-- END SHARED DEFINITIONS

universe u

open Filter
open scoped Ordinal

namespace Menger1927Challenge

/-! ## Introduction (p. 97) -/

/-- (p. 97) The one-dimensional continua are the curves: a compact connected metric space with more
than one point has small inductive dimension `1` exactly when it is a curve. -/
theorem intro_one_dim (X : Type*) [MetricSpace X] [CompactSpace X] [ConnectedSpace X]
    [Nontrivial X] : smallInductiveDimension X = 1 ↔ Menger1927.Spec.IsCurve X := by
  sorry

/-! ## Part I (pp. 97-105) -/

/-- **Theorem** (p. 98), first sentence: a regular curve has an `n`-leg at every point of order
`n`. -/
theorem theorem_I_leg {X : Type*} [MetricSpace X] (hX : Menger1927.Spec.IsRegularCurve X) {p : X}
    {n : ℕ} (hp : Menger1927.Spec.HasOrder p n) :
    ∃ L : Fin n → Set X, Menger1927.Spec.IsLeg p L := by
  sorry

/-- **Theorem** (p. 98), second sentence: at every point of order `ω`, a regular curve has a
sequence of arcs ending in it, otherwise disjoint, with diameters tending to `0`. -/
theorem theorem_I_omega {X : Type*} [MetricSpace X] (hX : Menger1927.Spec.IsRegularCurve X)
    {p : X} (hp : Menger1927.Spec.HasOrderOmega p) :
    ∃ L : ℕ → Set X, Menger1927.Spec.IsLeg p L ∧
      Tendsto (fun i => Metric.diam (L i)) atTop (𝓝 0) := by
  sorry

/-- **Theorem** (p. 98), third sentence: the order of a point of a regular curve is the largest `n`
such that the curve has an `n`-leg at `p`. Stated for every `m`: the curve has an `m`-leg at `p`
exactly when `p` is of order at most no number below `m`. -/
theorem theorem_I_order {X : Type*} [MetricSpace X] (hX : Menger1927.Spec.IsRegularCurve X)
    (p : X) (m : ℕ) :
    (∃ L : Fin m → Set X, Menger1927.Spec.IsLeg p L) ↔
      ∀ k < m, ¬ Menger1927.Spec.OrderLE p k := by
  sorry

/-- **Satz β** (p. 100): a compact space all of whose points are regular, `n`-point connected
between the finite sets `P` and `Q`, contains `n` pairwise disjoint arcs, each joining a point of
`P` and a point of `Q`. -/
theorem satz_beta {X : Type*} [MetricSpace X] [CompactSpace X]
    (hreg : ∀ x : X, Menger1927.Spec.IsRegularPoint x) {P Q : Set X} (hP : P.Finite)
    (hQ : Q.Finite) {n : ℕ} (h : Menger1927.Spec.IsNPointConnected univ P Q n) :
    ∃ A : Fin n → Set X, (∀ i, ∃ a ∈ P, ∃ b ∈ Q, Menger1927.Spec.IsArc (A i) a b) ∧
      Pairwise (fun i j => Disjoint (A i) (A j)) := by
  sorry

/-- **Satz δ** (p. 101): an ordinary one-dimensional space `K`, `n`-point connected between the
finite sets `P` and `Q`, contains `n` pairwise disjoint arcs, each joining a point of `P` and a
point of `Q`. -/
theorem satz_delta {X : Type*} [MetricSpace X] {K P Q : Set X}
    (hK : Menger1927.Spec.IsOrdinaryCurve K) (hP : P.Finite) (hQ : Q.Finite) {n : ℕ}
    (h : Menger1927.Spec.IsNPointConnected K P Q n) :
    ∃ A : Fin n → Set X, (∀ i, A i ⊆ K ∧ ∃ a ∈ P, ∃ b ∈ Q, Menger1927.Spec.IsArc (A i) a b) ∧
      Pairwise (fun i j => Disjoint (A i) (A j)) := by
  sorry

/-! ## Part II (pp. 105-111) -/

/-- **Theorem** (p. 106): the sponge is a curve and a continuous image of `[0, 1]`, and every
compact metric space of dimension `1` has a topological embedding into it. -/
theorem mengerSponge_universal :
    Menger1927.Spec.IsCurve Menger1927.mengerSponge ∧
      Menger1927.Spec.IsIntervalImage Menger1927.mengerSponge ∧
      ∀ (Y : Type) [MetricSpace Y] [CompactSpace Y], smallInductiveDimension Y = 1 →
        ∃ f : Y → Menger1927.mengerSponge, IsEmbedding f := by
  sorry

/-- (p. 106) The `n`-th step of the construction of the sponge has `20ⁿ` cubes. -/
theorem ncard_spongeCubes (n : ℕ) : (Menger1927.spongeCubes n).ncard = 20 ^ n := by
  sorry

/-- **Theorem** (pp. 106-107): every subset of the plane without interior points has a topological
embedding into Sierpiński's carpet. -/
theorem theorem_II_carpet (A : Set (EuclideanSpace ℝ (Fin 2))) (hA : interior A = ∅) :
    ∃ f : A → Menger1927.sierpinskiCarpet, IsEmbedding f := by
  sorry

/-- **Theorem** (p. 108), first part: for every `n ∈ ℕ ∪ {ω}` (`ω` as `⊤`) there is a tree curve
of order `n` in the plane into which every tree curve of order `n` has a topological
embedding. -/
theorem theorem_II_trees_universal (n : ℕ∞) :
    ∃ B : Set (EuclideanSpace ℝ (Fin 2)), Menger1927.Spec.IsTreeCurve B ∧
      (∀ z : B, Menger1927.Spec.OrderLEENat z n) ∧
      ∀ (Y : Type) [MetricSpace Y], Menger1927.Spec.IsTreeCurve Y →
        (∀ y : Y, Menger1927.Spec.OrderLEENat y n) → ∃ f : Y → B, IsEmbedding f := by
  sorry

/-- **Theorem** (p. 108, and p. 111), third part: for `n ≥ 2`, a tree curve contains a topological
image of every tree curve of order `n` exactly when it has a subtree whose branch points are all of
order `n` and whose points of order `n` are dense in it. -/
theorem theorem_II_trees_iff (n : ℕ∞) (hn : 2 ≤ n) {Y : Type*} [MetricSpace Y]
    (hY : Menger1927.Spec.IsTreeCurve Y) :
    (∀ (Z : Type) [MetricSpace Z], Menger1927.Spec.IsTreeCurve Z →
        (∀ z : Z, Menger1927.Spec.OrderLEENat z n) → ∃ f : Z → Y, IsEmbedding f) ↔
      ∃ B' : Set Y, Menger1927.Spec.IsTreeCurve B' ∧
        (∀ z : B', Menger1927.Spec.IsBranchPoint z → Menger1927.Spec.HasOrderENat z n) ∧
        Dense {z : B' | Menger1927.Spec.HasOrderENat z n} := by
  sorry

/-! ## Part III (pp. 111-115) -/

/-- (p. 112) In a curve with more than one point, the regular points are the points of
genus `1`. -/
theorem theorem_III_genus_one {X : Type u} [MetricSpace X] (hX : Menger1927.Spec.IsCurve X)
    [Nontrivial X] (p : X) :
    Menger1927.Spec.IsRegularPoint p ↔ Menger1927.Spec.genus p = 1 := by
  sorry

/-- **Theorem** (p. 113): in a curve, for every ordinal `α`, the set of the points of genus `> α`
is empty, or an `F_σ` containing, for each of its points, a continuum through that point made of
points of genus `> α`. -/
theorem theorem_III_genus {X : Type u} [MetricSpace X] (hX : Menger1927.Spec.IsCurve X)
    (α : Ordinal.{u}) :
    {p : X | (α : WithTop Ordinal.{u}) < Menger1927.Spec.genus p} = ∅ ∨
      (Menger1927.Spec.IsFσ {p : X | (α : WithTop Ordinal.{u}) < Menger1927.Spec.genus p} ∧
        ∀ p ∈ {p : X | (α : WithTop Ordinal.{u}) < Menger1927.Spec.genus p},
          ∃ C ⊆ {p : X | (α : WithTop Ordinal.{u}) < Menger1927.Spec.genus p},
            p ∈ C ∧ IsCompact C ∧ IsConnected C ∧ C.Nontrivial) := by
  sorry

/-- **Theorem** (p. 114): for an isolated ordinal `α` below `ω₁` and a point `p` of type `(α, n)`
of a curve, `p` does not have arbitrarily small open neighbourhoods whose frontiers contain fewer
than `n` points of genus `≥ α`. -/
theorem theorem_III_type {X : Type u} [MetricSpace X] (hX : Menger1927.Spec.IsCurve X)
    {α : Ordinal.{u}} (hiso : ∃ β : Ordinal.{u}, α = β + 1) (hα : α < ω₁) {p : X} {n : ℕ}
    (hp : Menger1927.Spec.HasType p α n) :
    ¬ ∀ U ∈ 𝓝 p, ∃ V, IsOpen V ∧ p ∈ V ∧ V ⊆ U ∧
      (frontier V ∩ {q : X | (α : WithTop Ordinal.{u}) ≤ Menger1927.Spec.genus q}).encard < n := by
  sorry

end Menger1927Challenge
