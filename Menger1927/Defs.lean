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

/-! # The definitions of the Challenge

The definitions that the Challenge states its theorems with, between the markers of
`scripts/sync_challenge_defs.py`, which copies them word for word into the Challenge,
`palomar/Menger1927/Challenge.lean`
(formalize-math-paper, `references/palomar.md`, Section 2).

This module imports exactly what the Challenge imports: Lean, Mathlib, and nothing from this
project, from `NetworkScience` or from any other repository of the collection.

* The notions of continuum theory that the statements use, in the namespace `Menger1927.Spec`:
  arcs and legs, separation and `n`-point connectedness, the order of a point, curves, regular
  curves, ordinary one-dimensional spaces, tree curves, continuous images of `[0, 1]`, `F_σ` sets,
  transfinite derived sets, and the genus and the type of a point. Each is the definition of the
  package `ContinuumTheory` of the same name, restated because the Challenge may import nothing but
  Mathlib; `Menger1927.Bridge` proves that each agrees with the package's by `rfl`. The library's
  own modules, in the namespace `Menger1927`, use the package's names, which these do not shadow.
* The paper's objects that the statements use, in the namespace `Menger1927`, where the library
  uses them: the ternary subdivision of the unit cube, the sponge of p. 106 (`mengerSponge`) and
  Sierpiński's carpet of pp. 106-107 (`sierpinskiCarpet`). The other objects of Part II are in
  `Menger1927.PartII.Defs`. -/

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
