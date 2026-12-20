module

public import Mathlib.Topology.Connected.PathConnected
public import Mathlib.Topology.Connected.TotallyDisconnected
public import Mathlib.Topology.MetricSpace.Basic
public import Mathlib.Data.Set.Card

/-! # The definitions of the Challenge

The definitions that the Challenge states its theorems with, between the markers of
`scripts/sync_challenge_defs.py`, which copies them word for word into the Challenge,
`palomar/Menger1927/Challenge.lean`
(formalize-math-paper, `references/palomar.md`, Section 2).

This module imports exactly what the Challenge imports: Lean, Mathlib, and nothing from this
project, from `NetworkScience` or from any other repository of the collection. The library proves
that these definitions agree with those of the package `ContinuumTheory` that it uses
(`Menger1927.Bridge`): they are the same definitions, restated here because the Challenge may import
nothing but Mathlib. Their names are in the namespace `Menger1927`, which the library's own
modules do not import, so that no name of the package is shadowed. -/

@[expose] public section

open Set Topology

-- BEGIN SHARED DEFINITIONS
namespace Menger1927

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

end Menger1927
-- END SHARED DEFINITIONS
