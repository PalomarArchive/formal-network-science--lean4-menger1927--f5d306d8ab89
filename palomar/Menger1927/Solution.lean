module

public import Menger1927.Bridge
public import Menger1927.Introduction
public import Menger1927.PartI.Theorem
public import Menger1927.PartI.SatzBeta
public import Menger1927.PartI.SatzDelta
public import Menger1927.PartII.Sponge
public import Menger1927.PartII.Carpet
public import Menger1927.PartII.Trees
public import Menger1927.PartIII.Genus
public import Menger1927.PartIII.Type

/-! # Menger 1927: the proofs of the statements of record

Restates each theorem of `Menger1927.Challenge` word for word, in the namespace
`Menger1927Challenge`, and proves it from the library (formalize-math-paper, Phase 6). It is the
entry point of the library.

The Challenge's notions are the copies in `Menger1927.Spec` of the definitions of the package
`ContinuumTheory`, which the library uses, and the paper's sponge and carpet are the library's
own (`Menger1927.Defs`). Each copy unfolds to the package's definition (`Menger1927.Bridge`), so
that each theorem is the library's theorem of the same name. -/

@[expose] public section

open Set Topology

universe u

open Filter
open scoped Ordinal

namespace Menger1927Challenge

/-! ## Introduction (p. 97) -/

/-- (p. 97) The one-dimensional continua are the curves: a compact connected metric space with more
than one point has small inductive dimension `1` exactly when it is a curve. -/
theorem intro_one_dim (X : Type*) [MetricSpace X] [CompactSpace X] [ConnectedSpace X]
    [Nontrivial X] : smallInductiveDimension X = 1 ↔ Menger1927.Spec.IsCurve X :=
  Menger1927.intro_one_dim X

/-! ## Part I (pp. 97-105) -/

/-- **Theorem** (p. 98), first sentence: a regular curve has an `n`-leg at every point of order
`n`. -/
theorem theorem_I_leg {X : Type*} [MetricSpace X] (hX : Menger1927.Spec.IsRegularCurve X) {p : X}
    {n : ℕ} (hp : Menger1927.Spec.HasOrder p n) :
    ∃ L : Fin n → Set X, Menger1927.Spec.IsLeg p L :=
  Menger1927.theorem_I_leg hX hp

/-- **Theorem** (p. 98), second sentence: at every point of order `ω`, a regular curve has a
sequence of arcs ending in it, otherwise disjoint, with diameters tending to `0`. -/
theorem theorem_I_omega {X : Type*} [MetricSpace X] (hX : Menger1927.Spec.IsRegularCurve X)
    {p : X} (hp : Menger1927.Spec.HasOrderOmega p) :
    ∃ L : ℕ → Set X, Menger1927.Spec.IsLeg p L ∧
      Tendsto (fun i => Metric.diam (L i)) atTop (𝓝 0) :=
  Menger1927.theorem_I_omega hX hp

/-- **Theorem** (p. 98), third sentence: the order of a point of a regular curve is the largest `n`
such that the curve has an `n`-leg at `p`. Stated for every `m`: the curve has an `m`-leg at `p`
exactly when `p` is of order at most no number below `m`. -/
theorem theorem_I_order {X : Type*} [MetricSpace X] (hX : Menger1927.Spec.IsRegularCurve X)
    (p : X) (m : ℕ) :
    (∃ L : Fin m → Set X, Menger1927.Spec.IsLeg p L) ↔
      ∀ k < m, ¬ Menger1927.Spec.OrderLE p k :=
  Menger1927.theorem_I_order hX p m

/-- **Satz β** (p. 100): a compact space all of whose points are regular, `n`-point connected
between the finite sets `P` and `Q`, contains `n` pairwise disjoint arcs, each joining a point of
`P` and a point of `Q`. -/
theorem satz_beta {X : Type*} [MetricSpace X] [CompactSpace X]
    (hreg : ∀ x : X, Menger1927.Spec.IsRegularPoint x) {P Q : Set X} (hP : P.Finite)
    (hQ : Q.Finite) {n : ℕ} (h : Menger1927.Spec.IsNPointConnected univ P Q n) :
    ∃ A : Fin n → Set X, (∀ i, ∃ a ∈ P, ∃ b ∈ Q, Menger1927.Spec.IsArc (A i) a b) ∧
      Pairwise (fun i j => Disjoint (A i) (A j)) :=
  Menger1927.satz_beta hreg hP hQ h

/-- **Satz δ** (p. 101): an ordinary one-dimensional space `K`, `n`-point connected between the
finite sets `P` and `Q`, contains `n` pairwise disjoint arcs, each joining a point of `P` and a
point of `Q`. -/
theorem satz_delta {X : Type*} [MetricSpace X] {K P Q : Set X}
    (hK : Menger1927.Spec.IsOrdinaryCurve K) (hP : P.Finite) (hQ : Q.Finite) {n : ℕ}
    (h : Menger1927.Spec.IsNPointConnected K P Q n) :
    ∃ A : Fin n → Set X, (∀ i, A i ⊆ K ∧ ∃ a ∈ P, ∃ b ∈ Q, Menger1927.Spec.IsArc (A i) a b) ∧
      Pairwise (fun i j => Disjoint (A i) (A j)) :=
  Menger1927.satz_delta hK hP hQ h

/-! ## Part II (pp. 105-111) -/

/-- **Theorem** (p. 106): the sponge is a curve and a continuous image of `[0, 1]`, and every
compact metric space of dimension `1` has a topological embedding into it. -/
theorem mengerSponge_universal :
    Menger1927.Spec.IsCurve Menger1927.mengerSponge ∧
      Menger1927.Spec.IsIntervalImage Menger1927.mengerSponge ∧
      ∀ (Y : Type) [MetricSpace Y] [CompactSpace Y], smallInductiveDimension Y = 1 →
        ∃ f : Y → Menger1927.mengerSponge, IsEmbedding f :=
  Menger1927.mengerSponge_universal

/-- (p. 106) The `n`-th step of the construction of the sponge has `20ⁿ` cubes. -/
theorem ncard_spongeCubes (n : ℕ) : (Menger1927.spongeCubes n).ncard = 20 ^ n :=
  Menger1927.ncard_spongeCubes n

/-- **Theorem** (pp. 106-107): every subset of the plane without interior points has a topological
embedding into Sierpiński's carpet. -/
theorem theorem_II_carpet (A : Set (EuclideanSpace ℝ (Fin 2))) (hA : interior A = ∅) :
    ∃ f : A → Menger1927.sierpinskiCarpet, IsEmbedding f :=
  Menger1927.theorem_II_carpet A hA

/-- **Theorem** (p. 108), first part: for every `n ∈ ℕ ∪ {ω}` (`ω` as `⊤`) there is a tree curve
of order `n` in the plane into which every tree curve of order `n` has a topological
embedding. -/
theorem theorem_II_trees_universal (n : ℕ∞) :
    ∃ B : Set (EuclideanSpace ℝ (Fin 2)), Menger1927.Spec.IsTreeCurve B ∧
      (∀ z : B, Menger1927.Spec.OrderLEENat z n) ∧
      ∀ (Y : Type) [MetricSpace Y], Menger1927.Spec.IsTreeCurve Y →
        (∀ y : Y, Menger1927.Spec.OrderLEENat y n) → ∃ f : Y → B, IsEmbedding f :=
  Menger1927.theorem_II_trees_universal n

/-- **Theorem** (p. 108, and p. 111), third part: for `n ≥ 2`, a tree curve contains a topological
image of every tree curve of order `n` exactly when it has a subtree, with more than one point, in
which the points of order `n` are dense on every arc. -/
theorem theorem_II_trees_iff (n : ℕ∞) (hn : 2 ≤ n) {Y : Type*} [MetricSpace Y]
    (hY : Menger1927.Spec.IsTreeCurve Y) :
    (∀ (Z : Type) [MetricSpace Z], Menger1927.Spec.IsTreeCurve Z →
        (∀ z : Z, Menger1927.Spec.OrderLEENat z n) → ∃ f : Z → Y, IsEmbedding f) ↔
      ∃ B' : Set Y, Menger1927.Spec.IsTreeCurve B' ∧ B'.Nontrivial ∧
        ∀ (A : Set B') (a b : B'), Menger1927.Spec.IsArc A a b →
          A ⊆ closure (A ∩ {z | Menger1927.Spec.HasOrderENat z n}) :=
  Menger1927.theorem_II_trees_iff_arcs n hn hY

/-! ## Part III (pp. 111-115) -/

/-- (p. 112) In a curve with more than one point, the regular points are the points of
genus `1`. -/
theorem theorem_III_genus_one {X : Type u} [MetricSpace X] (hX : Menger1927.Spec.IsCurve X)
    [Nontrivial X] (p : X) :
    Menger1927.Spec.IsRegularPoint p ↔ Menger1927.Spec.genus p = 1 :=
  Menger1927.theorem_III_genus_one hX p

/-- **Theorem** (p. 113): in a curve, for every ordinal `α`, the set of the points of genus `> α`
is empty, or an `F_σ` containing, for each of its points, a continuum through that point made of
points of genus `> α`. -/
theorem theorem_III_genus {X : Type u} [MetricSpace X] (hX : Menger1927.Spec.IsCurve X)
    (α : Ordinal.{u}) :
    {p : X | (α : WithTop Ordinal.{u}) < Menger1927.Spec.genus p} = ∅ ∨
      (Menger1927.Spec.IsFσ {p : X | (α : WithTop Ordinal.{u}) < Menger1927.Spec.genus p} ∧
        ∀ p ∈ {p : X | (α : WithTop Ordinal.{u}) < Menger1927.Spec.genus p},
          ∃ C ⊆ {p : X | (α : WithTop Ordinal.{u}) < Menger1927.Spec.genus p},
            p ∈ C ∧ IsCompact C ∧ IsConnected C ∧ C.Nontrivial) :=
  Menger1927.theorem_III_genus hX α

/-- **Theorem** (p. 114): for an isolated ordinal `α` below `ω₁` and a point `p` of type `(α, n)`
of a curve, `p` does not have arbitrarily small open neighbourhoods whose frontiers contain fewer
than `n` points of genus `≥ α`. -/
theorem theorem_III_type {X : Type u} [MetricSpace X] (hX : Menger1927.Spec.IsCurve X)
    {α : Ordinal.{u}} (hiso : ∃ β : Ordinal.{u}, α = β + 1) (hα : α < ω₁) {p : X} {n : ℕ}
    (hp : Menger1927.Spec.HasType p α n) :
    ¬ ∀ U ∈ 𝓝 p, ∃ V, IsOpen V ∧ p ∈ V ∧ V ⊆ U ∧
      (frontier V ∩ {q : X | (α : WithTop Ordinal.{u}) ≤ Menger1927.Spec.genus q}).encard < n :=
  Menger1927.theorem_III_type hX hiso hα hp

end Menger1927Challenge
