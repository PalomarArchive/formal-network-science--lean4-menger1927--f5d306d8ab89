module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Topology.Constructions

/-! # Moore 1925: upper semicontinuous decompositions of the plane

R. L. Moore, *Concerning upper semi-continuous collections of continua*, Trans. Amer. Math. Soc.
27 (1925), 416-428, as Menger 1927 states it on p. 107: "Jede die Ebene überdeckende oberhalb
stetige Menge (upper semicontinuous collection) von paarweise fremden, die Ebene nicht zerlegenden
beschränkten Kontinua ist mit der Ebene homöomorph."

* `IsUpperSemicontinuous 𝒟`: the collection `𝒟` of subsets of a space is upper semicontinuous.
* `DecompositionSpace 𝒟`: the space whose points are the members of `𝒟` (the quotient of the space
  that identifies the points of each member), with the quotient topology.
* `nonempty_decompositionSpace_homeomorph_plane`: Moore's theorem (Theorem 22, p. 425).

Moore defines upper semicontinuity with distances (p. 416): "A collection of continua is said to be
an upper semi-continuous collection if for each element `g` of the collection `G` and each positive
number `e` there exists a positive number `d` such that if `x` is any element of `G` at a lower
distance from `g` less than `d` then the upper distance of `x` from `g` is less than `e`". The lower
distance of `x` from `g` is the infimum, and the upper distance the supremum, over the points of
`x`, of their distances to `g`. `IsUpperSemicontinuous` transcribes this for compact members:
every open set containing a member `g` contains every member that meets some smaller open set
containing `g`. The two agree because, for compact `g`, every open set containing `g` contains a set
`{p | Metric.infDist p g < e}` with `e > 0`. Theorem 22 is stated with Moore's limit elements
(p. 416: `p` is a limit element of `K` if for every `e > 0` some element of `K` other than `p` is
at an upper distance less than `e` from `p`), which for such a collection are the limit points of
the quotient topology.
-/

@[expose] public section

open Set

namespace External.Moore1925

variable {X : Type*} [TopologicalSpace X]

/-- The collection `𝒟` of subsets of `X` is upper semicontinuous: for every member `D` and every
open set `U ⊇ D`, there is an open set `V ⊇ D` such that every member of `𝒟` that meets `V` lies in
`U`. -/
def IsUpperSemicontinuous (𝒟 : Set (Set X)) : Prop :=
  ∀ D ∈ 𝒟, ∀ U, IsOpen U → D ⊆ U → ∃ V, IsOpen V ∧ D ⊆ V ∧ ∀ E ∈ 𝒟, (E ∩ V).Nonempty → E ⊆ U

/-- Two points lie in a common member of `𝒟`. -/
def SameMember (𝒟 : Set (Set X)) (x y : X) : Prop :=
  ∃ D ∈ 𝒟, x ∈ D ∧ y ∈ D

/-- The decomposition space of `𝒟`: the quotient of `X` that identifies the points of each member
of `𝒟`, with the quotient topology. When `𝒟` is a partition of `X`, its points are the members of
`𝒟`. -/
def DecompositionSpace (𝒟 : Set (Set X)) : Type _ :=
  Quot (SameMember 𝒟)

instance (𝒟 : Set (Set X)) : TopologicalSpace (DecompositionSpace 𝒟) :=
  inferInstanceAs (TopologicalSpace (Quot (SameMember 𝒟)))

/-- The map that sends a point of `X` to the member of `𝒟` that contains it. -/
def DecompositionSpace.mk (𝒟 : Set (Set X)) : X → DecompositionSpace 𝒟 :=
  Quot.mk (SameMember 𝒟)

/-- **Theorem** (`II:moore`, p. 107; Moore 1925, Theorem 22, p. 425). An upper semicontinuous
collection `𝒟` of pairwise disjoint bounded continua that covers the plane, none of which separates
the plane, has a decomposition space homeomorphic to the plane. A bounded continuum of the plane is
a compact connected set (closed and bounded); a continuum `D` does not separate the plane when its
complement is connected. The members may be single points. -/
theorem nonempty_decompositionSpace_homeomorph_plane
    (𝒟 : Set (Set (EuclideanSpace ℝ (Fin 2)))) (h_cover : ⋃₀ 𝒟 = univ)
    (h_disjoint : 𝒟.PairwiseDisjoint id) (h_continuum : ∀ D ∈ 𝒟, IsCompact D ∧ IsConnected D)
    (h_nonseparating : ∀ D ∈ 𝒟, IsConnected Dᶜ) (h_usc : IsUpperSemicontinuous 𝒟) :
    Nonempty (DecompositionSpace 𝒟 ≃ₜ EuclideanSpace ℝ (Fin 2)) := by
  sorry

end External.Moore1925
