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
* `nonempty_decompositionSpace_homeomorph_plane`: Moore's theorem.

Moore calls a collection `G` of disjoint closed sets upper semicontinuous when, for every member
`g` and every sequence of members `g₁, g₂, …` whose lower limit meets `g`, the upper limit of the
sequence lies in `g`. For collections of bounded continua in the plane, this is equivalent to the
form used here: every open set containing a member `g` contains every member that meets some
smaller open set containing `g`. The topology Moore gives his collection, as a space whose points
are its members, is the quotient topology.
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

/-- **Theorem** (`II:moore`, p. 107; Moore 1925). An upper semicontinuous collection `𝒟` of
pairwise disjoint bounded continua that covers the plane, none of which separates the plane, has a
decomposition space homeomorphic to the plane. A bounded continuum of the plane is a compact
connected set (closed and bounded); a continuum `D` does not separate the plane when its complement
is connected. The members may be single points. -/
theorem nonempty_decompositionSpace_homeomorph_plane
    (𝒟 : Set (Set (EuclideanSpace ℝ (Fin 2)))) (h_cover : ⋃₀ 𝒟 = univ)
    (h_disjoint : 𝒟.PairwiseDisjoint id) (h_continuum : ∀ D ∈ 𝒟, IsCompact D ∧ IsConnected D)
    (h_nonseparating : ∀ D ∈ 𝒟, IsConnected Dᶜ) (h_usc : IsUpperSemicontinuous 𝒟) :
    Nonempty (DecompositionSpace 𝒟 ≃ₜ EuclideanSpace ℝ (Fin 2)) := by
  sorry

end External.Moore1925
