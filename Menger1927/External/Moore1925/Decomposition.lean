module

public import ContinuumTheory.Plane.Decomposition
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
* `DecompositionSpace.isClosedMap_mk`: the projection onto the decomposition space of an upper
  semicontinuous partition is a closed map.
* `IsUpperSemicontinuous.image_homeomorph` and `DecompositionSpace.congr`: a homeomorphism carries
  an upper semicontinuous collection to one with a homeomorphic decomposition space.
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

omit [TopologicalSpace X] in
/-- The members of a covering of `X` by pairwise disjoint sets are the classes of a relation: two
points have the same image in the decomposition space exactly when they lie in a common member. -/
theorem DecompositionSpace.mk_eq_mk_iff {𝒟 : Set (Set X)} (h_cover : ⋃₀ 𝒟 = univ)
    (h_disjoint : 𝒟.PairwiseDisjoint id) {x y : X} :
    mk 𝒟 x = mk 𝒟 y ↔ SameMember 𝒟 x y := by
  have h : Equivalence (SameMember 𝒟) := by
    refine ⟨fun x => ?_, fun ⟨D, hD, hx, hy⟩ => ⟨D, hD, hy, hx⟩, ?_⟩
    · obtain ⟨D, hD, hx⟩ := h_cover.ge (mem_univ x)
      exact ⟨D, hD, hx, hx⟩
    · rintro x y z ⟨D, hD, hx, hy⟩ ⟨E, hE, hy', hz⟩
      obtain rfl : D = E := h_disjoint.elim_set hD hE y hy hy'
      exact ⟨D, hD, hx, hz⟩
  exact Quot.eq.trans h.eqvGen_iff

omit [TopologicalSpace X] in
/-- The points whose image in the decomposition space is that of a point of the member `D` are the
points of `D`. -/
theorem DecompositionSpace.preimage_mk_singleton {𝒟 : Set (Set X)} (h_cover : ⋃₀ 𝒟 = univ)
    (h_disjoint : 𝒟.PairwiseDisjoint id) {D : Set X} (hD : D ∈ 𝒟) {x : X} (hx : x ∈ D) :
    mk 𝒟 ⁻¹' {mk 𝒟 x} = D := by
  ext y
  rw [mem_preimage, mem_singleton_iff, mk_eq_mk_iff h_cover h_disjoint]
  refine ⟨fun ⟨E, hE, hy, hx'⟩ => ?_, fun hy => ⟨D, hD, hy, hx⟩⟩
  obtain rfl : D = E := h_disjoint.elim_set hD hE x hx hx'
  exact hy

/-- The projection onto the decomposition space is continuous. -/
theorem DecompositionSpace.continuous_mk (𝒟 : Set (Set X)) : Continuous (mk 𝒟) :=
  continuous_quot_mk

omit [TopologicalSpace X] in
/-- The projection onto the decomposition space is surjective. -/
theorem DecompositionSpace.mk_surjective (𝒟 : Set (Set X)) : Function.Surjective (mk 𝒟) :=
  Quot.mk_surjective

/-- The projection of an upper semicontinuous decomposition is a closed map: around a member
disjoint from a closed set `F` there is an open set that meets no member that meets `F`. -/
theorem DecompositionSpace.isClosedMap_mk {𝒟 : Set (Set X)} (h_cover : ⋃₀ 𝒟 = univ)
    (h_disjoint : 𝒟.PairwiseDisjoint id) (h_usc : IsUpperSemicontinuous 𝒟) :
    IsClosedMap (mk 𝒟) := by
  intro F hF
  have hq : Topology.IsQuotientMap (mk 𝒟) := isQuotientMap_quot_mk
  rw [← hq.isClosed_preimage, ← isOpen_compl_iff, isOpen_iff_forall_mem_open]
  intro x hx
  obtain ⟨D, hD, hxD⟩ := h_cover.ge (mem_univ x)
  have hDF : D ⊆ Fᶜ := fun y hy hyF =>
    hx ⟨y, hyF, (mk_eq_mk_iff h_cover h_disjoint).2 ⟨D, hD, hy, hxD⟩⟩
  obtain ⟨V, hV, hDV, hVF⟩ := h_usc D hD Fᶜ hF.isOpen_compl hDF
  refine ⟨V, ?_, hV, hDV hxD⟩
  rintro z hzV ⟨y, hyF, hyz⟩
  obtain ⟨E, hE, hyE, hzE⟩ := (mk_eq_mk_iff h_cover h_disjoint).1 hyz
  exact hVF E hE ⟨z, hzE, hzV⟩ hyE hyF

/-- A homeomorphism carries an upper semicontinuous collection to an upper semicontinuous
collection. -/
theorem IsUpperSemicontinuous.image_homeomorph {Y : Type*} [TopologicalSpace Y]
    {𝒟 : Set (Set X)} (h : IsUpperSemicontinuous 𝒟) (e : X ≃ₜ Y) :
    IsUpperSemicontinuous ((fun D => e '' D) '' 𝒟) := by
  rintro _ ⟨D, hD, rfl⟩ U hU hDU
  obtain ⟨V, hV, hDV, hVU⟩ := h D hD (e ⁻¹' U) (hU.preimage e.continuous) (image_subset_iff.1 hDU)
  refine ⟨e '' V, e.isOpenMap V hV, image_mono hDV, ?_⟩
  rintro _ ⟨E, hE, rfl⟩ ⟨_, ⟨x, hxE, rfl⟩, hxV⟩
  exact image_subset_iff.2 (hVU E hE ⟨x, hxE, e.injective.mem_set_image.1 hxV⟩)

/-- A homeomorphism carries a collection to one with a homeomorphic decomposition space. -/
def DecompositionSpace.congr {Y : Type*} [TopologicalSpace Y] (e : X ≃ₜ Y) (𝒟 : Set (Set X)) :
    DecompositionSpace 𝒟 ≃ₜ DecompositionSpace ((fun D => e '' D) '' 𝒟) where
  toEquiv := Quot.congr e.toEquiv fun x y => by
    refine ⟨fun ⟨D, hD, hx, hy⟩ => ⟨_, ⟨D, hD, rfl⟩, ⟨x, hx, rfl⟩, y, hy, rfl⟩, ?_⟩
    rintro ⟨_, ⟨D, hD, rfl⟩, hx, hy⟩
    exact ⟨D, hD, e.injective.mem_set_image.1 hx, e.injective.mem_set_image.1 hy⟩
  continuous_toFun := continuous_quot_lift _ (continuous_quot_mk.comp e.continuous)
  continuous_invFun := continuous_quot_lift _ (continuous_quot_mk.comp e.symm.continuous)

/-- **Theorem** (`II:moore`, p. 107; Moore 1925, Theorem 22, p. 425). An upper semicontinuous
collection `𝒟` of pairwise disjoint bounded continua that covers the plane, none of which separates
the plane, has a decomposition space homeomorphic to the plane. A bounded continuum of the plane is
a compact connected set (closed and bounded); a continuum `D` does not separate the plane when its
complement is connected. The members may be single points.

The projection onto the decomposition space is a proper map whose fibres are the members of `𝒟`, so
that the theorem is that of the package on the images of the plane under such maps
(`IsProperMap.nonempty_homeomorph_plane`). Its proof is not Moore's, who verifies in the
decomposition space the axioms that characterize the plane: the member `{∞}` is added to the
decomposition, and the decomposition space of the sphere so obtained is a sphere by Kuratowski's
characterization of the sphere through Janiszewski's theorems. -/
theorem nonempty_decompositionSpace_homeomorph_plane
    (𝒟 : Set (Set (EuclideanSpace ℝ (Fin 2)))) (h_cover : ⋃₀ 𝒟 = univ)
    (h_disjoint : 𝒟.PairwiseDisjoint id) (h_continuum : ∀ D ∈ 𝒟, IsCompact D ∧ IsConnected D)
    (h_nonseparating : ∀ D ∈ 𝒟, IsConnected Dᶜ) (h_usc : IsUpperSemicontinuous 𝒟) :
    Nonempty (DecompositionSpace 𝒟 ≃ₜ EuclideanSpace ℝ (Fin 2)) := by
  have hfib : ∀ y, DecompositionSpace.mk 𝒟 ⁻¹' {y} ∈ 𝒟 := by
    intro y
    obtain ⟨x, rfl⟩ := DecompositionSpace.mk_surjective 𝒟 y
    obtain ⟨D, hD, hx⟩ := h_cover.ge (mem_univ x)
    rwa [DecompositionSpace.preimage_mk_singleton h_cover h_disjoint hD hx]
  have hprop : IsProperMap (DecompositionSpace.mk 𝒟) :=
    isProperMap_iff_isClosedMap_and_compact_fibers.2 ⟨DecompositionSpace.continuous_mk 𝒟,
      DecompositionSpace.isClosedMap_mk h_cover h_disjoint h_usc,
      fun y => (h_continuum _ (hfib y)).1⟩
  exact hprop.nonempty_homeomorph_plane (DecompositionSpace.mk_surjective 𝒟)
    (fun y => (h_continuum _ (hfib y)).2.isPreconnected)
    fun y => (h_nonseparating _ (hfib y)).isPreconnected

end External.Moore1925
