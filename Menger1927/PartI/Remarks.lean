module

public import ContinuumTheory.Arc.Characterization

/-! # Part I, the remark after Satz β (p. 100): the characterization of the arc

"Dieser Satz bildet in gewissem Sinn eine Verallgemeinerung von der Charakterisierung des einfachen
Bogens zwischen zwei Punkten `a` und `b` durch die Tatsache des Zerfallens nach Tilgung eines
beliebigen einzelnen Punktes." Menger recalls the characterization of the arc of R. L. Moore
(*Concerning simple continuous curves*, Trans. Amer. Math. Soc. 21 (1920), Definition 2 and
Theorem 2, pp. 340-341): a continuum is an arc between two of its points exactly when it is no
longer connected without any one of the other points.

* `isArc_iff_not_isPreconnected_sdiff` (`I:arc-characterization`). Menger gives no argument. The
  proof is the standard one, from the package `ContinuumTheory`: each side of a separation of the
  continuum without a point contains a point that does not cut the continuum, hence `a` or `b`
  (`isArc_univ_of_isPreconnected_compl_singleton`), so every other point separates `a` and `b`; and
  the sides that contain `a`, ordered by inclusion, make the continuum a connected separable linear
  order with end points, whose order topology is its topology, hence a copy of `[0, 1]`.
* `isArc_iff_separatesIn`: the same with the separation of `a` and `b` by every other point, the
  relation "`E` trennt `P` und `Q`" of Satz β for one point `E`.
-/

@[expose] public section

open Set Topology

namespace Menger1927

variable {X : Type*} [MetricSpace X]

/-- A compact connected set `K` of a metric space is an arc from `a` to `b` exactly when `a ≠ b` are
points of `K` and every other point of `K` separates `a` and `b` in `K`. -/
theorem isArc_iff_separatesIn {K : Set X} (hK : IsCompact K) (hKc : IsConnected K) {a b : X} :
    IsArc K a b ↔ a ∈ K ∧ b ∈ K ∧ a ≠ b ∧
      ∀ x ∈ K, x ≠ a → x ≠ b → SeparatesIn K {x} {a} {b} :=
  isArc_iff_separatesIn_singleton hK hKc

/-- (`I:arc-characterization`, p. 100) The characterization of the arc that Menger recalls: a
compact connected set `K` of a metric space is an arc from `a` to `b` exactly when `a ≠ b` are
points of `K` and `K` without any other of its points is not connected ("durch die Tatsache des
Zerfallens nach Tilgung eines beliebigen einzelnen Punktes"). -/
theorem isArc_iff_not_isPreconnected_sdiff {K : Set X} (hK : IsCompact K) (hKc : IsConnected K)
    {a b : X} : IsArc K a b ↔ a ∈ K ∧ b ∈ K ∧ a ≠ b ∧
      ∀ x ∈ K, x ≠ a → x ≠ b → ¬ IsPreconnected (K \ {x}) := by
  refine ⟨fun h => ⟨h.left_mem, h.right_mem, h.ne, fun x hx hxa hxb hcon => ?_⟩, ?_⟩
  · obtain ⟨M₁, M₂, hM, h₁, h₂, ha, hb⟩ := h.separatesIn_singleton hx hxa hxb
    have ha' : a ∈ M₁ := ha ⟨rfl, hxa.symm⟩
    have hb' : b ∈ M₂ := hb ⟨rfl, hxb.symm⟩
    rw [← hM] at hcon
    have hsub : M₁ ∪ M₂ ⊆ (closure M₂)ᶜ ∪ (closure M₁)ᶜ :=
      union_subset_union (fun _ hz => disjoint_left.1 h₂ hz) fun _ hz => disjoint_right.1 h₁ hz
    have hdisj : (M₁ ∪ M₂) ∩ ((closure M₂)ᶜ ∩ (closure M₁)ᶜ) = ∅ := by
      refine eq_empty_iff_forall_notMem.2 ?_
      rintro z ⟨hz | hz, hz₂, hz₁⟩
      · exact hz₁ (subset_closure hz)
      · exact hz₂ (subset_closure hz)
    rcases isPreconnected_iff_subset_of_disjoint.1 hcon _ _ isClosed_closure.isOpen_compl
      isClosed_closure.isOpen_compl hsub hdisj with hz | hz
    · exact hz (Or.inr hb') (subset_closure hb')
    · exact hz (Or.inl ha') (subset_closure ha')
  · rintro ⟨ha, hb, hab, h⟩
    have : CompactSpace K := isCompact_iff_compactSpace.1 hK
    have : ConnectedSpace K := isConnected_iff_connectedSpace.1 hKc
    have hKa : IsArc (univ : Set K) ⟨a, ha⟩ ⟨b, hb⟩ := by
      refine isArc_univ_of_isPreconnected_compl_singleton
        (fun h => hab (congrArg Subtype.val h)) fun x hx => ?_
      by_contra hcon
      rw [not_or] at hcon
      refine h x x.2 (fun h => hcon.1 (Subtype.ext h)) (fun h => hcon.2 (Subtype.ext h)) ?_
      have himage : ((↑) : K → X) '' {x}ᶜ = K \ {(x : X)} := by
        rw [image_compl_eq_range_sdiff_image Subtype.val_injective, Subtype.range_coe,
          image_singleton]
      rw [← himage]
      exact hx.image _ continuous_subtypeVal.continuousOn
    have := hKa.image_val
    rwa [image_univ, Subtype.range_coe] at this

end Menger1927
