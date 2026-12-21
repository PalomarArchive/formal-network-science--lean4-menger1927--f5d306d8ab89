module

public import ContinuumTheory
public import Menger1927.External.Hahn1921.ComponentsOpen
public import Mathlib.Topology.Connected.LocallyConnected

/-! # Part I, Satz γ (pp. 100-101)

In a locally connected compact space with finitely many components, the intersection of a nested
sequence of closed sets, each separating two closed sets `A` and `B`, separates them too.
-/

@[expose] public section

open Set Topology

namespace Menger1927

variable {X : Type*} [MetricSpace X]

set_option linter.unusedVariables false in
/-- **Satz γ** (`satz:gamma`, p. 100). "Ist `R` ein im kleinen zusammenhängender kompakter Raum
mit endlich vielen Komponenten und ist `{C_n}` eine Folge von ineinandergeschachtelten
abgeschlossenen Mengen, deren jede die beiden abgeschlossenen Mengen `A` und `B` trennt, dann
werden `A` und `B` auch durch die Menge `C = ∏ C_n` getrennt." The proof needs neither that `R` has
finitely many components nor that `A` and `B` are closed. -/
theorem satz_gamma [CompactSpace X] [LocallyConnectedSpace X]
    (hcomp : Finite (ConnectedComponents X)) {A B : Set X} (hA : IsClosed A) (hB : IsClosed B)
    {C : ℕ → Set X} (hC : ∀ n, IsClosed (C n)) (hCanti : Antitone C)
    (hsep : ∀ n, SeparatesIn univ (C n) A B) : SeparatesIn univ (⋂ n, C n) A B := by
  classical
  set D := ⋂ n, C n with hD
  have hO : IsOpen Dᶜ := (isClosed_iInter hC).isOpen_compl
  -- The components of the open set `R - C` are open (Hahn).
  have hopen : ∀ x, IsOpen (connectedComponentIn Dᶜ x) := fun x =>
    External.Hahn1921.isOpen_connectedComponentIn hO x
  -- A point of `A ∩ B` lies in every `C n`.
  have hAB : ∀ n, A ∩ B ⊆ C n := by
    rintro n x ⟨hxA, hxB⟩
    by_contra hx
    obtain ⟨M₁, M₂, -, h₁, -, hA₁, hB₂⟩ := hsep n
    exact disjoint_left.1 (h₁.mono_left subset_closure) (hA₁ ⟨hxA, hx⟩) (hB₂ ⟨hxB, hx⟩)
  -- No component of `R - C` meets both `A` and `B`: an arc in it from a point of `A` to a point of
  -- `B` is compact and misses `C`, hence misses some `C n`, which then does not separate.
  have hkey : ∀ x ∈ Dᶜ, (connectedComponentIn Dᶜ x ∩ A).Nonempty →
      ¬ (connectedComponentIn Dᶜ x ∩ B).Nonempty := by
    rintro x hx ⟨a, haK, haA⟩ ⟨b, hbK, hbB⟩
    have hab : a ≠ b := by
      rintro rfl
      exact connectedComponentIn_subset _ _ haK (mem_iInter.2 fun n => hAB n ⟨haA, hbB⟩)
    obtain ⟨L, hLK, hL⟩ := (hopen x).exists_isArc_of_isConnected
      (isConnected_connectedComponentIn_iff.2 hx) haK hbK hab
    have hLD : Disjoint L D :=
      disjoint_left.2 fun y hy hyD => connectedComponentIn_subset _ _ (hLK hy) hyD
    obtain ⟨n, hn⟩ := hL.isCompact.elim_directed_family_closed C hC hLD hCanti.directed_ge
    obtain ⟨M₁, M₂, hM, h₁, h₂, hA₁, hB₂⟩ := hsep n
    have haM : a ∈ M₁ := hA₁ ⟨haA, disjoint_left.1 hn hL.left_mem⟩
    have hbM : b ∈ M₂ := hB₂ ⟨hbB, disjoint_left.1 hn hL.right_mem⟩
    have hLsub : L ⊆ M₁ ∪ M₂ := by
      rw [hM]
      exact fun y hy => ⟨mem_univ y, disjoint_left.1 hn hy⟩
    rcases isPreconnected_iff_subset_of_disjoint_closed.1 hL.isConnected.isPreconnected
        (closure M₁) (closure M₂) isClosed_closure isClosed_closure
        (hLsub.trans (union_subset_union subset_closure subset_closure)) (by
          ext y
          simp only [mem_inter_iff, mem_empty_iff_false, iff_false, not_and]
          intro hy hy₁ hy₂
          rcases hLsub hy with hy' | hy'
          · exact disjoint_left.1 h₂ hy' hy₂
          · exact disjoint_left.1 h₁ hy₁ hy') with hL₁ | hL₂
    · exact disjoint_left.1 h₁ (hL₁ hL.right_mem) hbM
    · exact disjoint_left.1 h₂ haM (hL₂ hL.left_mem)
  -- `U`: the union of the components of `R - C` that meet `A`; `V`: the rest of `R - C`.
  set U := ⋃ (x) (_ : x ∈ Dᶜ) (_ : (connectedComponentIn Dᶜ x ∩ A).Nonempty),
    connectedComponentIn Dᶜ x with hUdef
  have hUsub : U ⊆ Dᶜ := iUnion₂_subset fun x _ => iUnion_subset fun _ =>
    connectedComponentIn_subset _ _
  -- A point of `U` has its whole component in `U`.
  have hcompU : ∀ y ∈ U, connectedComponentIn Dᶜ y ⊆ U := by
    intro y hy
    simp only [hUdef, mem_iUnion] at hy
    obtain ⟨x, hx, hxA, hyx⟩ := hy
    rw [← connectedComponentIn_eq hyx]
    exact subset_iUnion₂_of_subset x hx (subset_iUnion_of_subset hxA subset_rfl)
  -- A point of `R - C` outside `U` has its whole component outside `U`.
  have hcompV : ∀ y ∈ Dᶜ \ U, Disjoint (connectedComponentIn Dᶜ y) U := by
    rintro y ⟨hyD, hyU⟩
    refine disjoint_left.2 fun z hzy hzU => hyU ?_
    exact hcompU z hzU (by rw [← connectedComponentIn_eq hzy]; exact mem_connectedComponentIn hyD)
  refine ⟨U, Dᶜ \ U, ?_, ?_, ?_, ?_, ?_⟩
  · rw [union_sdiff_cancel hUsub, ← compl_eq_univ_sdiff]
  · refine disjoint_right.2 fun y hy hyc => ?_
    obtain ⟨z, hzK, hzU⟩ := mem_closure_iff.1 hyc _ (hopen y) (mem_connectedComponentIn hy.1)
    exact disjoint_left.1 (hcompV y hy) hzK hzU
  · refine disjoint_left.2 fun y hy hyc => ?_
    have hyD : y ∈ Dᶜ := hUsub hy
    obtain ⟨z, hzK, hzV⟩ := mem_closure_iff.1 hyc _ (hopen y) (mem_connectedComponentIn hyD)
    exact hzV.2 (hcompU y hy hzK)
  · rintro x ⟨hxA, hxD⟩
    exact mem_iUnion₂.2 ⟨x, hxD, mem_iUnion.2 ⟨⟨x, mem_connectedComponentIn hxD, hxA⟩,
      mem_connectedComponentIn hxD⟩⟩
  · rintro x ⟨hxB, hxD⟩
    refine ⟨hxD, fun hxU => ?_⟩
    simp only [hUdef, mem_iUnion] at hxU
    obtain ⟨z, hz, hzA, hxz⟩ := hxU
    rw [connectedComponentIn_eq hxz] at hzA
    exact hkey x hxD hzA ⟨x, mem_connectedComponentIn hxD, hxB⟩

end Menger1927
