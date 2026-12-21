module

public import Mathlib.Data.Set.Card
public import Mathlib.SetTheory.Cardinal.ENat

/-! # Injections between countable sets, from their numbers of elements

* `Set.exists_injOn_of_encard_le`: a countable set with at most as many elements as `t`, counted in
  `ℕ∞`, has an injection into `t`, which is onto `t` when `t` is countable and the two numbers
  agree. -/

@[expose] public section

open Cardinal

universe u v

/-- A countable set `s` with at most as many elements as `t`, counted in `ℕ∞`, has an injection into
`t`, which is onto `t` when `t` is countable and has at most as many elements as `s`. -/
theorem Set.exists_injOn_of_encard_le {α : Type u} {β : Type v} [Nonempty β] {s : Set α} {t : Set β}
    (hs : s.Countable) (h : s.encard ≤ t.encard) : ∃ f : α → β, Set.MapsTo f s t ∧ Set.InjOn f s ∧
      (t.Countable → t.encard ≤ s.encard → Set.SurjOn f s t) := by
  have key : ∀ e : s ↪ t, ∃ f : α → β, (∀ a : s, f a = e a) ∧ Set.MapsTo f s t ∧ Set.InjOn f s := by
    intro e
    have hf : ∀ a : s, Function.extend Subtype.val (fun a : s => (e a : β))
        (fun _ => Classical.arbitrary β) a = e a := fun a =>
      Subtype.val_injective.extend_apply _ _ a
    refine ⟨_, hf, fun a ha => ?_, fun a ha b hb hab => ?_⟩
    · exact hf ⟨a, ha⟩ ▸ (e ⟨a, ha⟩).2
    · exact congrArg Subtype.val (e.injective (Subtype.val_injective
        ((hf ⟨a, ha⟩).symm.trans (hab.trans (hf ⟨b, hb⟩)))))
  have hs' : lift.{v} #s ≤ ℵ₀ := by
    rw [lift_le_aleph0]
    exact mk_le_aleph0_iff.2 hs.to_subtype
  have hse : toENat (lift.{v} #s) = s.encard := by
    rw [toENat_lift]
    rfl
  have hte : toENat (lift.{u} #t) = t.encard := by
    rw [toENat_lift]
    rfl
  rw [← hse, ← hte] at h ⊢
  by_cases ht : t.Countable ∧ toENat (lift.{u} #t) ≤ toENat (lift.{v} #s)
  · have ht' : lift.{u} #t ≤ ℵ₀ := by
      rw [lift_le_aleph0]
      exact mk_le_aleph0_iff.2 ht.1.to_subtype
    obtain ⟨e⟩ := lift_mk_eq'.1 ((toENat_eq_iff_of_le_aleph0 hs' ht').1 (h.antisymm ht.2))
    obtain ⟨f, hf, hf₁, hf₂⟩ := key e.toEmbedding
    refine ⟨f, hf₁, hf₂, fun _ _ b hb => ⟨e.symm ⟨b, hb⟩, (e.symm ⟨b, hb⟩).2, ?_⟩⟩
    rw [hf]
    simp
  · obtain ⟨e⟩ := lift_mk_le'.1 ((toENat_le_iff_of_le_aleph0 hs').1 h)
    obtain ⟨f, -, hf₁, hf₂⟩ := key e
    exact ⟨f, hf₁, hf₂, fun h₁ h₂ => absurd ⟨h₁, h₂⟩ ht⟩
