module

public import Menger1927.Defs
public import ContinuumTheory

/-! # The definitions of the Challenge are those of the package

The Challenge restates, in the namespace `Menger1927.Spec` of `Menger1927.Defs`, the definitions of
`ContinuumTheory` that its statements use. Each restatement is the same definition as the
package's, and the equivalences and equalities below hold by `rfl`. The Solution proves the
Challenge's theorems from the library's through them. -/

@[expose] public section

universe u

namespace Menger1927.Spec

variable {X : Type u} [TopologicalSpace X]

theorem isArc_iff {A : Set X} {a b : X} : IsArc A a b ↔ _root_.IsArc A a b := Iff.rfl

theorem isLeg_iff {ι : Type*} {p : X} {L : ι → Set X} : IsLeg p L ↔ _root_.IsLeg p L := Iff.rfl

theorem separatesIn_iff {M E A B : Set X} : SeparatesIn M E A B ↔ _root_.SeparatesIn M E A B :=
  Iff.rfl

theorem isNPointConnected_iff {M A B : Set X} {n : ℕ} :
    IsNPointConnected M A B n ↔ _root_.IsNPointConnected M A B n := Iff.rfl

theorem orderLE_iff {x : X} {n : ℕ} : OrderLE x n ↔ _root_.OrderLE x n := Iff.rfl

theorem hasOrder_iff {x : X} {n : ℕ} : HasOrder x n ↔ _root_.HasOrder x n := Iff.rfl

theorem isRegularPoint_iff {x : X} : IsRegularPoint x ↔ _root_.IsRegularPoint x := Iff.rfl

theorem hasOrderOmega_iff {x : X} : HasOrderOmega x ↔ _root_.HasOrderOmega x := Iff.rfl

theorem isBranchPoint_iff {x : X} : IsBranchPoint x ↔ _root_.IsBranchPoint x := Iff.rfl

theorem orderLEENat_iff {x : X} {n : ℕ∞} : OrderLEENat x n ↔ _root_.OrderLEENat x n := Iff.rfl

theorem hasOrderENat_iff {x : X} {n : ℕ∞} : HasOrderENat x n ↔ _root_.HasOrderENat x n := Iff.rfl

theorem isCurve_iff : IsCurve X ↔ _root_.IsCurve X := Iff.rfl

theorem isRegularCurve_iff : IsRegularCurve X ↔ _root_.IsRegularCurve X := Iff.rfl

theorem isOrdinaryCurve_iff {K : Set X} : IsOrdinaryCurve K ↔ _root_.IsOrdinaryCurve K := Iff.rfl

theorem containsCircle_iff : ContainsCircle X ↔ _root_.ContainsCircle X := Iff.rfl

theorem isTreeCurve_iff : IsTreeCurve X ↔ _root_.IsTreeCurve X := Iff.rfl

theorem isIntervalImage_iff : IsIntervalImage X ↔ _root_.IsIntervalImage X := Iff.rfl

theorem isFσ_iff {s : Set X} : IsFσ s ↔ _root_.IsFσ s := Iff.rfl

theorem transfiniteDerivedSet_eq (M : Set X) (α : Ordinal.{u}) :
    transfiniteDerivedSet M α = _root_.transfiniteDerivedSet M α := rfl

theorem genusLE_iff {x : X} {α : Ordinal.{u}} : GenusLE x α ↔ _root_.GenusLE x α := Iff.rfl

theorem genus_eq (x : X) : genus x = _root_.genus x := rfl

theorem derivedFrontierLE_iff {x : X} {β : Ordinal.{u}} {n : ℕ} :
    DerivedFrontierLE x β n ↔ _root_.DerivedFrontierLE x β n := Iff.rfl

theorem hasType_iff {x : X} {α : Ordinal.{u}} {n : ℕ∞} : HasType x α n ↔ _root_.HasType x α n :=
  Iff.rfl

end Menger1927.Spec
