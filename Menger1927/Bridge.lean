module

public import Menger1927.Defs
public import ContinuumTheory

/-! # The definitions of the Challenge are those of the package

The Challenge restates, in `Menger1927.Defs`, the definitions of `ContinuumTheory` that its
statements use; each restatement is the same definition, and the equivalences below hold by `rfl`.
-/

@[expose] public section

namespace Menger1927

variable {X : Type*} [TopologicalSpace X]

theorem isArc_iff {A : Set X} {a b : X} : Menger1927.IsArc A a b ↔ _root_.IsArc A a b := Iff.rfl

theorem isLeg_iff {ι : Type*} {p : X} {L : ι → Set X} :
    Menger1927.IsLeg p L ↔ _root_.IsLeg p L := Iff.rfl

theorem separatesIn_iff {M E A B : Set X} :
    Menger1927.SeparatesIn M E A B ↔ _root_.SeparatesIn M E A B := Iff.rfl

theorem isNPointConnected_iff {M A B : Set X} {n : ℕ} :
    Menger1927.IsNPointConnected M A B n ↔ _root_.IsNPointConnected M A B n := Iff.rfl

theorem orderLE_iff {x : X} {n : ℕ} : Menger1927.OrderLE x n ↔ _root_.OrderLE x n := Iff.rfl

theorem hasOrder_iff {x : X} {n : ℕ} : Menger1927.HasOrder x n ↔ _root_.HasOrder x n := Iff.rfl

theorem isRegularPoint_iff {x : X} : Menger1927.IsRegularPoint x ↔ _root_.IsRegularPoint x :=
  Iff.rfl

theorem hasOrderOmega_iff {x : X} : Menger1927.HasOrderOmega x ↔ _root_.HasOrderOmega x := Iff.rfl

theorem isCurve_iff : Menger1927.IsCurve X ↔ _root_.IsCurve X := Iff.rfl

theorem isRegularCurve_iff : Menger1927.IsRegularCurve X ↔ _root_.IsRegularCurve X := Iff.rfl

theorem isOrdinaryCurve_iff {K : Set X} :
    Menger1927.IsOrdinaryCurve K ↔ _root_.IsOrdinaryCurve K := Iff.rfl

end Menger1927
