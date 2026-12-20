module

public import Menger1927.PartI.Setup

/-! # Part I, Satz α and the sets `R_k` (pp. 99-100)

For the sequence of neighbourhoods `U k` of a point `p` of a regular curve (`IsMengerSequence`),
with frontiers `B_k` of `n k` points:

* `isClosed_annulus`, `isCompact_annulus`, `annulus_isRegularPoint`,
  `finite_connectedComponents_annulus` (`I:Rk-closed`, `I:Rk-compact`, `I:Rk-regular`,
  `I:Rk-components`): `R_k = closure (U k) \ U (k + 1)` is closed,
  compact, regular in itself, with finitely many components;
* `isOpen_connectedComponentIn_annulus` (`I:Rk-open-comp`): the components of `R_k - E` are open in
  `R_k` for every closed `E`;
* `nbhd_of_separating` (`I:Rk-nbhd`): for a closed `E` separating `B_k` and `B_{k+1}` in `R_k`,
  `U (k + 1)` together with the components of `R_k - E` that meet `B_{k+1}` is a neighbourhood of
  `p` inside `U k` whose frontier lies in `E`;
* `annulus_nPointConnected` (`I:Rk-conn`): `R_k` is `n k`-point connected between `B_k` and
  `B_{k+1}`;
* `satz_alpha`: `R_k` contains `n k` pairwise disjoint arcs joining `B_k` and `B_{k+1}`.
-/

@[expose] public section

open Set Topology

namespace Menger1927

variable {X : Type*} [MetricSpace X]

/-- (`I:Rk-closed`, p. 99) "Sie ist in `R` abgeschlossen". -/
theorem isClosed_annulus (U : ℕ → Set X) (hU : ∀ k, IsOpen (U k)) (k : ℕ) :
    IsClosed (annulus U k) := by
  sorry

/-- (`I:Rk-compact`, p. 99) "... also, in sich betrachtet, ein ... kompakter Raum". -/
theorem isCompact_annulus [CompactSpace X] (U : ℕ → Set X) (hU : ∀ k, IsOpen (U k)) (k : ℕ) :
    IsCompact (annulus U k) := by
  sorry

/-- (`I:Rk-regular`, p. 99) "... ein regulär eindimensionaler (d. h. nur reguläre Punkte enthaltender)
... Raum": every point of `R_k` is regular in `R_k`. -/
theorem annulus_isRegularPoint (hX : IsRegularCurve X) (U : ℕ → Set X) (k : ℕ) :
    ∀ x : annulus U k, IsRegularPoint x := by
  sorry

/-- (`I:Rk-components`, p. 99) "... und besitzt nur endlich viele Komponenten." -/
theorem finite_connectedComponents_annulus (hX : IsRegularCurve X) {p : X} {U : ℕ → Set X}
    {n : ℕ → ℕ} (hU : IsMengerSequence p U n) (k : ℕ) :
    Finite (ConnectedComponents (annulus U k)) := by
  sorry

/-- (`I:Rk-open-comp`, p. 100) "Die Komponenten der Menge `R_k - E` sind wegen des Zusammenhanges
im kleinen von `R` und der endlichen Komponentenzahl von `R_k` nach einem bekannten Satz in `R_k`
offen." -/
theorem isOpen_connectedComponentIn_annulus (hX : IsRegularCurve X) {p : X} {U : ℕ → Set X}
    {n : ℕ → ℕ} (hU : IsMengerSequence p U n) (k : ℕ) {E : Set X} (hE : IsClosed E) (x : X) :
    IsOpen ((↑) ⁻¹' connectedComponentIn (annulus U k \ E) x : Set (annulus U k)) := by
  sorry

/-- (`I:Rk-nbhd`, p. 100) "Betrachten wir die Summe von `U_{k+1}(p)` und allen jenen Komponenten
der Menge `R_k - E`, welche Punkte mit `B_{k+1}` gemein haben! Man sieht leicht ein, dass diese
Summe eine Umgebung `U(p) ⊆ U_k(p)` ist, deren Begrenzung `B` Teil von `E` ist." Here `E` is a
closed set separating `B_k` and `B_{k+1}` in `R_k`. -/
theorem nbhd_of_separating (hX : IsRegularCurve X) {p : X} {U : ℕ → Set X} {n : ℕ → ℕ}
    (hU : IsMengerSequence p U n) (k : ℕ) {E : Set X} (hE : IsClosed E)
    (hsep : SeparatesIn (annulus U k) E (frontier (U k)) (frontier (U (k + 1)))) :
    let W := U (k + 1) ∪ ⋃ (x) (_ : x ∈ annulus U k \ E)
      (_ : (connectedComponentIn (annulus U k \ E) x ∩ frontier (U (k + 1))).Nonempty),
      connectedComponentIn (annulus U k \ E) x
    IsOpen W ∧ p ∈ W ∧ W ⊆ U k ∧ frontier W ⊆ E := by
  sorry

/-- (`I:Rk-conn`, p. 100) "Für jedes `k` ist dann also die Menge `R_k` zwischen `B_k` und
`B_{k+1}` `n_k`-punktig zusammenhängend." -/
theorem annulus_nPointConnected (hX : IsRegularCurve X) {p : X} {U : ℕ → Set X} {n : ℕ → ℕ}
    (hU : IsMengerSequence p U n) (k : ℕ) :
    IsNPointConnected (annulus U k) (frontier (U k)) (frontier (U (k + 1))) (n k) := by
  sorry

/-- **Satz α** (`satz:alpha`, p. 99). "Für jedes `k` enthält die abgeschlossene Menge
`R_k = Ū_k(p) - U_{k+1}(p)` `n_k` paarweise fremde Bögen, von denen jeder einen Punkt von `B_k`
und einen Punkt von `B_{k+1}` verbindet." -/
theorem satz_alpha (hX : IsRegularCurve X) {p : X} {U : ℕ → Set X} {n : ℕ → ℕ}
    (hU : IsMengerSequence p U n) (k : ℕ) :
    ∃ A : Fin (n k) → Set X, (∀ i, A i ⊆ annulus U k ∧
      ∃ a ∈ frontier (U k), ∃ b ∈ frontier (U (k + 1)), IsArc (A i) a b) ∧
      Pairwise (fun i j => Disjoint (A i) (A j)) := by
  sorry

end Menger1927
