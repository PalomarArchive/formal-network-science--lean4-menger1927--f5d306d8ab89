module

public import ContinuumTheory

/-! # Part I, Satz γ (pp. 100-101)

In a locally connected compact space with finitely many components, the intersection of a nested
sequence of closed sets, each separating two closed sets `A` and `B`, separates them too.
-/

@[expose] public section

open Set Topology

namespace Menger1927

variable {X : Type*} [MetricSpace X]

/-- **Satz γ** (`satz:gamma`, p. 100). "Ist `R` ein im kleinen zusammenhängender kompakter Raum
mit endlich vielen Komponenten und ist `{C_n}` eine Folge von ineinandergeschachtelten
abgeschlossenen Mengen, deren jede die beiden abgeschlossenen Mengen `A` und `B` trennt, dann
werden `A` und `B` auch durch die Menge `C = ∏ C_n` getrennt." -/
theorem satz_gamma [CompactSpace X] [LocallyConnectedSpace X]
    (hcomp : Finite (ConnectedComponents X)) {A B : Set X} (hA : IsClosed A) (hB : IsClosed B)
    {C : ℕ → Set X} (hC : ∀ n, IsClosed (C n)) (hCanti : Antitone C)
    (hsep : ∀ n, SeparatesIn univ (C n) A B) : SeparatesIn univ (⋂ n, C n) A B := by
  sorry

end Menger1927
