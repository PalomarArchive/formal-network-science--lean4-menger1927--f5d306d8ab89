module

public import ContinuumTheory
public import Mathlib.Topology.MetricSpace.Bounded

/-! # Part I: the system of continua, the ordinary curves `G_k`, and Satz ε (pp. 102-104)

For the proof of Satz β, Menger takes a compact space `K` all of whose points are regular, with
finitely many components, and finite sets `P` and `Q` in it, and forms:

* a system of continua `C_{i₁ ... i_k}` (`MengerSystem`): the continua of the first step cover `K`,
  meet pairwise in finite sets and contain at most one point of `P ∪ Q` each; each continuum of
  step `k - 1` is the union of finitely many continua of step `k`, which meet pairwise in finite
  sets; the largest diameter `d_k` of the continua of step `k` tends to `0`. The continua of step
  `k` are indexed by `Fin (m k)`, and each has a parent of step `k - 1` (`parent`): this is
  Menger's indexing `C_{i₁ ... i_k}` by sequences of indices.
* for every point `p` and step `k`, the union `C_k(p)` of the continua of step `k` containing `p`
  (`MengerSystem.star`);
* for every continuum `C` of step `k`, an ordinary curve `G ⊆ C` containing an arc between any two
  of the points of the boundary of `C` (the points it shares with the other continua of step `k`)
  and of the point of `P ∪ Q` in `C` (`OrdinarySubcurves`); their union is `G_k`.

Satz ε: a finite set separating `P` and `Q` in `G_k` gives, through the sets `C_k(s)`, a set
separating `P` and `Q` in `K`.
-/

@[expose] public section

open Set Topology Filter

namespace Menger1927

variable {X : Type*} [MetricSpace X]

/-- The system of continua of p. 102 for the finite set `F = P ∪ Q`. The continua of step `k + 1`
of the paper are `C k`, indexed by `Fin (m k)`. Menger's conditions:
1) the continua of the first step cover the space, meet pairwise in finite sets, and each contains
   at most one point of `F`;
2) each continuum of step `k` is the union of the continua of step `k + 1` whose parent it is, and
   any two continua of step `k + 1` meet in a finite set;
3) the largest diameter of the continua of step `k` tends to `0`. -/
structure MengerSystem (F : Set X) where
  /-- The number of continua of each step. -/
  m : ℕ → ℕ
  /-- The continua of each step. -/
  C : (k : ℕ) → Fin (m k) → Set X
  /-- The continuum of step `k` that a continuum of step `k + 1` belongs to. -/
  parent : (k : ℕ) → Fin (m (k + 1)) → Fin (m k)
  isCompact : ∀ k i, IsCompact (C k i)
  isConnected : ∀ k i, IsConnected (C k i)
  iUnion_zero : (⋃ i, C 0 i) = univ
  subsingleton_inter : ∀ i, (C 0 i ∩ F).Subsingleton
  finite_inter : ∀ k i j, i ≠ j → (C k i ∩ C k j).Finite
  subset_parent : ∀ k j, C (k + 1) j ⊆ C k (parent k j)
  eq_iUnion_children : ∀ k i, C k i = ⋃ (j) (_ : parent k j = i), C (k + 1) j
  tendsto_diam : Tendsto (fun k => ⨆ i, Metric.diam (C k i)) atTop (𝓝 0)

namespace MengerSystem

variable {F : Set X} (S : MengerSystem F)

/-- The largest diameter `d_k` of the continua of step `k`. -/
noncomputable def mesh (k : ℕ) : ℝ :=
  ⨆ i, Metric.diam (S.C k i)

/-- The boundary of a continuum of step `k`: the points it shares with the other continua of step
`k`. -/
def bd (k : ℕ) (i : Fin (S.m k)) : Set X :=
  S.C k i ∩ ⋃ (j) (_ : j ≠ i), S.C k j

/-- `C_k(p)`: the union of the continua of step `k` that contain `p` (p. 103). -/
def star (k : ℕ) (p : X) : Set X :=
  ⋃ (i) (_ : p ∈ S.C k i), S.C k i

end MengerSystem

/-- (`beta:system`, p. 102) "Nach kurventheoretischen Sätzen existiert sicher ein System ...": a
compact space all of whose points are regular, with finitely many components, has a system of
continua for every finite set `F`. -/
theorem exists_mengerSystem [CompactSpace X] (hreg : ∀ x : X, IsRegularPoint x)
    (hcomp : Finite (ConnectedComponents X)) {F : Set X} (hF : F.Finite) :
    Nonempty (MengerSystem F) := by
  sorry

/-- (`beta:closure-open`, p. 103) "Jedes der Kontinua `C_{i₁ ... i_k}` ist offenbar die
abgeschlossene Hülle einer in `K` offenen Menge, welche eine endliche Begrenzung besitzt, bestehend
aus den endlich vielen Punkten, die das Kontinuum mit den anderen Kontinua des `k`-ten Schrittes
gemein hat": the set `C \ bd C` of the points of `C` in no other continuum of its step is open, its
closure is `C` and its frontier is `bd C`. Menger's continua have more than one point; for a
one-point continuum the claim fails when another continuum of its step contains the point. -/
theorem MengerSystem.closure_open {F : Set X} (S : MengerSystem F) (k : ℕ) (i : Fin (S.m k))
    (hi : (S.C k i).Nontrivial) :
    IsOpen (S.C k i \ S.bd k i) ∧ closure (S.C k i \ S.bd k i) = S.C k i ∧
      frontier (S.C k i \ S.bd k i) = S.bd k i ∧ (S.bd k i).Finite := by
  sorry

/-- (`beta:Ck`, p. 103) "Jedem Punkt von `K` ist für jede natürliche Zahl `k` ein Kontinuum
`C_k(p)` zugeordnet, welches den Punkt `p` im Innern enthält und einen Durchmesser `< 2 d_k`
besitzt": `C_k(p)` is a neighbourhood of `p` of diameter at most `2 d_k`. Menger writes `< 2 d_k`;
the union of continua of diameter at most `d_k` through `p` has diameter at most `2 d_k`, and
`< 2 d_k` fails when two continua of largest diameter meet only in `p` with their far points at
distance `2 d_k`, so the statement reads `≤`. -/
theorem MengerSystem.star_mem_nhds_and_diam_le {F : Set X} (S : MengerSystem F) (k : ℕ) (p : X) :
    S.star k p ∈ 𝓝 p ∧ Metric.diam (S.star k p) ≤ 2 * S.mesh k := by
  sorry

/-- (`beta:ordinary-sub`, p. 103) "Ist nun irgend eine reguläre Kurve `R` und eine endliche
Teilmenge `E` von `R` gegeben, so existiert stets eine gewöhnliche Kurve `G ⊆ R`, welche zu je zwei
Punkten von `E` einen sie verbindenden Bogen enthält." -/
theorem exists_ordinaryCurve_joining (hX : IsRegularCurve X) {E : Set X} (hE : E.Finite) :
    ∃ G : Set X, IsOrdinaryCurve G ∧
      ∀ a ∈ E, ∀ b ∈ E, a ≠ b → ∃ A ⊆ G, IsArc A a b := by
  sorry

/-- The ordinary curves `G_{i₁ ... i_k}` of p. 103: for each continuum `C` of step `k`, an ordinary
curve `G ⊆ C` containing, between any two points of the boundary of `C` and of `F ∩ C`, an arc
joining them. -/
structure OrdinarySubcurves {F : Set X} (S : MengerSystem F) where
  /-- The ordinary curve chosen in each continuum. -/
  G : (k : ℕ) → Fin (S.m k) → Set X
  isOrdinaryCurve : ∀ k i, IsOrdinaryCurve (G k i)
  subset : ∀ k i, G k i ⊆ S.C k i
  joins : ∀ k i, ∀ a ∈ S.bd k i ∪ (F ∩ S.C k i), ∀ b ∈ S.bd k i ∪ (F ∩ S.C k i), a ≠ b →
    ∃ A ⊆ G k i, IsArc A a b

/-- `G_k`: the union of the ordinary curves of step `k`, together with the boundary points of the
continua of step `k` and the points of `F`. A continuum with two such points or more has them on
the arcs of its curve; a continuum with a single one may have an empty curve (Menger's condition is
then empty), and the point is taken into `G_k` all the same. -/
def OrdinarySubcurves.union {F : Set X} {S : MengerSystem F} (G : OrdinarySubcurves S) (k : ℕ) :
    Set X :=
  ⋃ i, (G.G k i ∪ S.bd k i ∪ (F ∩ S.C k i))

/-- **Satz ε** (`satz:epsilon`, p. 103). "Ist `S = {s₁, s₂, ..., s_r}` eine endliche Menge, welche
`P` und `Q` in `G_k` trennt, dann ist ... `C(S) = Σ C_k(s_i)` eine `P` und `Q` in `K` trennende
Menge." -/
theorem satz_epsilon {P Q : Set X} (S : MengerSystem (P ∪ Q)) (G : OrdinarySubcurves S) (k : ℕ)
    {T : Finset X} (hT : SeparatesIn (G.union k) T P Q) :
    SeparatesIn univ (⋃ s ∈ T, S.star k s) P Q := by
  sorry

end Menger1927
