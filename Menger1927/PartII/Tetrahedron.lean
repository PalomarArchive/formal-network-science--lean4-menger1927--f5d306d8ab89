module

public import Menger1927.PartII.Defs

/-! # Part II (pp. 107-108): the tetrahedral curve

The paper proposes, as a candidate for a universal curve of a special kind in `ℝ³`, the following
spatial analogue of Sierpiński's triangle curve: a regular tetrahedron with sides of length `1` is
the union of an octahedron with sides of length `1 / 2` and of four tetrahedra with sides of length
`1 / 2`; remove the inside of the octahedron, repeat in each of the four remaining tetrahedra, and
so on. The set obtained is `tetrahedralCurve`. The inside of the octahedron is taken relative to the
tetrahedron, in which the construction takes place: removing it leaves exactly the four corner
tetrahedra. Taken in `ℝ³`, it would leave the four faces of the octahedron that lie in the faces of
the tetrahedron, and the set obtained would be two-dimensional (see the docstring of
`tetrahedralCurve`).

* `tetrahedron_eq_union` (`II:tetra-split`): the decomposition of the tetrahedron.
* `tetrahedralCurve_order_six` (`II:tetrahedron`): the tetrahedral curve is a curve of order six.
* `tetrahedralCurve_decomposition` (`II:tetra-decomp`, footnote 1 of p. 108): every regular curve
  that embeds in the tetrahedral curve is, for every `ε > 0`, the union of finitely many continua of
  diameter less than `ε`, any two of which meet in at most one point.
-/

@[expose] public section

open Set Topology

namespace Menger1927

/-- (`II:tetra-split`, p. 107) "Jedes Tetraeder, dessen Seiten die Länge `1` haben, ist Summe von
einem Oktaeder, dessen Seiten die Länge `1/2` haben und von vier Tetraedern, deren Seiten die
Länge `1/2` haben": the sides of `tetrahedron` have length `1`, the sides of the inscribed
octahedron (between midpoints of edges with a common vertex) have length `1 / 2`, and the
tetrahedron is the union of the octahedron and of the four tetrahedra of the first step, each the
image of the tetrahedron under a homothety of ratio `1 / 2`. -/
theorem tetrahedron_eq_union :
    (∀ i j, i ≠ j → dist (tetraVertex i) (tetraVertex j) = 1) ∧
      (∀ i j k, i ≠ j → j ≠ k → i ≠ k →
        dist (midpoint ℝ (tetraVertex i) (tetraVertex j))
          (midpoint ℝ (tetraVertex i) (tetraVertex k)) = 1 / 2) ∧
      tetrahedron = tetraOctahedron ∪ ⋃ i : Fin 4, tetraPiece ![i] := by
  sorry

/-- (`II:tetrahedron`, p. 108) "Es entsteht eine Kurve sechster Ordnung": the tetrahedral curve is
a curve, all of whose points are of order at most `6`, and some of whose points are of order `6`.
"Kurve sechster Ordnung" is read as a curve of order exactly six: of order at most six (p. 97) and
not of order at most five. -/
theorem tetrahedralCurve_order_six :
    IsCurve tetrahedralCurve ∧ (∀ x : tetrahedralCurve, OrderLE x 6) ∧
      ∃ x : tetrahedralCurve, HasOrder x 6 := by
  sorry

/-- (`II:tetra-decomp`, p. 108, footnote 1) "Alle reguläre Kurven, welche in eine Kurve der
geschilderten Art oder in eine ähnliche Kurve einbettbar sind, haben die Eigenschaft, dass sie in
endlich viele beliebig kleine Kontinua zerlegbar sind, die zu je zweien höchstens einen Punkt
gemein haben": every regular curve `K` that has a topological embedding into the tetrahedral curve
is, for every `ε > 0`, the union of finitely many continua (compact connected subsets) of diameter
less than `ε`, any two of which meet in at most one point. The statement covers the tetrahedral
curve; "eine ähnliche Kurve" (a similar curve) is not made precise in the paper. -/
theorem tetrahedralCurve_decomposition {K : Type*} [MetricSpace K] (hK : IsRegularCurve K)
    (hemb : ∃ f : K → tetrahedralCurve, IsEmbedding f) {ε : ℝ} (hε : 0 < ε) :
    ∃ 𝒞 : Finset (Set K), (∀ C ∈ 𝒞, IsCompact C ∧ IsConnected C ∧ Metric.diam C < ε) ∧
      ⋃₀ (𝒞 : Set (Set K)) = univ ∧
      (𝒞 : Set (Set K)).Pairwise fun C D => (C ∩ D).Subsingleton := by
  sorry

end Menger1927
