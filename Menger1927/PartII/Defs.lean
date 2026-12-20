module

public import ContinuumTheory.Arc.Defs
public import ContinuumTheory.Curve.Defs
public import ContinuumTheory.Order.Semiregular
public import ContinuumTheory.Dendrite.Defs
public import ContinuumTheory.Continuum.Defs
public import ContinuumTheory.Order.Defs
public import Menger1927.External.Moore1925.Decomposition
public import Mathlib.Analysis.Complex.Circle
public import Mathlib.Analysis.Convex.Hull
public import Mathlib.Analysis.Convex.Segment
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.LinearAlgebra.AffineSpace.AffineSubspace.Defs
public import Mathlib.LinearAlgebra.AffineSpace.Independent
public import Mathlib.LinearAlgebra.AffineSpace.Midpoint
public import Mathlib.Topology.MetricSpace.Bounded
public import Mathlib.Topology.UnitInterval

/-! # Part II (pp. 105-111): the paper's objects, and general notions

## General notions

The general notions that Part II uses are in the package `ContinuumTheory`: `ContainsCircle` and
`IsTreeCurve` (`ContinuumTheory.Dendrite.Defs`), `IsIntervalImage` and `IsSemicontinuum`
(`ContinuumTheory.Continuum.Defs`), `IsSemiregularPoint`, `OrderLEENat` and `HasOrderENat`
(`ContinuumTheory.Order.Semiregular`).

## The paper's objects (namespace `Menger1927`)

* `ternaryCube w`: the closed cube of side `3⁻ⁿ` with address `w` in the `n`-th ternary
  subdivision of the unit cube of `ℝ^d`.
* The sponge (p. 106): `spongeDigits`, `spongeCubes n` (the cubes of the `n`-th step),
  `spongeStep n` (Menger's `I_n`), `mengerSponge` (`∏_{n ≥ 1} I_n`), and `unitCubeEdges`; the
  construction as the paper describes it, by removing and adding back (`spongeStepPaper n`, with
  `spongeAddressesPaper n`, `spongeRemoved n` and the edges `ternaryCubeEdges w` of a cube).
* The carpet (pp. 106-107): `carpetDigits`, `carpetSquares n`, `carpetStep n`,
  `sierpinskiCarpet`; the construction as the paper describes it (`carpetStepPaper n`, with
  `carpetAddressesPaper n`); the set `M` of p. 107 (`carpetM`), the squares removed to form it
  (`carpetRemovedSquares`), the decomposition of the open square into the points of `M` and those
  squares (`carpetDecomposition`), and the points of its decomposition space that are squares
  (`carpetSquareClasses`).
* The tetrahedral curve (pp. 107-108): `tetraVertex`, `tetrahedron`, `tetraOctahedron`,
  `tetraPiece w`, `tetraStep n`, `tetrahedralCurve`.
* The trees `B_n` (pp. 108-109): `IsMSet` (the conditions on the choices that make one set
  `m_n(S, D)`), `IsTreeSystem` (the choices that make `B_n`), `treeStep` (`m_n^k S`), `treeG`
  (`G_n`) and `treeB` (`B_n`).
-/

@[expose] public section

open Set Topology Filter

local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)
local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)

namespace Menger1927

/-! ## The ternary subdivision of the unit cube (pp. 106-107) -/

/-- The coordinate `i` of the lower corner of the cube with address `w` in the `n`-th ternary
subdivision of the unit cube of `ℝ^d`: `∑_{k < n} w k i / 3^(k+1)`. -/
noncomputable def ternaryCorner {d n : ℕ} (w : Fin n → Fin d → Fin 3) (i : Fin d) : ℝ :=
  ∑ k : Fin n, ((w k i : ℕ) : ℝ) / 3 ^ ((k : ℕ) + 1)

/-- The closed cube of side `3⁻ⁿ` with address `w` in the `n`-th ternary subdivision of the unit
cube `[0, 1]^d`: the product of the intervals `[c i, c i + 3⁻ⁿ]`, `c = ternaryCorner w`. The entry
`w k ∈ {0, 1, 2}^d` of the address chooses one of the `3^d` subcubes of side `3^-(k+1)` of the cube
of the address `w 0, …, w (k - 1)`; the empty address gives the unit cube. -/
def ternaryCube {d n : ℕ} (w : Fin n → Fin d → Fin 3) : Set (EuclideanSpace ℝ (Fin d)) :=
  {x | ∀ i, ternaryCorner w i ≤ x i ∧ x i ≤ ternaryCorner w i + (3 ^ n : ℝ)⁻¹}

/-! ## The sponge (p. 106) -/

/-- The digits of the subcubes kept at each step of the construction of p. 106: the triples
`d ∈ {0, 1, 2}³` with at most one coordinate equal to `1`. The subcube `ternaryCube ![d]` of the
unit cube meets an edge of the unit cube exactly when at most one coordinate of `d` is `1`
(`spongeDigits_iff` in `Menger1927.PartII.Sponge`): the subcubes removed, Menger's seven inner
cubes, are those disjoint from the edges. The same rule applied inside each kept cube is the
repetition of the construction in it. -/
def spongeDigits : Finset (Fin 3 → Fin 3) :=
  Finset.univ.filter fun d => (Finset.univ.filter fun i => d i = 1).card ≤ 1

/-- The edges of the unit cube `[0, 1]³`: its points with at least two coordinates equal to `0`
or `1`. -/
def unitCubeEdges : Set ℝ³ :=
  {x | (∀ i, 0 ≤ x i ∧ x i ≤ 1) ∧ ∃ i j, i ≠ j ∧ (x i = 0 ∨ x i = 1) ∧ (x j = 0 ∨ x j = 1)}

/-- The cubes of the `n`-th step of the construction of p. 106: the cubes of side `3⁻ⁿ` whose
address has all its digits in `spongeDigits`. -/
def spongeCubes (n : ℕ) : Set (Set ℝ³) :=
  {C | ∃ w : Fin n → Fin 3 → Fin 3, (∀ k, w k ∈ spongeDigits) ∧ C = ternaryCube w}

/-- Menger's `I_n` (p. 106): the union of the cubes of the `n`-th step. Removing the seven inner
closed cubes from a cube and adding back the parts of the boundaries of the twenty others that were
removed leaves the union of those twenty closed cubes (`spongeStepPaper_eq` in
`Menger1927.PartII.Sponge`). -/
def spongeStep (n : ℕ) : Set ℝ³ :=
  ⋃₀ spongeCubes n

/-- The edges of the cube `ternaryCube w` of `ℝ³`: its points with at least two coordinates at an
end of the cube's side. -/
def ternaryCubeEdges {n : ℕ} (w : Fin n → Fin 3 → Fin 3) : Set ℝ³ :=
  {x | x ∈ ternaryCube w ∧ ∃ i j, i ≠ j ∧
    (x i = ternaryCorner w i ∨ x i = ternaryCorner w i + (3 ^ n : ℝ)⁻¹) ∧
    (x j = ternaryCorner w j ∨ x j = ternaryCorner w j + (3 ^ n : ℝ)⁻¹)}

/-- The addresses of the cubes of the `n`-th step of the construction of p. 106, as the paper
describes it: the unit cube at the start; at each step, each cube is divided into its `27`
subcubes, those disjoint from its edges (*die 7 inneren Würfel*) are removed, and the others are
the cubes of the next step. -/
def spongeAddressesPaper : (n : ℕ) → Set (Fin n → Fin 3 → Fin 3)
  | 0 => univ
  | n + 1 => {v | Fin.init v ∈ spongeAddressesPaper n ∧
      ¬ Disjoint (ternaryCube v) (ternaryCubeEdges (Fin.init v))}

/-- What the step `n + 1` of the construction of p. 106 removes: the inner subcubes of the cubes of
the `n`-th step, those disjoint from the edges of their cube, closed (*nebst ihren
Begrenzungen*). -/
def spongeRemoved (n : ℕ) : Set ℝ³ :=
  ⋃ (v : Fin (n + 1) → Fin 3 → Fin 3) (_ : Fin.init v ∈ spongeAddressesPaper n)
    (_ : Disjoint (ternaryCube v) (ternaryCubeEdges (Fin.init v))), ternaryCube v

/-- Menger's `I_n` as the construction of p. 106 makes it: the unit cube `W` at the start; at the
step `n + 1`, the inner subcubes of the cubes of the `n`-th step are removed with their boundaries
("nebst ihren Begrenzungen tilgen wir"), and each of the other subcubes gets back its boundary as
far as it was removed ("Zu jedem der 20 nicht getilgten Teilwürfel nehmen wir seine Begrenzung,
soweit sie getilgt wurde, wieder hinzu"). -/
def spongeStepPaper : ℕ → Set ℝ³
  | 0 => {x | ∀ i, 0 ≤ x i ∧ x i ≤ 1}
  | n + 1 => (spongeStepPaper n \ spongeRemoved n) ∪
      ⋃ v ∈ spongeAddressesPaper (n + 1), frontier (ternaryCube v) ∩ spongeRemoved n

/-- The sponge `∏_{n=1}^∞ I_n` of p. 106 (Menger's universal curve, now called the Menger sponge):
the intersection of the sets `I_n`, `n ≥ 1`. -/
def mengerSponge : Set ℝ³ :=
  ⋂ n : ℕ, spongeStep (n + 1)

/-! ## The carpet and the set `M` (pp. 106-107) -/

/-- The digits of the squares kept at each step of Sierpiński's construction (p. 106): every
`d ∈ {0, 1, 2}²` but `(1, 1)`, the digits of the innermost of the nine subsquares, the one
disjoint from the boundary of the square. -/
def carpetDigits : Finset (Fin 2 → Fin 3) :=
  Finset.univ.filter fun d => d ≠ fun _ => 1

/-- The squares of the `n`-th step of Sierpiński's construction: the closed squares of side `3⁻ⁿ`
whose address has all its digits in `carpetDigits`. -/
def carpetSquares (n : ℕ) : Set (Set ℝ²) :=
  {C | ∃ w : Fin n → Fin 2 → Fin 3, (∀ k, w k ∈ carpetDigits) ∧ C = ternaryCube w}

/-- The union of the squares of the `n`-th step. Removing the open innermost subsquare (*ohne
seine Begrenzung*) from a closed square leaves the union of the eight other closed subsquares
(`carpetStepPaper_eq` in `Menger1927.PartII.Carpet`). -/
def carpetStep (n : ℕ) : Set ℝ² :=
  ⋃₀ carpetSquares n

/-- The addresses of the squares of the `n`-th step of Sierpiński's construction, as the paper
describes it (p. 106): the unit square at the start; at each step, each square is divided into its
`9` subsquares, the innermost, "jenes, welches zum Rand des Ausgangsquadrates fremd ist", is
removed, and the other `8` are the squares of the next step. -/
def carpetAddressesPaper : (n : ℕ) → Set (Fin n → Fin 2 → Fin 3)
  | 0 => univ
  | n + 1 => {v | Fin.init v ∈ carpetAddressesPaper n ∧
      ¬ Disjoint (ternaryCube v) (frontier (ternaryCube (Fin.init v)))}

/-- The set that Sierpiński's construction leaves after `n` steps, as the paper describes it
(p. 106): the unit square, from which the step `n + 1` removes the innermost subsquare of each
square of the `n`-th step without its boundary (*ohne seine Begrenzung*), that is, its
interior. -/
def carpetStepPaper : ℕ → Set ℝ²
  | 0 => {x | ∀ i, 0 ≤ x i ∧ x i ≤ 1}
  | n + 1 => carpetStepPaper n \
      ⋃ (v : Fin (n + 1) → Fin 2 → Fin 3) (_ : Fin.init v ∈ carpetAddressesPaper n)
        (_ : Disjoint (ternaryCube v) (frontier (ternaryCube (Fin.init v)))),
        interior (ternaryCube v)

/-- Sierpiński's curve of p. 106 (now called the Sierpiński carpet): the unit square from which the
open innermost subsquare is removed, then the same in each of the eight remaining squares, and so
on; the intersection of the sets `carpetStep n`, `n ≥ 1`. -/
def sierpinskiCarpet : Set ℝ² :=
  ⋂ n : ℕ, carpetStep (n + 1)

/-- The boundary of the unit square `[0, 1]²`: its points with a coordinate equal to `0` or `1`. -/
def unitSquareBoundary : Set ℝ² :=
  {x | (∀ i, 0 ≤ x i ∧ x i ≤ 1) ∧ ∃ i, x i = 0 ∨ x i = 1}

/-- The open unit square `(0, 1)²`. -/
def openUnitSquare : Set ℝ² :=
  {x | ∀ i, 0 < x i ∧ x i < 1}

/-- The closed squares removed to form the set `M` of p. 107: for each square of each step of
Sierpiński's construction (of address `w`), its closed innermost ninth (of address `w` followed by
`(1, 1)`). -/
def carpetRemovedSquares : Set (Set ℝ²) :=
  {Q | ∃ (n : ℕ) (w : Fin n → Fin 2 → Fin 3), (∀ k, w k ∈ carpetDigits) ∧
    Q = ternaryCube (Fin.snoc (α := fun _ => Fin 2 → Fin 3) w (fun _ => 1))}

/-- The `G_δ` set `M` of p. 107: what is left of the open unit square when its innermost ninth is
removed with its boundary (*nebst seiner Begrenzung*), then the innermost ninth with its boundary
of each of the eight remaining squares, and so on. -/
def carpetM : Set ℝ² :=
  openUnitSquare \ ⋃₀ carpetRemovedSquares

/-- The decomposition of the open unit square of p. 107: "die Punkte des offenen Quadrates
zusammen mit den abgeschlossenen Teilquadraten, die zur Bildung von `M` aus dem Quadrat getilgt
wurden". Its members are the removed closed squares and the singletons of the points of `M`, as
subsets of the open square. -/
def carpetDecomposition : Set (Set openUnitSquare) :=
  {D | ∃ Q ∈ carpetRemovedSquares, D = Subtype.val ⁻¹' Q} ∪
    {D | ∃ x : openUnitSquare, (x : ℝ²) ∈ carpetM ∧ D = {x}}

/-- The points of the decomposition space of `carpetDecomposition` (Moore's space whose points are
its members, `External.Moore1925.DecompositionSpace`) that are removed squares: the countable set
onto which, in the paper, a homeomorphism of that space onto the plane maps "die abzählbar vielen
Quadrate des Komplements von `M`". -/
def carpetSquareClasses : Set (External.Moore1925.DecompositionSpace carpetDecomposition) :=
  External.Moore1925.DecompositionSpace.mk carpetDecomposition ''
    {x | (x : ℝ²) ∈ ⋃₀ carpetRemovedSquares}

/-! ## The tetrahedral curve (pp. 107-108) -/

/-- The vertices of a regular tetrahedron with sides of length `1`:
`(1, 1, 1)`, `(1, -1, -1)`, `(-1, 1, -1)` and `(-1, -1, 1)`, scaled by `1 / (2 √2)`. -/
noncomputable def tetraVertex : Fin 4 → ℝ³ :=
  ![(2 * Real.sqrt 2)⁻¹ • !₂[1, 1, 1], (2 * Real.sqrt 2)⁻¹ • !₂[1, -1, -1],
    (2 * Real.sqrt 2)⁻¹ • !₂[-1, 1, -1], (2 * Real.sqrt 2)⁻¹ • !₂[-1, -1, 1]]

/-- The regular tetrahedron with sides of length `1` (a solid): the convex hull of its
vertices. -/
noncomputable def tetrahedron : Set ℝ³ :=
  convexHull ℝ (range tetraVertex)

/-- The octahedron inscribed in `tetrahedron` (p. 107): the convex hull of the midpoints of its
edges. Its sides have length `1 / 2`. -/
noncomputable def tetraOctahedron : Set ℝ³ :=
  convexHull ℝ {x | ∃ i j, i ≠ j ∧ x = midpoint ℝ (tetraVertex i) (tetraVertex j)}

/-- The tetrahedron of the `n`-th step with address `w`: the image of `tetrahedron` under
`h_{w 0} ∘ ⋯ ∘ h_{w (n-1)}`, where `h_i x = (x + v_i) / 2` maps `tetrahedron` onto its corner
tetrahedron at the vertex `v_i`, with sides of length `1 / 2`. The composite is
`x ↦ 2⁻ⁿ x + ∑_{k < n} 2^-(k+1) v_{w k}`. -/
noncomputable def tetraPiece {n : ℕ} (w : Fin n → Fin 4) : Set ℝ³ :=
  (fun x => (2 ^ n : ℝ)⁻¹ • x + ∑ k : Fin n, (2 ^ ((k : ℕ) + 1) : ℝ)⁻¹ • tetraVertex (w k)) ''
    tetrahedron

/-- The union of the tetrahedra of the `n`-th step. -/
noncomputable def tetraStep (n : ℕ) : Set ℝ³ :=
  ⋃ w : Fin n → Fin 4, tetraPiece w

/-- The tetrahedral curve of pp. 107-108 (now called the Sierpiński tetrahedron): the
intersection of the sets `tetraStep n`. The paper removes from the tetrahedron "das Innere dieses
eingeschriebenen Oktaeders" and repeats this in each of the four remaining tetrahedra. The interior
can be read in two ways. Taken in `ℝ³`, it leaves the four faces of the octahedron that lie in the
faces of the tetrahedron (they are not in the four corner tetrahedra, and no later step removes
them), and the set left is two-dimensional. Taken relative to the tetrahedron, the natural reading
for a construction inside the tetrahedron, it contains those four faces but for their edges, which
lie in the corner tetrahedra, and removing it leaves exactly the four corner tetrahedra. The set
defined here is that of the second reading: at each step, the union of the four corner tetrahedra
of each tetrahedron. It is a curve, of order six as the paper states. -/
noncomputable def tetrahedralCurve : Set ℝ³ :=
  ⋂ n : ℕ, tetraStep n

/-! ## The trees `B_n` (pp. 108-109) -/

/-- The conditions of pp. 108-109 on the choices that make one set `m_n(S, D)`, for
`n = 3, 4, …, ω` (`ω` as `⊤`), the segment `S = [a, b]` and the triangle `D` that may be given
with it (`D = univ` when no triangle is given, which makes condition 3 void):

* `T` is a countable subset of `S`, dense in `S`, of inner points of `S` (see below);
* `T'` lies on a segment parallel to `S` (on another line), contains none of its accumulation
  points, and has `n - 2` points (`n = 3, 4, 5, …` for `1, 2, 3, …` points, `n = ω` for
  infinitely many);
* the lines `g_k`, through the points `t k ∈ T` and `t' k ∈ T'`, are the lines that join a point
  of `T` and a point of `T'`, each listed once;
* `S_k = [t k, e k]` is a segment on `g_k` ending in the point `t k` of `T`;
* `D_k = Δ k` is a triangle with the vertex `t k` whose interior contains the other points of `S_k`,
  with 1) diameter less than `1 / k`, 2) `D_k` disjoint from every `D_m`, `m < k`, but for its
  vertex `t k` on `S`, and 3) `D_k ⊆ D`;
* `D_k` meets `S` only in its vertex `t k` (see below).

The indices `k` start at `0`, Menger's at `1`: condition 1) reads `diam D_k < 1 / (k + 1)`. The
set `m_n(S, D)` is the union of the segments `segment ℝ (t k) (e k)`. The scan prints "eine Strecke
`S_k`, welche in dem zu `T` gehörigen Punkt von `g_n` endet" (p. 108) for `g_k`.

The paper lets `T` be any countable dense subset of `S`; the condition here keeps the end points of
`S` out of `T`. For finite `n`, if the end point at which `S` is attached to the previous segment
were in `T`, it would be a branch point of `B_n` of order greater than `n`, while the paper states
that every branch point of `B_n` is of order `n` (`II:trees-B-tree`). For finite `n ≥ 4`, the other
end point of `S`, and either end point of the segment chosen at the start, would be a branch point
of order `n - 1`. For `n = ω` all these points would be of order `ω`, and the condition is not
needed.

The condition `inter_segment`, that `D_k` meets `S` only in `t k`, is not among the paper's
conditions, and conditions 1) to 3) do not give it: they allow a triangle `D_k` with a side along
`S`, and then, if the triangles of the later steps inside `D_k` shrink to a point of that side,
`B_n` contains a circle. The paper's proof that `B_n` contains no circle needs it ("dann ist `K`
offenbar zum Innern aller anderen Dreiecke des ersten Schrittes fremd"), and so does the embedding
of p. 110, which sends a point of the tree outside the arcs to "den Durchschnitt der entsprechenden
Dreiecke"; both need the shrinking of the triangles (`IsTreeSystem.diam_lt_of_length`) as
well. -/
structure IsMSet (n : ℕ∞) (a b : ℝ²) (D : Set ℝ²) (T T' : Set ℝ²) (t t' e : ℕ → ℝ²)
    (Δ : ℕ → Set ℝ²) : Prop where
  /-- `T` consists of inner points of `S`. -/
  subset_openSegment : T ⊆ openSegment ℝ a b
  /-- `T` is countable. -/
  countable : T.Countable
  /-- `T` is dense in `S`. -/
  segment_subset_closure : segment ℝ a b ⊆ closure T
  /-- `T'` lies on a segment `[c, c']` parallel to `S`, on another line than `S`. -/
  parallel : ∃ c c' : ℝ², c ∉ line[ℝ, a, b] ∧ (∃ r : ℝ, c' - c = r • (b - a)) ∧
    T' ⊆ segment ℝ c c'
  /-- `T'` contains none of its accumulation points. -/
  not_accPt : ∀ y ∈ T', ¬ AccPt y (𝓟 T')
  /-- `T'` has `n - 2` points. -/
  encard_add_two : T'.encard + 2 = n
  /-- The points `t k` lie in `T`. -/
  mem_T : ∀ k, t k ∈ T
  /-- The points `t' k` lie in `T'`. -/
  mem_T' : ∀ k, t' k ∈ T'
  /-- Each pair of a point of `T` and a point of `T'`, that is, each line `g_k`, is listed
  once. -/
  existsUnique : ∀ x ∈ T, ∀ y ∈ T', ∃! k, t k = x ∧ t' k = y
  /-- The segment `S_k` is not a point. -/
  ne : ∀ k, e k ≠ t k
  /-- The segment `S_k` lies on the line `g_k` through `t k` and `t' k`. -/
  mem_line : ∀ k, e k ∈ line[ℝ, t k, t' k]
  /-- `D_k` is a (closed, nondegenerate) triangle with the vertex `t k`. -/
  isTriangle : ∀ k, ∃ y z : ℝ², AffineIndependent ℝ ![t k, y, z] ∧
    Δ k = convexHull ℝ {t k, y, z}
  /-- The interior of `D_k` contains the points of `S_k` other than `t k`. -/
  diff_subset_interior : ∀ k, segment ℝ (t k) (e k) \ {t k} ⊆ interior (Δ k)
  /-- Condition 1): the diameter of `D_k` is less than `1 / k` (Menger's index). -/
  diam_lt : ∀ k, Metric.diam (Δ k) < 1 / ((k : ℝ) + 1)
  /-- Condition 2): `D_k` meets no `D_m`, `m < k`, but in its vertex `t k`. -/
  inter_subset : ∀ k m, m < k → Δ k ∩ Δ m ⊆ {t k}
  /-- Condition 3): `D_k ⊆ D`. -/
  subset : ∀ k, Δ k ⊆ D
  /-- `D_k` meets `S` only in its vertex `t k`. -/
  inter_segment : ∀ k, Δ k ∩ segment ℝ a b = {t k}

/-- The choices of pp. 108-109 that make the tree `B_n`, `n = 3, 4, …, ω`: for each address
`w : List ℕ`, the segment `S_w = [x w, y w]` with its triangle `Δ w`, and the sets `T w`, `T' w`
and the points `t' (k :: w)` that make the set `m_n(S_w, D_w)`, whose segments are the
`S_{k :: w} = [x (k :: w), y (k :: w)]` (`x (k :: w)` is the point of `T w` on the line `g_k`, and
`Δ (k :: w)` the triangle of `S_{k :: w}`). The empty address is the segment `S` chosen at the
start, which comes with no triangle; the address `[i_k, …, i_1]` is Menger's index `i_1 i_2 … i_k`
in reverse order.

The field `diam_lt_of_length` asks that the triangles of the `k`-th step have diameters tending
to `0` as `k` grows. It is not among the paper's conditions, but the paper's proof that `B_n`
contains no circle uses it ("allgemein nur im Innern von einem Dreieck des `k`-ten Schrittes,
`D_{i₁…i_k}`, Punkte enthalten. Dann kann aber der Durchmesser von `K` nicht `> 0` sein"), and
conditions 1) to 3) do not give it: they bound the diameter of the first triangle of each set
`m_n(S_w, D_w)` only by that of `D_w`, so that along the addresses `[0]`, `[0, 0]`, … the triangles
need not shrink. Under conditions 1) and 3), the shrinking of the nested triangles along every
branch `D_{i₁}, D_{i₁ i₂}, …` implies `diam_lt_of_length` (by König's lemma on the addresses with
entries below `1 / ε`). The embedding of p. 110 uses it too: it sends a point of the tree outside
the arcs to "den Durchschnitt der entsprechenden Dreiecke", which must be a single point. Both
arguments also need the condition `IsMSet.inter_segment`, that each triangle meets the segment it is
attached to only in its vertex. -/
structure IsTreeSystem (n : ℕ∞) (x y : List ℕ → ℝ²) (Δ : List ℕ → Set ℝ²)
    (T T' : List ℕ → Set ℝ²) (t' : List ℕ → ℝ²) : Prop where
  /-- The segment `S` chosen at the start is not a point. -/
  ne_nil : x [] ≠ y []
  /-- The segments `S_{k :: w}` and triangles `D_{k :: w}` make the set `m_n(S_w, D_w)`. -/
  isMSet : ∀ w, IsMSet n (x w) (y w) (if w = [] then univ else Δ w) (T w) (T' w)
    (fun k => x (k :: w)) (fun k => t' (k :: w)) (fun k => y (k :: w)) (fun k => Δ (k :: w))
  /-- The triangles of the `k`-th step have diameters tending to `0`. -/
  diam_lt_of_length : ∀ ε > 0, ∃ K : ℕ, ∀ w : List ℕ, w ≠ [] → K ≤ w.length →
    Metric.diam (Δ w) < ε

/-- Menger's `m_n^k S`: the union of the segments of the `k`-th step, those whose address has
length `k` (for `k = 0`, the segment `S`). -/
def treeStep (x y : List ℕ → ℝ²) (k : ℕ) : Set ℝ² :=
  ⋃ (w : List ℕ) (_ : w.length = k), segment ℝ (x w) (y w)

/-- Menger's `G_n = ∑_{k=1}^∞ m_n^k S`. -/
def treeG (x y : List ℕ → ℝ²) : Set ℝ² :=
  ⋃ k : ℕ, treeStep x y (k + 1)

/-- Menger's `B_n`, the closure of `G_n`. -/
def treeB (x y : List ℕ → ℝ²) : Set ℝ² :=
  closure (treeG x y)

end Menger1927
