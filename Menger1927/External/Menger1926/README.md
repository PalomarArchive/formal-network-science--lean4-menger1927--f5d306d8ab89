# Menger 1926: the universal curve

K. Menger, *Allgemeine Räume und Cartesische Räume*, erste Mitteilung, Proceedings of the Academy
of Amsterdam 29 (1926), p. 476, and zweite Mitteilung, ibid., June 1926. Menger 1927 cites them on
p. 106 (footnote 1) for the proof that every compact one-dimensional space embeds in the curve it
constructs there.

## The statement

Every compact one-dimensional space is homeomorphic to a subset of the universal curve of `ℝ³`: the
intersection of the sets obtained from the unit cube by dividing it into `27` subcubes of side
`1 / 3`, removing seven of them, and repeating this in every kept cube.

The zweite Mitteilung (p. 1125) describes the cubes removed: "Sodann tilgen wir (nebst ihren
Oberflächen) den innersten dieser Würfel (d.h. jenen, dessen Oberfläche zu der des Einheitswürfels
fremd ist) und die sechs Würfel, welche mit dem innersten eine Fläche gemein haben. Zu jedem der
zwanzig nicht getilgten Würfel nehmen wir seine Begrenzung, soweit sie getilgt wurde, wieder
hinzu". The Lean definitions describe the cubes kept, by their digits: the subcube with lower
corner `d / 3`, `d ∈ {0, 1, 2}³`, is kept when at most one coordinate of `d` is `1` (`edgeDigits`).
The two agree: the innermost subcube has the digits `(1, 1, 1)` and the six that share a face with
it have exactly two coordinates equal to `1`, so that the seven removed are those with at least two.
The subcubes kept are those that meet an edge of the cube, as Menger 1927 describes them on p. 106
([`Menger1927.spongeDigits_iff`](../../PartII/Sponge.lean#L63), in [`Menger1927/PartII/Sponge.lean`](../../PartII/Sponge.lean)).

| Lean | Statement |
| --- | --- |
| [`External.Menger1926.universalCurve`](UniversalCurve.lean#L66) | the universal curve, with the cubes `cube w` and their digits `edgeDigits` |
| [`External.Menger1926.mengerCurve_subset_universalCurve`](UniversalCurve.lean#L130) | the points of the unit cube of which, at every level, at most one coordinate lies in the open middle thirds belong to the universal curve |
| [`External.Menger1926.exists_isEmbedding_universalCurve`](UniversalCurve.lean#L143) | every compact metric space of small inductive dimension `1` has a topological embedding into the universal curve |

## The proof

The proof is not Menger's. He constructs, in the space and in the cube, homologous finite systems of
neighbourhoods (*homologe finite Umgebungssysteme*) whose members have at most zero-dimensional
intersections, and obtains the homeomorphism from a lemma on the kernels of such systems (erste
Mitteilung, pp. 477-481; zweite Mitteilung, p. 1126). The proof here is shorter: it takes the
embedding in `ℝ³` from later work and moves its image into the sponge.

It uses the package DimensionTheory. A compact metric space of small inductive dimension `1`
has covering dimension at most `1` ([`HasSmallInductiveDimensionLT.hasCoveringDimensionLE`](https://github.com/vltanh/lean4-dimension-theory/blob/cb731e1d761bbcb59654c574a0f7b81c7d01bdc3/DimensionTheory/Covering/Inductive.lean#L166)). By the
theorem of G. Nöbeling (*Über eine n-dimensionale Universalmenge im R_{2n+1}*, Math. Ann. 104
(1931), 71-80), in the proof of W. Hurewicz by the Baire category theorem, it embeds in `ℝ³` so that
no point of the image has two rational coordinates. An increasing function of one variable, whose
preimages of the open middle thirds of each level are small and lie close to rational numbers,
carries the image into the sponge ([`HasCoveringDimensionLE.exists_isEmbedding_mengerCurve`](https://github.com/vltanh/lean4-dimension-theory/blob/cb731e1d761bbcb59654c574a0f7b81c7d01bdc3/DimensionTheory/Embedding/MengerSponge.lean#L95)). The
sponge of the package is described by the open middle thirds; a choice of ternary digits shows that
it lies in the universal curve.

## How Menger 1927 uses it

For the theorem of p. 106 (`thm:II-sponge`): the sponge `∏ I_n` contains a homeomorphic image of
every compact one-dimensional space. The sponge of the paper is this universal curve
([`Menger1927.mengerSponge_eq_universalCurve`](../../PartII/Sponge.lean#L156), in [`Menger1927/PartII/Sponge.lean`](../../PartII/Sponge.lean)).
