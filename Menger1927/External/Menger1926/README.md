# Menger 1926: the universal curve

K. Menger, *Allgemeine Räume und Cartesische Räume*, erste Mitteilung, Proceedings of the Academy
of Amsterdam 29 (1926), p. 476, and zweite Mitteilung, ibid., June 1926. Menger 1927 cites them on
p. 106 (footnote 1) for the proof that every compact one-dimensional space embeds in the curve it
constructs there.

## The statement

Every compact one-dimensional space is homeomorphic to a subset of the universal curve of `ℝ³`: the
intersection of the sets obtained from the unit cube by dividing it into `27` subcubes of side
`1 / 3`, keeping those that meet an edge of the cube, and repeating this in every kept cube.

| Lean | Statement |
| --- | --- |
| `External.Menger1926.universalCurve` | the universal curve, with the cubes `cube w` and their digits `edgeDigits` |
| `External.Menger1926.exists_isEmbedding_universalCurve` | every compact metric space of small inductive dimension `1` has a topological embedding into the universal curve |

## How Menger 1927 uses it

For the theorem of p. 106 (`thm:II-sponge`): the sponge `∏ I_n` contains a homeomorphic image of
every compact one-dimensional space. The sponge of the paper is this universal curve
(`Menger1927.mengerSponge_eq_universalCurve`, in `Menger1927/PartII/Sponge.lean`).
