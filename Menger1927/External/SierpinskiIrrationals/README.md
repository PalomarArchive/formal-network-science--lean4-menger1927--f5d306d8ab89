# Sierpiński: the irrationals of the unit interval as a universal zero-dimensional space

Menger 1927 cites this theorem on p. 105 as "einem Sierpińskischen Satz zufolge", without a
reference. It is attributed to W. Sierpiński, *Sur les ensembles connexes et non connexes*,
Fundamenta Mathematicae 2 (1921), 81-95.

## The statement

The set of the irrational points of the unit interval is zero-dimensional, and it contains a
topological image of every separable zero-dimensional space.

| Lean | Statement |
| --- | --- |
| [`External.SierpinskiIrrationals.irrationalsUnitInterval`](Embedding.lean#L33) | the irrational points of `[0, 1]` |
| [`External.SierpinskiIrrationals.irrationalsUnitInterval_universal`](Embedding.lean#L41) | it has small inductive dimension `0`, and every separable metric space of small inductive dimension `0` embeds in it |

The proof goes through the Cantor space, which contains every separable zero-dimensional metric
space and is contained in every uncountable Polish space, of which the irrational points of `[0, 1]`
are one.

## How Menger 1927 uses it

As an example, at the start of Part II (p. 105), of a class of spaces with a universal member (the
claim `II:sierpinski-irr`): unlike the finite sets and the finite-dimensional spaces, the separable
zero-dimensional spaces have one.
