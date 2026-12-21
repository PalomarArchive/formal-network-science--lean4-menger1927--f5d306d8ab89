# Menger 1924: a covering theorem (Überdeckungssatz)

K. Menger, *Einige Überdeckungssätze der Punktmengenlehre*, Sitzungsberichte der Akademie der
Wissenschaften in Wien 133 (1924), p. 423. Menger 1927 (p. 114, footnote 3) cites it with
*Über die Dimension von Punktmengen II*, Monatshefte für Mathematik und Physik 34 (1924), p. 142,
and *Grundzüge einer Theorie der Kurven*, Mathematische Annalen 95 (1925), p. 288.

| Lean | Statement | Use in Menger 1927 |
| --- | --- | --- |
| [`External.Menger1924.exists_countable_cover`](Covering.lean#L64) | for a compact `F`, a finite `A`, and open sets `U(q) ∋ q`, `q ∈ F - A`, each inside the ball about `q` of radius the distance from `q` to each point of `A`, countably many `U(q)` cover `F - A`, and every open set containing `A` contains all but finitely many of them | p. 114, in the proof of the Theorem on types: `F` is the boundary `B(U)`, `A` its at most `n - 1` points of genus `≥ α`, and `U(q)` a small neighbourhood of `q` whose boundary has an empty derived set of the needed order |

The theorem is stated in the form the paper uses. Satz I a of the source (p. 423) covers a union of
countably many compact sets by countably many of the given neighbourhoods whose diameters tend to
`0`; condition 2) of Menger 1927 is not part of it, and is obtained here from the source's proof,
applied to the parts of `F - A` between two distances from `A`. The paper does not say how small the
`U(q)` are; condition 2) needs them small near `A`, and since each `q` has arbitrarily small
neighbourhoods of the kind the proof needs, the proof may take them inside the balls above.
