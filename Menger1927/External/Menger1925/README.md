# Menger 1925, *Grundzüge einer Theorie der Kurven*

K. Menger, *Grundzüge einer Theorie der Kurven*, Mathematische Annalen 95 (1925), 277-306. Menger
1927 cites it as "Kurven".

| Lean | Statement | Use in Menger 1927 |
| --- | --- | --- |
| [`External.Menger1925.exists_finite_decomposition`](Decomposition.lean#L39) | Satz XX, first half (p. 300): every regular curve is, for every `ε > 0`, the union of finitely many continua of diameter less than `ε` with pairwise finite intersections | the system of continua in the proof of Satz β (p. 102), and the footnote of p. 108 |
| [`External.Menger1925.locallyConnectedSpace_of_isRegularCurve`](Decomposition.lean#L137) | Satz XXI (p. 300): every regular curve is locally connected | p. 100 ("wegen des Zusammenhanges im kleinen von `R`"), and Satz γ applied in the proof of Satz β; not cited there |

## Curves of order at most two (Satz XXIV, p. 303, and Urysohn 1922)

| Lean | Statement | Use in Menger 1927 |
| --- | --- | --- |
| [`External.Menger1925.subsingleton_or_arc_or_circle_of_orderLE_two`](OrderTwo.lean#L42) | a curve all of whose points are of order at most `2` is a point, an arc or a circle | p. 107: the curves of order at most `2` fall into finitely many topological types, and the circle contains a homeomorphic image of each ([`Menger1927/PartII/OrderTwo.lean`](../../PartII/OrderTwo.lean)) |

Menger 1927 cites this theorem in footnote 2 of p. 107, to *Kurven*, p. 303, and to Urysohn's note
P. Urysohn, *Sur la ramification des lignes cantoriennes*, Comptes Rendus de l'Académie des
Sciences de Paris 175 (1922), 481-483. The two sources give it as follows.

- Urysohn's Théorème I (p. 482), "Une ligne sans points de ramification est un arc simple ou une
  ligne simple fermée", gives the theorem in the form formalized here: his points of ramification
  are the points of index, in Menger's terms of order, at least `3`.
- *Kurven*, Satz XXIV (p. 303), "Unter den kompakten Kontinua sind die einfachen Bögen identisch mit
  den Kurven, welche abgesehen von zwei Endpunkten nur gewöhnliche Punkte enthalten; die einfachen
  geschlossenen Kurven sind identisch mit jenen, welche nur gewöhnliche Punkte enthalten", the
  ordinary points being those of order `2`, gives the curves of order at most `2` that have two end
  points or none. It does not exclude one end point, or infinitely many; Satz XXV (p. 304), on the
  curves with only ordinary points apart from finitely many end and branch points, assumes finitely
  many.

The Lean statement is in the namespace `External.Menger1925`, with the results of *Kurven*.
