# Menger 1925, *Grundzüge einer Theorie der Kurven*

K. Menger, *Grundzüge einer Theorie der Kurven*, Mathematische Annalen 95 (1925), 277-306. Menger
1927 cites it as "Kurven".

| Lean | Statement | Use in Menger 1927 |
| --- | --- | --- |
| `External.Menger1925.exists_finite_decomposition` | Satz XX, first half (p. 300): every regular curve is, for every `ε > 0`, the union of finitely many continua of diameter less than `ε` with pairwise finite intersections | the system of continua in the proof of Satz β (p. 102), and the footnote of p. 108 |
| `External.Menger1925.locallyConnectedSpace_of_isRegularCurve` | Satz XXI (p. 300): every regular curve is locally connected | p. 100 ("wegen des Zusammenhanges im kleinen von `R`"), and Satz γ applied in the proof of Satz β; not cited there |

## Curves of order at most two (p. 303)

| Lean | Statement | Use in Menger 1927 |
| --- | --- | --- |
| `External.Menger1925.subsingleton_or_arc_or_circle_of_orderLE_two` | p. 303: a curve all of whose points are of order at most `2` is a point, an arc or a circle | p. 107: the curves of order at most `2` fall into finitely many topological types, and the circle contains a homeomorphic image of each (`Menger1927/PartII/OrderTwo.lean`) |
