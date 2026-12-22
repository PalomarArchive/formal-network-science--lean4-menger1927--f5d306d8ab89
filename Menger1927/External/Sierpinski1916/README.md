# Sierpiński 1916: the carpet

W. Sierpiński, *Sur une courbe cantorienne qui contient une image biunivoque et continue de toute
courbe donnée*, Comptes Rendus de l'Académie des Sciences de Paris 162 (1916), 629-632. Menger 1927
cites it on p. 106 (footnote 2, "C. R. 162, S. 629").

## The statement

The curve now called the Sierpiński carpet (the unit square from which the open innermost of its
nine subsquares is removed, then the same in each remaining square, and so on) is a plane curve
that contains a homeomorphic image of every plane curve. A plane curve, in Sierpiński's sense, is a
plane continuum without interior points.

| Lean | Statement |
| --- | --- |
| [`External.Sierpinski1916.carpet`](Carpet.lean#L55) | the carpet, with the squares `Ternary.cube w` and their digits `keptDigits` |
| [`External.Sierpinski1916.carpet_universal`](Carpet.lean#L128) | the carpet is a compact connected plane set without interior points, and every compact connected plane set without interior points has a topological embedding into it |

## How Menger 1927 uses it

As the known result that the theorem of pp. 106-107 extends (`II:carpet-curves`, then `II:carpet`):
the carpet contains a topological image not only of every plane curve but of every plane set
without interior points. The carpet of the paper is this carpet
([`Menger1927.sierpinskiCarpet_eq_carpet`](../../PartII/Carpet.lean#L177), in [`Menger1927/PartII/Carpet.lean`](../../PartII/Carpet.lean)).
