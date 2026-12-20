# Hurewicz 1926: the Fundamentalsatz

W. Hurewicz, *Normalbereiche und Dimensionstheorie*, Mathematische Annalen 96 (1926), as Menger
1927 cites it (p. 113, footnote 1), with an earlier form in K. Menger, *Grundzüge einer Theorie der
Kurven*, Mathematische Annalen 95 (1925), p. 287.

| Lean | Statement | Use in Menger 1927 |
| --- | --- | --- |
| `External.Hurewicz1926.fundamentalsatz` | in a compact metric space, for a nonempty system `S` of open sets closed under finite unions and under passing to open sets whose frontier is part of the frontier of a set of `S`, the points to which `S` does not contract form an `F_σ`, each of whose points lies in a continuum with more than one point inside it | p. 113: applied to the system of open sets whose frontiers have empty `α`-th derived sets, it gives the Theorem that the points of genus `> α` form an `F_σ` containing a continuum through each of its points |

The statement is Menger's (p. 113). Two readings are made, and documented in the module: a
Teilkontinuum has more than one point, and the system is nonempty (the empty system satisfies the
two conditions, and for it the conclusion fails in a one-point space).
