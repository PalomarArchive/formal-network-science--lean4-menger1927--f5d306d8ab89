# Fréchet: plane sets with countable dense complements

M. Fréchet, *Les dimensions d'un ensemble abstrait*, Mathematische Annalen 68 (1910), 145-168,
p. 158. Menger 1927 cites this theorem on p. 107 as "einem bekannten Satz von Fréchet zufolge",
without a reference.

## The statement

All plane sets whose complements are countable and dense in the plane are homeomorphic to one
another.

| Lean | Statement |
| --- | --- |
| [`External.Frechet.nonempty_homeomorph_compl_of_countable_dense`](PlaneSets.lean#L40) | for countable dense subsets `C₁`, `C₂` of the plane, the complements of `C₁` and `C₂` are homeomorphic |

Fréchet states it (p. 158, 2°) as "Tout ensemble plan dont l'ensemble complémentaire est un ensemble
dénombrable dense dans tout le plan est homéomorphe de Δ₂", where Δ₂ is the set of the points of the
plane whose coordinates are not both rational, the complement of `ℚ²`. The pairwise form stated here
is equivalent, since `ℚ²` is countable and dense in the plane. On p. 159 he extends the theorem to
`R_n`.

## The proof

The proof is Fréchet's (p. 159): match the points of the two countable sets so that the differences
of coordinates of the same rank keep their signs, then pass to limits. Such a matching with `ℚ²`
does not exist for every countable dense set, since `ℚ²` has different points with the same abscissa
and the other set may have none. A linear change of coordinates for each of the two sets, after
which two different points of the set differ in both coordinates, comes first.

## How Menger 1927 uses it

In the proof sketch of the universality of the Sierpiński carpet (pp. 106-107): every plane set
without interior points lies in the complement of a countable dense set, and all such complements
are homeomorphic, so that it is enough to find in the carpet one subset homeomorphic to such a
complement ([`Menger1927.theorem_II_carpet`](../../PartII/Carpet.lean#L444), from [`Menger1927.carpet_reduction`](../../PartII/Carpet.lean#L203) and
[`Menger1927.carpetM_homeomorph`](../../PartII/Carpet.lean#L434), in [`Menger1927/PartII/Carpet.lean`](../../PartII/Carpet.lean)).
