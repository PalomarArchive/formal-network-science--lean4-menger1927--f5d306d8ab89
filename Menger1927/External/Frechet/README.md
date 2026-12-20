# Fréchet: plane sets with countable dense complements

Menger 1927 cites this theorem on p. 107 as "einem bekannten Satz von Fréchet zufolge", without a
reference.

## The statement

All plane sets whose complements are countable and dense in the plane are homeomorphic to one
another.

| Lean | Statement |
| --- | --- |
| `External.Frechet.nonempty_homeomorph_compl_of_countable_dense` | for countable dense subsets `C₁`, `C₂` of the plane, the complements of `C₁` and `C₂` are homeomorphic |

## How Menger 1927 uses it

In the proof sketch of the universality of the Sierpiński carpet (pp. 106-107): every plane set
without interior points lies in the complement of a countable dense set, and all such complements
are homeomorphic, so that it is enough to find in the carpet one subset homeomorphic to such a
complement (`Menger1927.theorem_II_carpet`, from `Menger1927.carpet_reduction` and
`Menger1927.carpetM_homeomorph`, in `Menger1927/PartII/Carpet.lean`).
