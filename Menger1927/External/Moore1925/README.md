# Moore 1925: upper semicontinuous decompositions of the plane

R. L. Moore, *Concerning upper semi-continuous collections of continua*, Transactions of the
American Mathematical Society 27 (1925), 416-428. Menger 1927 cites it on p. 107 (footnote 1,
"Transactions Am. Math. Soc. 27, 1925, S. 416").

## The statement

Every upper semicontinuous collection of pairwise disjoint bounded continua that covers the plane,
none of which separates the plane, is homeomorphic to the plane, as a space whose points are its
members.

| Lean | Statement |
| --- | --- |
| [`External.Moore1925.IsUpperSemicontinuous`](Decomposition.lean#L48) | every open set containing a member contains every member that meets some smaller open set containing it |
| [`External.Moore1925.DecompositionSpace`](Decomposition.lean#L58) | the quotient that identifies the points of each member, with the quotient topology |
| [`External.Moore1925.nonempty_decompositionSpace_homeomorph_plane`](Decomposition.lean#L154) | Moore's theorem, Theorem 22 (p. 425) |

Moore defines upper semicontinuity with distances (p. 416): "A collection of continua is said to be
an upper semi-continuous collection if for each element g of the collection G and each positive
number e there exists a positive number d such that if x is any element of G at a lower distance
from g less than d then the upper distance of x from g is less than e". The lower and upper
distances of `x` from `g` are the infimum and the supremum, over the points of `x`, of their
distances to `g`. `IsUpperSemicontinuous` transcribes this definition for compact members, such as
the bounded continua of the plane. Theorem 22 is stated with Moore's limit elements, which for such
a collection are the limit points of the quotient topology. Members may be single points, as in
Menger's application.

## The proof

Moore verifies in the decomposition space the axioms by which he had characterized the plane. The
proof here goes through Kuratowski's characterization of the sphere instead (C. Kuratowski, *Une
caractérisation topologique de la surface de la sphère*, Fund. Math. 13 (1929), 307-318). The
projection onto the decomposition space is a proper map with the members as its fibres
(`DecompositionSpace.isClosedMap_mk`). It extends to the one-point compactifications, which adds the
member `{∞}`. Preimages of connected sets under the extended map are connected, so that Janiszewski's
two theorems on the separation of the sphere by closed sets pass to the compactified decomposition
space, which is therefore a sphere; without its point at infinity it is a plane. The general theorem
is [`IsProperMap.nonempty_homeomorph_plane`](https://github.com/vltanh/lean4-continuum-theory/blob/c3016646a5a7141e73d5a685b98130f06a20fd33/ContinuumTheory/Plane/Decomposition.lean#L248) of the package ContinuumTheory
(`ContinuumTheory/Plane/Decomposition.lean`).

## How Menger 1927 uses it

In the proof sketch of the universality of the Sierpiński carpet (pp. 106-107), following a remark
of Vietoris: the points of the set `M` and the closed squares removed to form it make an upper
semicontinuous decomposition of the open square into continua that do not separate the plane, so
that its decomposition space is homeomorphic to the plane, and `M` is carried onto the complement of
a countable dense set ([`Menger1927.carpetDecomposition_homeomorph_plane`](../../PartII/Carpet.lean#L331) and the statements after
it, in [`Menger1927/PartII/Carpet.lean`](../../PartII/Carpet.lean)). The open square is homeomorphic to the plane, which is how
the theorem applies to it.
