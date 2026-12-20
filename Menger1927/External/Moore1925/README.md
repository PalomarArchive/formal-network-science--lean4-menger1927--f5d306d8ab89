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
| `External.Moore1925.IsUpperSemicontinuous` | every open set containing a member contains every member that meets some smaller open set containing it |
| `External.Moore1925.DecompositionSpace` | the quotient that identifies the points of each member, with the quotient topology |
| `External.Moore1925.nonempty_decompositionSpace_homeomorph_plane` | Moore's theorem |

Moore defines upper semicontinuity with sequences: for every member `g` and every sequence of
members whose lower limit meets `g`, the upper limit lies in `g`. For collections of bounded continua
in the plane this is equivalent to the form above. Members may be single points, as in Menger's
application.

## How Menger 1927 uses it

In the proof sketch of the universality of the Sierpiński carpet (pp. 106-107), following a remark
of Vietoris: the points of the set `M` and the closed squares removed to form it make an upper
semicontinuous decomposition of the open square into continua that do not separate the plane, so
that its decomposition space is homeomorphic to the plane, and `M` is carried onto the complement of
a countable dense set (`Menger1927.carpetDecomposition_homeomorph_plane` and the statements after
it, in `Menger1927/PartII/Carpet.lean`). The open square is homeomorphic to the plane, which is how
the theorem applies to it.
