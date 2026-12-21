# The results from prior work

The results of other works that the paper cites, or that the proofs of its claims use. One directory
per source, `Menger1927/External/<Source>/`, with modules `Menger1927.External.<Source>.…`,
declarations in the namespace `External.<Source>`, and a [`README.md`](README.md) that gives the source, the
statement, the argument that proves it, and how the paper uses it. Each result is stated in its
source's terms and proved. These modules import Mathlib, [`Menger1927/Basic/`](../Basic) and the libraries this
repository requires, never the paper's library.

| Directory | Result | Where the paper uses it |
| --- | --- | --- |
| [`Cantor1883/`](Cantor1883) | the derived sets of a countable closed set vanish at a countable order | p. 111 |
| [`Frechet/`](Frechet) | the complements of countable dense sets of the plane are homeomorphic | p. 107 |
| [`Hahn1921/`](Hahn1921) | the components of open sets of a locally connected space are open | p. 100 |
| [`HahnMazurkiewicz/`](HahnMazurkiewicz) | the locally connected continua are the continuous images of `[0, 1]` | pp. 106, 111 |
| [`Hurewicz1926/`](Hurewicz1926) | the Fundamentalsatz on systems of neighbourhoods | p. 113 |
| [`Menger1924/`](Menger1924) | a covering theorem | p. 114 |
| [`Menger1925/`](Menger1925) | the decomposition of regular curves into small continua, their local connectedness, and the curves of order at most two | pp. 100, 102, 107, 108 |
| [`Menger1926/`](Menger1926) | the universal curve of `ℝ³` contains every compact one-dimensional space | p. 106 |
| [`Moore1925/`](Moore1925) | upper semicontinuous decompositions of the plane into continua that do not separate it | p. 107 |
| [`Sierpinski1916/`](Sierpinski1916) | the carpet contains every plane curve | p. 106 |
| [`SierpinskiIrrationals/`](SierpinskiIrrationals) | the irrationals of `[0, 1]` contain every separable zero-dimensional space | p. 105 |
| [`Urysohn/`](Urysohn) | the Hilbert space contains every separable metric space | p. 105 |

A source that another repository of the collection already formalizes (lean4-netsci, a hub's
library, or the repository of a paper) is not formalized again: its statement here is proved from
that repository's theorem (lean4-netsci, docs/CONVENTIONS.md, Sections 4 and 6).
