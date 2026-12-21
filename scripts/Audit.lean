module

public meta import Lean.Elab.Command
public meta import Lean.DocString
-- One `import all` line per module of the libraries, so that proofs are visible to the dependency
-- traversal (the module system hides them from a plain `import`): every module of `Menger1927/`
-- (`Basic/`, `External/` and the paper's library), the paper's Solution in `palomar/`, and every
-- module of the libraries this repository requires, but no Challenge, which holds a copy of the
-- paper's definitions under the library's names. Generate the lines of this repository with
--   { find Menger1927 -name '*.lean'; cd palomar && find . -name Solution.lean; } |
--     sed 's#^\./##; s/\.lean$//; s#/#.#g; s/^/import all /' | sort
import all NetworkScience
import all NetworkScience.Count.Basic
import all NetworkScience.Count.Configurations
import all NetworkScience.Count.Directed
import all NetworkScience.Count.Multigraphs
import all NetworkScience.Count.SimpleGraphs
import all NetworkScience.ForMathlib.Algebra.BigOperators.FinPairs
import all NetworkScience.ForMathlib.Algebra.BigOperators.Sym2
import all NetworkScience.ForMathlib.Combinatorics.ClassCount
import all NetworkScience.ForMathlib.Combinatorics.Pairing
import all NetworkScience.ForMathlib.MeasureTheory.Integral.Dirichlet
import all NetworkScience.ForMathlib.Probability.Poisson
import all NetworkScience.ForMathlib.Probability.PoissonSplitting
import all NetworkScience.Multigraph.Basic
import all NetworkScience.Multigraph.Blocks
import all NetworkScience.Multigraph.Configuration
import all NetworkScience.Multigraph.Directed
import all NetworkScience.Partition.Basic
import all NetSciGraphTheory
import all ContinuumTheory
import all ContinuumTheory.Arc.Basic
import all ContinuumTheory.Arc.Characterization
import all ContinuumTheory.Arc.Circle
import all ContinuumTheory.Arc.CollapseGaps
import all ContinuumTheory.Arc.Concat
import all ContinuumTheory.Arc.Defs
import all ContinuumTheory.Arc.Matching
import all ContinuumTheory.Arc.OfPath
import all ContinuumTheory.Arc.OrderIso
import all ContinuumTheory.Arc.Subtype
import all ContinuumTheory.Continuum.BoundaryBumping
import all ContinuumTheory.Continuum.ClosedComponent
import all ContinuumTheory.Continuum.CompactQuotient
import all ContinuumTheory.Continuum.Condensed
import all ContinuumTheory.Continuum.CutPoint
import all ContinuumTheory.Continuum.Defs
import all ContinuumTheory.Continuum.NestedIntersection
import all ContinuumTheory.Continuum.SelfSimilar
import all ContinuumTheory.Continuum.Semicontinuum
import all ContinuumTheory.Curve.ArcConnected
import all ContinuumTheory.Curve.Defs
import all ContinuumTheory.Curve.FiniteComponents
import all ContinuumTheory.Curve.LocallyConnected
import all ContinuumTheory.Curve.OrderTwo
import all ContinuumTheory.Curve.Regular
import all ContinuumTheory.Curve.Segments
import all ContinuumTheory.Curve.TernaryDigits
import all ContinuumTheory.Dendrite.Arc
import all ContinuumTheory.Dendrite.ArcSystem
import all ContinuumTheory.Dendrite.Basic
import all ContinuumTheory.Dendrite.Circle
import all ContinuumTheory.Dendrite.Components
import all ContinuumTheory.Dendrite.Countable
import all ContinuumTheory.Dendrite.Defs
import all ContinuumTheory.Dendrite.DenseOnArcs
import all ContinuumTheory.Dendrite.Interval
import all ContinuumTheory.Dendrite.Limit
import all ContinuumTheory.Dendrite.LimitCircle
import all ContinuumTheory.Dendrite.LimitConnected
import all ContinuumTheory.Dendrite.LimitInterval
import all ContinuumTheory.Dendrite.LimitOrder
import all ContinuumTheory.Dendrite.LimitTreeCurve
import all ContinuumTheory.Dendrite.Order
import all ContinuumTheory.Dendrite.Pruning
import all ContinuumTheory.Dendrite.RareOrders
import all ContinuumTheory.Order.CantorBendixson
import all ContinuumTheory.Order.CantorRankOmega
import all ContinuumTheory.Order.Defs
import all ContinuumTheory.Order.DerivedSet
import all ContinuumTheory.Order.DerivedSetLocal
import all ContinuumTheory.Order.DerivedSetMap
import all ContinuumTheory.Order.FrontierModification
import all ContinuumTheory.Order.Genus
import all ContinuumTheory.Order.GenusBounds
import all ContinuumTheory.Order.LinearSet
import all ContinuumTheory.Order.PlaneFan
import all ContinuumTheory.Order.Semiregular
import all ContinuumTheory.Order.TypeCriteria
import all ContinuumTheory.PeanoContinuum.ArcConnected
import all ContinuumTheory.PeanoContinuum.HahnMazurkiewicz
import all ContinuumTheory.PeanoContinuum.LocallyPathConnected
import all ContinuumTheory.PeanoContinuum.PropertyS
import all ContinuumTheory.Plane.CompactLog
import all ContinuumTheory.Plane.ContinuousLog
import all ContinuumTheory.Plane.CountableDense
import all ContinuumTheory.Plane.Decomposition
import all ContinuumTheory.Plane.IncreasingExtension
import all ContinuumTheory.Plane.JaniszewskiSpace
import all ContinuumTheory.Plane.JordanCurve
import all ContinuumTheory.Plane.MiddleCells
import all ContinuumTheory.Plane.OnePointComplex
import all ContinuumTheory.Plane.Sphere.Access
import all ContinuumTheory.Plane.Sphere.CellPairing
import all ContinuumTheory.Plane.Sphere.Characterization
import all ContinuumTheory.Plane.Sphere.ClosedCurve
import all ContinuumTheory.Plane.Sphere.CrossCut
import all ContinuumTheory.Plane.Sphere.Refinement
import all ContinuumTheory.Plane.Sphere.Separation
import all ContinuumTheory.Plane.Sphere.Subdivision
import all ContinuumTheory.Plane.SphereSeparation
import all ContinuumTheory.Separation.Components
import all ContinuumTheory.Separation.Defs
import all ContinuumTheory.Separation.Subtype
import all ContinuumTheory.TopologicalGraph.ArcGraph
import all ContinuumTheory.TopologicalGraph.Classes
import all ContinuumTheory.TopologicalGraph.Defs
import all ContinuumTheory.TopologicalGraph.Order
import all ContinuumTheory.TopologicalGraph.Union
import all DimensionTheory
import all DimensionTheory.Covering.Inductive
import all DimensionTheory.Covering.Refinement
import all DimensionTheory.Defs
import all DimensionTheory.Embedding.GeneralPosition
import all DimensionTheory.Embedding.HilbertCube
import all DimensionTheory.Embedding.MengerSponge
import all DimensionTheory.Embedding.Nobeling
import all DimensionTheory.Embedding.NobelingSpace
import all DimensionTheory.Embedding.TernaryInterpolation
import all DimensionTheory.Euclidean.Dimension
import all DimensionTheory.Euclidean.Lebesgue
import all DimensionTheory.Euclidean.PoincareMiranda
import all DimensionTheory.Sponge.Digits
import all DimensionTheory.Sponge.Dimension
import all DimensionTheory.Sponge.Universal
import all DimensionTheory.ZeroDimensional.Basic
import all DimensionTheory.ZeroDimensional.Cantor
import all Menger1927.Basic.Combinatorics.SimpleGraph.Konig
import all Menger1927.Basic.Data.Set.Encard
import all Menger1927.Bridge
import all Menger1927.Defs
import all Menger1927.External.Cantor1883.Rank
import all Menger1927.External.Frechet.PlaneSets
import all Menger1927.External.Hahn1921.ComponentsOpen
import all Menger1927.External.HahnMazurkiewicz.IntervalImage
import all Menger1927.External.Hurewicz1926.Fundamentalsatz
import all Menger1927.External.Menger1924.Covering
import all Menger1927.External.Menger1925.Decomposition
import all Menger1927.External.Menger1925.OrderTwo
import all Menger1927.External.Menger1926.UniversalCurve
import all Menger1927.External.Moore1925.Decomposition
import all Menger1927.External.Sierpinski1916.Carpet
import all Menger1927.External.SierpinskiIrrationals.Embedding
import all Menger1927.External.Urysohn.HilbertSpace
import all Menger1927.Introduction
import all Menger1927.PartI.Delta.Graph
import all Menger1927.PartI.Delta.Pieces
import all Menger1927.PartI.Examples
import all Menger1927.PartI.Examples.Brouwer
import all Menger1927.PartI.Examples.Spiral
import all Menger1927.PartI.Remarks
import all Menger1927.PartI.SatzAlpha
import all Menger1927.PartI.SatzBeta
import all Menger1927.PartI.SatzDelta
import all Menger1927.PartI.SatzEpsilon
import all Menger1927.PartI.SatzGamma
import all Menger1927.PartI.Setup
import all Menger1927.PartI.Theorem
import all Menger1927.PartII.Carpet
import all Menger1927.PartII.CarpetSquares
import all Menger1927.PartII.Defs
import all Menger1927.PartII.EmptyInterior
import all Menger1927.PartII.OrderTwo
import all Menger1927.PartII.Semicontinuum
import all Menger1927.PartII.Sponge
import all Menger1927.PartII.Ternary
import all Menger1927.PartII.Tetrahedron
import all Menger1927.PartII.Tetrahedron.Construction
import all Menger1927.PartII.Tetrahedron.Coordinates
import all Menger1927.PartII.Tetrahedron.Curve
import all Menger1927.PartII.Trees
import all Menger1927.PartII.Trees.ArcSum
import all Menger1927.PartII.Trees.Choices
import all Menger1927.PartII.Trees.Limit
import all Menger1927.PartII.Trees.Segments
import all Menger1927.PartII.Trees.UniversalCharacterization
import all Menger1927.PartII.Trees.UniversalComponents
import all Menger1927.PartII.Trees.UniversalDecomposition
import all Menger1927.PartII.Trees.UniversalEmbedding
import all Menger1927.PartII.Trees.UniversalLiteral
import all Menger1927.PartII.Trees.UniversalMatching
import all Menger1927.PartII.Trees.UniversalNoOmega
import all Menger1927.PartII.Trees.UniversalSystem
import all Menger1927.PartII.Trees.UniversalTreeB
import all Menger1927.PartII.Universal
import all Menger1927.PartIII.Defs
import all Menger1927.PartIII.Examples
import all Menger1927.PartIII.Genus
import all Menger1927.PartIII.GenusCurves
import all Menger1927.PartIII.Type
import all Menger1927.PartIII.TypeExample.Function
import all Menger1927.PartIII.TypeExample.Space
import all Menger1927.Solution

/-!
# Axiom and dependency audit

Run with `lake env lean scripts/Audit.lean` after `lake build`.

For every numbered result of the paper, this prints the axioms it depends on and the results from
prior work (`External/`) that it uses, whether proved there or, in a conditional formalization,
assumed as hypotheses of its statement. It then checks every declaration of the library and the
theorems that Palomar's comparator checks. The run fails if any of them depends on an axiom other
than Lean's standard `propext`, `Classical.choice` and `Quot.sound` (a `sorry` shows up as the
axiom `sorryAx`). Its table of results is the source of the report's dependency table.

It also writes the *route* of every numbered result to `.lake/route_deps.tsv`: the other
numbered results that its proof uses, found by following the proof through the library's helper
lemmas and stopping at numbered results, together with the TeX label that the result's docstring
names in backticks. `route_check.py` (in the skill's `scripts/`) compares these routes with the
results that the paper's proofs cite.

The library's modules are imported with `import all`, which makes the proofs of their theorems
available: the module system does not export them otherwise. The traversal tests membership in a
precomputed set of the library's constants; looking up each constant's module instead
(`Environment.getModuleIdxFor?`) makes the interpreted script take minutes.

Keep one `import all` line per module of the libraries, each on its own line: a module that is
missing is still imported through the others, but without its proofs, and the audit then misses the
axioms and the routes inside them. The CI template checks the list.
-/

open Lean Elab Command

namespace Audit

/-- The results from prior work, with a short label: the theorems proved in `External/` or, when
general, in `Basic/`, and, in a conditional formalization, the propositions assumed as hypotheses.
The traversal stops at them. -/
meta def externalResults : List (String × Name) :=
  [("hahn1921-components-open", ``External.Hahn1921.isOpen_connectedComponentIn),
   ("menger1925-decomposition", ``External.Menger1925.exists_finite_decomposition),
   ("menger1925-locally-connected", ``External.Menger1925.locallyConnectedSpace_of_isRegularCurve),
   ("urysohn1922-order-two", ``External.Menger1925.subsingleton_or_arc_or_circle_of_orderLE_two),
   ("sierpinski1921-irrationals",
    ``External.SierpinskiIrrationals.irrationalsUnitInterval_universal),
   ("urysohn1924-hilbert-space", ``External.Urysohn.hilbertSpace_universal),
   ("menger1926-sponge", ``External.Menger1926.exists_isEmbedding_universalCurve),
   ("sierpinski1916-carpet", ``External.Sierpinski1916.carpet_universal),
   ("frechet1910-plane-sets", ``External.Frechet.nonempty_homeomorph_compl_of_countable_dense),
   ("moore1925-decompositions", ``External.Moore1925.nonempty_decompositionSpace_homeomorph_plane),
   ("hahn-mazurkiewicz", ``External.HahnMazurkiewicz.locallyConnectedSpace_iff_isIntervalImage),
   ("cantor1883-derived-sets", ``External.Cantor1883.exists_isLeast_iteratedDerivedSet_eq_empty),
   ("cantor1883-derived-sets-compact",
    ``External.Cantor1883.exists_isLeast_iteratedDerivedSet_eq_empty_of_isCompact),
   ("hurewicz1926-fundamentalsatz", ``External.Hurewicz1926.fundamentalsatz),
   ("menger1924-covering", ``External.Menger1924.exists_countable_cover)]

/-- The numbered results of the paper, in the order of the paper. -/
meta def paperResults : List (String × Name) :=
  [("intro:zero-dim", ``Menger1927.intro_zero_dim),
   ("intro:one-dim", ``Menger1927.intro_one_dim),
   ("intro:curve-subspace", ``Menger1927.intro_curve_subspace),
   ("I:at-most-n", ``Menger1927.not_exists_leg_succ_of_hasOrder),
   ("thm:I", ``Menger1927.theorem_I_leg),
   ("thm:I-omega", ``Menger1927.theorem_I_omega),
   ("thm:I-order", ``Menger1927.theorem_I_order),
   ("I:spiral", ``Menger1927.spiral_example),
   ("I:brouwer", ``Menger1927.brouwer_example),
   ("I:setup", ``Menger1927.exists_isMengerSequence),
   ("I:setup-order", ``Menger1927.IsMengerSequence.eventually_eq_of_hasOrder),
   ("I:setup-omega", ``Menger1927.IsMengerSequence.monotone_and_tendsto),
   ("I:arc-at-p", ``Menger1927.exists_isArc_end),
   ("satz:alpha", ``Menger1927.satz_alpha),
   ("I:Rk-closed", ``Menger1927.isClosed_annulus),
   ("I:Rk-compact", ``Menger1927.isCompact_annulus),
   ("I:Rk-regular", ``Menger1927.annulus_isRegularPoint),
   ("I:Rk-components", ``Menger1927.finite_connectedComponents_annulus),
   ("I:Rk-open-comp", ``Menger1927.isOpen_connectedComponentIn_annulus),
   ("I:Rk-nbhd", ``Menger1927.nbhd_of_separating),
   ("I:Rk-conn", ``Menger1927.annulus_nPointConnected),
   ("satz:beta", ``Menger1927.satz_beta),
   ("I:arc-characterization", ``Menger1927.isArc_iff_not_isPreconnected_sdiff),
   ("I:arcs-irreducible", ``Menger1927.isIrreduciblyNPointConnected_iUnion_arcs),
   ("I:arcs-reducible", ``Menger1927.exists_ssubset_nPointConnected),
   ("satz:gamma", ``Menger1927.satz_gamma),
   ("satz:delta", ``Menger1927.satz_delta_arcGraph),
   ("satz:delta", ``Menger1927.satz_delta),
   ("delta:base-ge", ``Menger1927.n_le_degree),
   ("delta:base-ge", ``Menger1927.card_edgeFinset_ge),
   ("delta:base-eq", ``Menger1927.eq_iUnion_arcs_of_degree_eq),
   ("delta:base-eq", ``Menger1927.exists_paths_of_card_edgeFinset_eq),
   ("delta:irreducible", ``Menger1927.exists_irreducible_part),
   ("delta:irreducible", ``Menger1927.exists_irreducible),
   ("delta:s", ``Menger1927.exists_pointPiece_not_mem),
   ("delta:s", ``Menger1927.exists_vertex_not_mem),
   ("delta:S", ``Menger1927.exists_separating_pointPieces),
   ("delta:S", ``Menger1927.exists_separating),
   ("delta:K1-conn", ``Menger1927.sideGraph_isNConnectedBetween),
   ("delta:K1-deg", ``Menger1927.sideGraph_lt),
   ("delta:combine", ``Menger1927.hasDisjointPaths_of_sides),
   ("beta:system", ``Menger1927.exists_mengerSystem),
   ("beta:closure-open", ``Menger1927.MengerSystem.closure_open),
   ("beta:Ck", ``Menger1927.MengerSystem.star_mem_nhds_and_diam_le),
   ("beta:Ck-continuum", ``Menger1927.MengerSystem.isCompact_star),
   ("beta:ordinary-sub", ``Menger1927.exists_ordinaryCurve_joining),
   ("satz:epsilon", ``Menger1927.satz_epsilon),
   ("ext:hahn1921-components-open", ``External.Hahn1921.isOpen_connectedComponentIn),
   ("ext:menger1925-decomposition", ``External.Menger1925.exists_finite_decomposition),
   ("ext:menger1925-locally-connected",
    ``External.Menger1925.locallyConnectedSpace_of_isRegularCurve),
   ("II:finite", ``Menger1927.finite_not_universal),
   ("II:finite-dim", ``Menger1927.finiteDimensional_not_universal),
   ("II:sierpinski-irr", ``External.SierpinskiIrrationals.irrationalsUnitInterval_universal),
   ("II:urysohn", ``External.Urysohn.hilbertSpace_universal),
   ("thm:II-sponge", ``Menger1927.theorem_II_sponge),
   ("II:sponge-universal", ``Menger1927.mengerSponge_universal),
   ("II:menger1926", ``External.Menger1926.exists_isEmbedding_universalCurve),
   ("II:sponge-inner", ``Menger1927.spongeDigits_iff),
   ("II:sponge-inner-count", ``Menger1927.card_compl_spongeDigits),
   ("II:sponge-count", ``Menger1927.ncard_spongeCubes),
   ("II:sponge-construction", ``Menger1927.spongeStepPaper_eq),
   ("II:sponge-bridge", ``Menger1927.mengerSponge_eq_universalCurve),
   ("II:carpet-curves", ``Menger1927.carpet_contains_plane_curves),
   ("II:sierpinski1916", ``External.Sierpinski1916.carpet_universal),
   ("II:carpet", ``Menger1927.theorem_II_carpet),
   ("II:carpet-squares", ``Menger1927.carpet_contains_of_no_square),
   ("II:carpet-reduction", ``Menger1927.carpet_reduction),
   ("II:frechet", ``External.Frechet.nonempty_homeomorph_compl_of_countable_dense),
   ("II:carpet-M", ``Menger1927.carpetM_isGδ),
   ("II:carpet-M-homeo", ``Menger1927.carpetM_homeomorph),
   ("II:carpet-moore", ``Menger1927.carpetDecomposition_homeomorph_plane),
   ("II:moore", ``External.Moore1925.nonempty_decompositionSpace_homeomorph_plane),
   ("II:carpet-usc", ``Menger1927.carpetDecomposition_isUpperSemicontinuous),
   ("II:carpet-dense", ``Menger1927.carpetSquareClasses_countable_dense),
   ("II:carpet-M-image", ``Menger1927.carpetM_embedding),
   ("II:carpet-inner", ``Menger1927.carpetDigits_iff),
   ("II:carpet-bridge", ``Menger1927.sierpinskiCarpet_eq_carpet),
   ("II:carpet-construction", ``Menger1927.carpetStepPaper_eq),
   ("II:order2", ``Menger1927.order2_finitely_many_types),
   ("II:order2-circle", ``Menger1927.circle_universal_order2),
   ("II:kurven-order2", ``External.Menger1925.subsingleton_or_arc_or_circle_of_orderLE_two),
   ("II:tetrahedron", ``Menger1927.tetrahedralCurve_order_six),
   ("II:tetra-split", ``Menger1927.tetrahedron_eq_union),
   ("II:tetra-construction", ``Menger1927.tetraStepPaper_eq),
   ("II:tetra-decomp", ``Menger1927.tetrahedralCurve_decomposition),
   ("thm:II-trees", ``Menger1927.theorem_II_trees_universal),
   ("thm:II-trees-segments", ``Menger1927.theorem_II_trees_segments),
   ("thm:II-trees-iff", ``Menger1927.theorem_II_trees_iff),
   ("thm:II-trees-iff", ``Menger1927.theorem_II_trees_iff_arcs),
   ("II:trees-choices", ``Menger1927.exists_isTreeSystem),
   ("II:trees-B-tree", ``Menger1927.treeB_isTreeCurve),
   ("II:trees-B-lc", ``Menger1927.treeB_locallyConnected),
   ("II:trees-B-circle", ``Menger1927.treeB_not_containsCircle),
   ("II:trees-B-dense", ``Menger1927.treeB_branchPoints_dense),
   ("II:trees-embed", ``Menger1927.treeB_universal),
   ("II:trees-embed", ``Menger1927.IsTarget.exists_isEmbedding),
   ("II:trees-embed-arc", ``Menger1927.exists_isArc_isEndPoint),
   ("II:trees-components", ``Menger1927.isTreeCurve_closure_components),
   ("II:trees-unique", ``Menger1927.nonempty_homeomorph_of_dense_branchPoints),
   ("II:trees-unique", ``Menger1927.IsTreeSystem.nonempty_homeomorph),
   ("II:trees-universal-B", ``Menger1927.treeB_embedding_of_universal),
   ("II:trees-literal", ``Menger1927.TreesIffLiteral),
   ("II:trees-literal", ``Menger1927.not_treesIffLiteral),
   ("II:trees-literal", ``Menger1927.treesIffLiteral_iff),
   ("II:trees-literal", ``Menger1927.not_treesIffLiteral_one),
   ("II:trees-no-omega", ``Menger1927.exists_universal_noOmega),
   ("II:trees-no-omega-iff", ``Menger1927.universal_noOmega_iff),
   ("II:trees-no-omega-literal", ``Menger1927.UniversalNoOmegaIffLiteral),
   ("II:trees-no-omega-literal", ``Menger1927.not_universalNoOmegaIffLiteral),
   ("II:trees-sum", ``Menger1927.isTreeCurve_eq_semicontinuum_union),
   ("II:semicontinuum", ``Menger1927.theorem_II_semicontinuum),
   ("II:semicontinuum-regular", ``Menger1927.semicontinuum_of_isRegularCurve),
   ("II:hahn-mazurkiewicz", ``External.HahnMazurkiewicz.locallyConnectedSpace_iff_isIntervalImage),
   ("III:cantor", ``External.Cantor1883.exists_isLeast_iteratedDerivedSet_eq_empty),
   ("III:cantor-compact",
    ``External.Cantor1883.exists_isLeast_iteratedDerivedSet_eq_empty_of_isCompact),
   ("III:cantor-noncompact", ``External.Cantor1883.exists_isLeast_eq_omega0),
   ("III:genus1", ``Menger1927.theorem_III_genus_one),
   ("III:isolated-genus", ``Menger1927.theorem_III_isolated_genus),
   ("III:genus-countable", ``Menger1927.theorem_III_genus_countable),
   ("III:boundary-rank", ``Menger1927.theorem_III_boundary_rank),
   ("III:type-exists", ``Menger1927.theorem_III_type_exists),
   ("III:type-exists-cone", ``Menger1927.cone_hasType),
   ("III:type-exists-omega", ``Menger1927.theorem_III_type_exists_omega),
   ("III:sine", ``Menger1927.theorem_III_sine),
   ("III:sine-graph", ``Menger1927.sineCurve_graph),
   ("III:limit-genus", ``Menger1927.theorem_III_limit_genus),
   ("III:limit-isolated", ``Menger1927.theorem_III_limit_isolated),
   ("III:types", ``Menger1927.theorem_III_types),
   ("III:type-order", ``Menger1927.theorem_III_type_order),
   ("III:type-unique", ``Menger1927.theorem_III_type_unique),
   ("III:fundamentalsatz", ``External.Hurewicz1926.fundamentalsatz),
   ("III:system", ``Menger1927.theorem_III_system),
   ("thm:III-genus", ``Menger1927.theorem_III_genus),
   ("III:condensed", ``Menger1927.theorem_III_condensed),
   ("III:genus-continuum", ``Menger1927.theorem_III_genus_continuum),
   ("III:genus-curves", ``Menger1927.theorem_III_genus_curves),
   ("III:genus-curves", ``Menger1927.hasGenusDecomposition_of_forall_genusLE),
   ("III:genus-curves", ``Menger1927.genusLE_of_hasGenusDecomposition),
   ("III:genus-curves-literal", ``Menger1927.GenusCurvesLiteral),
   ("III:genus-curves-literal", ``Menger1927.not_genusCurvesLiteral),
   ("III:genus-curves-literal", ``Menger1927.not_genusCurves_open),
   ("III:genus-curves-literal", ``Menger1927.unitInterval_genusCurvesLiteral_counterexample),
   ("III:covering", ``External.Menger1924.exists_countable_cover),
   ("thm:III-type", ``Menger1927.theorem_III_type),
   ("thm:III-type", ``Menger1927.theorem_III_type_omega),
   ("III:remark-type2", ``Menger1927.theorem_III_remark_type2),
   ("III:remark-type2-literal", ``Menger1927.RemarkType2Literal),
   ("III:remark-type2-literal", ``Menger1927.not_remarkType2Literal),
   ("III:remark-type2-literal", ``Menger1927.remarkType2Literal_iff),
   ("III:remark-type2-literal", ``Menger1927.TypeExample.exists_curve)]

/-- The theorems that Palomar's comparator checks (`theorem_names` of
`palomar/Menger1927/comparator.json`), as the Solution restates them. -/
meta def solutionResults : List Name :=
  [``Menger1927Challenge.intro_one_dim,
   ``Menger1927Challenge.theorem_I_leg,
   ``Menger1927Challenge.theorem_I_omega,
   ``Menger1927Challenge.theorem_I_order,
   ``Menger1927Challenge.satz_beta,
   ``Menger1927Challenge.satz_delta,
   ``Menger1927Challenge.mengerSponge_universal,
   ``Menger1927Challenge.ncard_spongeCubes,
   ``Menger1927Challenge.theorem_II_carpet,
   ``Menger1927Challenge.theorem_II_trees_universal,
   ``Menger1927Challenge.theorem_II_trees_iff,
   ``Menger1927Challenge.theorem_III_genus_one,
   ``Menger1927Challenge.theorem_III_genus,
   ``Menger1927Challenge.theorem_III_type]

/-- Lean's standard axioms. -/
meta def standardAxioms : List Name := [``propext, ``Classical.choice, ``Quot.sound]

/-- Whether `m` is a module of the libraries: under the root `Menger1927` (`Basic/`, `External/`,
the paper's library and the Solution), but not the Challenge, or under the root of a library that
this repository requires. -/
meta def isLibraryModule (m : Name) : Bool :=
  m != `Menger1927.Challenge &&
    [`Menger1927, `ContinuumTheory, `DimensionTheory, `NetSciGraphTheory, `NetworkScience].any
      (·.isPrefixOf m)

/-- The constants declared in the library. -/
meta def libraryConstants (env : Environment) : NameSet := Id.run do
  let mut s : NameSet := {}
  for m in env.header.moduleNames, d in env.header.moduleData do
    if isLibraryModule m then
      for c in d.constNames do
        s := s.insert c
  return s

/-- The constants used by the type and the value of `c`. -/
meta def usedConstants (env : Environment) (c : Name) : Array Name :=
  match env.find? c with
  | some (.thmInfo t) => t.type.getUsedConstants ++ t.value.getUsedConstants
  | some (.defnInfo d) => d.type.getUsedConstants ++ d.value.getUsedConstants
  | some (.opaqueInfo o) => o.type.getUsedConstants ++ o.value.getUsedConstants
  | some (.inductInfo i) => i.type.getUsedConstants ++ i.ctors.toArray
  | some ci => ci.type.getUsedConstants
  | none => #[]

/-- The external results reached from `root` through constants of the library, without looking
inside the proofs of the external results themselves. `deps` caches the constants of the library
that each constant uses, across calls. -/
meta def externalUses (env : Environment) (library : NameSet) (deps : NameMap (Array Name))
    (root : Name) :
    List Name × NameMap (Array Name) := Id.run do
  let externals := externalResults.map (·.2)
  let mut deps := deps
  let mut visited : NameSet := {}
  let mut stack : List Name := [root]
  let mut found : NameSet := {}
  while true do
    match stack with
    | [] => break
    | c :: rest =>
      stack := rest
      if visited.contains c then continue
      visited := visited.insert c
      if c != root && externals.contains c then
        found := found.insert c
        continue
      let ds := match deps.find? c with
        | some ds => ds
        | none => (usedConstants env c).filter library.contains
      deps := deps.insert c ds
      for d in ds do
        if !visited.contains d then stack := d :: stack
  return (externalResults.filterMap fun (_, n) => if found.contains n then some n else none, deps)

/-- Where `#audit` writes the routes, relative to the project root (`.lake/` is not committed). -/
meta def routeFile : System.FilePath := ".lake/route_deps.tsv"

/-- The numbered results that the proof of `root` uses: those reached from it through constants
of the library, without looking inside the proofs of numbered results themselves. -/
meta def resultUses (env : Environment) (library results : NameSet) (root : Name) :
    Array Name := Id.run do
  let mut visited : NameSet := {}
  let mut stack : List Name := (usedConstants env root).toList
  let mut found : Array Name := #[]
  while true do
    match stack with
    | [] => break
    | c :: rest =>
      stack := rest
      if visited.contains c || c == root then continue
      visited := visited.insert c
      if results.contains c then
        found := found.push c
        continue
      if !library.contains c then continue
      for d in usedConstants env c do
        if !visited.contains d then stack := d :: stack
  return found

/-- The code spans of the docstring of `c` that contain no space or comma: the candidates for its
TeX label. -/
meta def docLabels (env : Environment) (c : Name) : IO (Array String) := do
  let some doc ← findDocString? env c | return #[]
  let mut out : Array String := #[]
  let mut inside := false
  for part in doc.splitOn "`" do
    if inside && !part.isEmpty && !part.any (fun ch => ch.isWhitespace || ch == ',') then
      out := out.push part
    inside := !inside
  return out

elab "#audit" : command => do
  let env ← getEnv
  let mut bad : Array Name := #[]
  let library := libraryConstants env
  let mut deps : NameMap (Array Name) := {}
  let mut rows : Array String := #["| Result | Lean | Results from prior work used | Axioms |",
    "| --- | --- | --- | --- |"]
  for (label, n) in paperResults do
    let axs ← liftCoreM <| collectAxioms n
    if axs.any (!standardAxioms.contains ·) then bad := bad.push n
    let (uses, deps') := externalUses env library deps n
    deps := deps'
    let usesStr := if uses.isEmpty then "–" else ", ".intercalate (uses.map fun u => s!"`{u}`")
    let axStr := ", ".intercalate (axs.toList.map toString)
    rows := rows.push s!"| {label} | `{n}` | {usesStr} | {axStr} |"
  for n in solutionResults ++ externalResults.map (·.2) do
    let axs ← liftCoreM <| collectAxioms n
    if axs.any (!standardAxioms.contains ·) then bad := bad.push n
  -- Every declaration of the library, including private and auxiliary ones.
  for c in library do
    let axs ← liftCoreM <| collectAxioms c
    if axs.any (!standardAxioms.contains ·) then bad := bad.push c
  -- The routes: for each numbered result, its docstring's labels and the results it uses.
  let results : NameSet := paperResults.foldl (fun s p => s.insert p.2) {}
  let mut routes : Array String := #[]
  for (label, n) in paperResults do
    let labels ← docLabels env n
    let uses := resultUses env library results n
    routes := routes.push (s!"{label}\t{n}\t{",".intercalate labels.toList}\t" ++
      ",".intercalate (uses.map toString).toList)
  IO.FS.createDirAll ".lake"
  IO.FS.writeFile routeFile ("\n".intercalate routes.toList ++ "\n")
  logInfo ("\n".intercalate rows.toList ++
    s!"\n\nChecked {library.size} declarations of the library: " ++
    (if bad.isEmpty then "all use only the standard axioms." else "see the error."))
  unless bad.isEmpty do
    throwError m!"non-standard axioms used by: {bad}"

end Audit

#audit
