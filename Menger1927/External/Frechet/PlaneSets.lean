module

public import ContinuumTheory.Plane.CountableDense
public import Mathlib.Analysis.InnerProductSpace.PiL2

/-! # Fréchet: plane sets with countable dense complements

The theorem that Menger 1927 cites on p. 107 as "einem bekannten Satz von Fréchet zufolge", with no
reference: all plane sets whose complements are countable and dense in the plane are homeomorphic
to one another.

The source is M. Fréchet, *Les dimensions d'un ensemble abstrait*, Math. Ann. 68 (1910), 145-168,
p. 158, 2°: "Tout ensemble plan dont l'ensemble complémentaire est un ensemble dénombrable dense
dans tout le plan est homéomorphe de `Δ₂`", where `Δ₂` is the set "des points de `R₂` dont les
coordonnées ne sont pas toutes deux rationnelles", the complement of `ℚ²`. The pairwise form stated
here is equivalent: `ℚ²` is countable and dense in the plane. Fréchet extends the theorem to `R_n`
on p. 159.

The proof is Fréchet's (p. 159), with a preparation that it needs. He first matches the points of
the two countable sets so that "les signes des différences des coordonnées de même rang se
conservent", and then obtains the homeomorphism of the complements by passing to limits. Such a
matching with `ℚ²` does not exist for every countable dense set, since `ℚ²` has different points
with the same abscissa and the other set may have none. The coordinates are therefore changed
linearly first, for each of the two sets, so that two different points of the set have different
abscissas and different ordinates; then Cantor's back-and-forth method gives the matching. Its limit
is a homeomorphism of the plane onto itself, increasing in each coordinate, that maps one countable
set onto the other (`exists_homeomorph_image_eq_of_countable_dense` of the package ContinuumTheory,
in every finite-dimensional space).
-/

@[expose] public section

open Set

namespace External.Frechet

/-- **Theorem** (`II:frechet`, p. 107; Fréchet 1910, p. 158, 2°). "Alle ebenen Mengen mit
abzählbaren, überall dichten Komplementen [sind] untereinander homöomorph": if `C₁` and `C₂` are
countable dense subsets of the plane, their complements are homeomorphic. -/
theorem nonempty_homeomorph_compl_of_countable_dense {C₁ C₂ : Set (EuclideanSpace ℝ (Fin 2))}
    (hC₁ : C₁.Countable) (hC₁' : Dense C₁) (hC₂ : C₂.Countable) (hC₂' : Dense C₂) :
    Nonempty (↥C₁ᶜ ≃ₜ ↥C₂ᶜ) :=
  _root_.nonempty_homeomorph_compl_of_countable_dense hC₁ hC₁' hC₂ hC₂'

end External.Frechet
