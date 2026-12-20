# Cantor: countable closed sets have derived sets that vanish

Menger 1927 cites it as "das Cantorsche Theorem", without a reference (p. 111). It is Cantor's
theorem on the derived sets of countable closed sets, from G. Cantor, *Über unendliche, lineare
Punktmannichfaltigkeiten*, Mathematische Annalen 21 (1883), with the decomposition of closed sets
of I. Bendixson, *Quelques théorèmes de la théorie des ensembles de points*, Acta Mathematica 2
(1883).

| Lean | Statement | Use in Menger 1927 |
| --- | --- | --- |
| `External.Cantor1883.exists_isLeast_iteratedDerivedSet_eq_empty` | in a separable complete metric space, a closed countable set has a least ordinal `α` with empty `α`-th derived set, and `α < ω₁` | p. 111: the genus of a semiregular point is an ordinal of the first or second number class |
| `External.Cantor1883.exists_isLeast_iteratedDerivedSet_eq_empty_of_isCompact` | for a compact countable set, that least ordinal is moreover `0` or a successor | p. 111 ("und zwar eine isolierte Zahl"), p. 112 (the first empty derived set of each boundary is of isolated order) |
| `External.Cantor1883.exists_isLeast_eq_omega0` | a closed countable set of real numbers whose least such ordinal is `ω` | shows that the isolatedness needs compactness |

The derived sets are Mathlib's `iteratedDerivedSet`; on closed sets they are Cantor's, and the
paper's `transfiniteDerivedSet` (`transfiniteDerivedSet_eq_iteratedDerivedSet`). Menger states the
theorem in a separable complete space, with "eine isolierte Zahl" for every closed countable set;
every set he applies it to is a closed subset of a compact curve, hence compact.
