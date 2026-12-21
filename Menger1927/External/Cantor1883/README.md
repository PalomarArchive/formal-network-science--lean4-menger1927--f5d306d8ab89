# Cantor: countable closed sets have derived sets that vanish

Menger 1927 cites it as "das Cantorsche Theorem", without a reference (p. 111). It is Theorem C' of
G. Cantor, *Ueber unendliche, lineare Punktmannichfaltigkeiten*, Nr. 6, Mathematische Annalen 23
(1884), 453-488 (§ 17, p. 471): for a closed set of the first power there is a least number `α` of
the first or second number class with empty `α`-th derived set. It carries over to closed sets
Theorem C of § 16 on the sets with a countable first derived set, which is proved there
(pp. 463-465). Cantor states Theorem C without proof in Nr. 5, Mathematische Annalen 21 (1883),
545-591 (§ 3, pp. 551-552). The decomposition of closed sets into a perfect and a countable set is
also in I. Bendixson, *Quelques théorèmes de la théorie des ensembles de points*, Acta Mathematica 2
(1883), 415-429.

That the least `α` has a predecessor ("eine isolierte Zahl") is Cantor's too (1884, § 16,
pp. 468-469). He states it for every set with a countable first derived set, and proves it by
Theorem I of § 15 (p. 454), which is about sets in a bounded part of the space.

| Lean | Statement | Use in Menger 1927 |
| --- | --- | --- |
| [`External.Cantor1883.exists_isLeast_iteratedDerivedSet_eq_empty`](Rank.lean#L57) | in a separable complete metric space, a closed countable set has a least ordinal `α` with empty `α`-th derived set, and `α < ω₁` | p. 111: the genus of a semiregular point is an ordinal of the first or second number class |
| [`External.Cantor1883.exists_isLeast_iteratedDerivedSet_eq_empty_of_isCompact`](Rank.lean#L65) | for a compact countable set, that least ordinal is moreover `0` or a successor | p. 111 ("und zwar eine isolierte Zahl"), p. 112 (the first empty derived set of each boundary is of isolated order) |
| [`External.Cantor1883.exists_isLeast_eq_omega0`](Rank.lean#L75) | a closed countable set of real numbers whose least such ordinal is `ω` | shows that the isolatedness needs compactness |

The derived sets are Mathlib's `iteratedDerivedSet`; on closed sets they are Cantor's, and the
paper's [`transfiniteDerivedSet`](https://github.com/vltanh/lean4-continuum-theory/blob/a26c5b270e9056024bcc7347b0cf1199f499ad74/palomar/RegularCurves/Challenge.lean#L144) ([`transfiniteDerivedSet_eq_iteratedDerivedSet`](https://github.com/vltanh/lean4-continuum-theory/blob/a26c5b270e9056024bcc7347b0cf1199f499ad74/ContinuumTheory/Order/Genus.lean#L51)). Menger states the
theorem in a separable complete space, with "eine isolierte Zahl" for every closed countable set;
every set he applies it to is a closed subset of a compact curve, hence compact. In his *Bericht
über die Dimensionstheorie*, Jahresbericht der Deutschen Mathematiker-Vereinigung 35 (1926), p.
129, he states the second part for compact sets.

The proof counts the orders at which a point disappears, as Cantor's does: there are only countably
many, so the derived sets of a countable closed set are constant from some order below `ω₁` on. The
constant value is a perfect countable set, which is empty by Baire's theorem, where Cantor uses
that a perfect set is uncountable (his Theorem A). At a limit order, the compact derived sets that
precede it, if none is empty, have a common point; Cantor finds this point by successive
subdivision of a bounded region (Theorem I).
