# Hahn and Mazurkiewicz: the continuous images of `[0, 1]`

H. Hahn, *Mengentheoretische Charakterisierung der stetigen Kurve*, Sitzungsberichte der
Akademie der Wissenschaften in Wien, Mathematisch-naturwissenschaftliche Klasse, Abteilung IIa,
123 (1914), 2433-2489, and S. Mazurkiewicz, *Sur les lignes de Jordan*, Fundamenta Mathematicae 1
(1920), 166-209. Menger 1927 uses their theorem on p. 111, without a reference.

## The statement

A compact connected metric space is locally connected if and only if it is a continuous image of
the unit interval.

| Lean | Statement |
| --- | --- |
| [`External.HahnMazurkiewicz.locallyConnectedSpace_iff_isIntervalImage`](IntervalImage.lean#L29) | a compact connected metric space is locally connected exactly when it is a continuous image of `[0, 1]` ([`IsIntervalImage`](https://github.com/vltanh/lean4-continuum-theory/blob/a26c5b270e9056024bcc7347b0cf1199f499ad74/palomar/PeanoContinua/Challenge.lean#L95)) |

The proof is a textbook one (S. Willard, *General Topology*, Theorem 31.5): a locally connected
continuum is a continuous image of the Cantor set, and the map extends over the gaps of the Cantor
set by small paths; conversely, a continuous map of `[0, 1]` onto the space is a quotient map.

## How Menger 1927 uses it

On p. 111 the paper calls the same curves "im kleinen zusammenhängend" and "stetig durchlaufbar":
"jede im kleinen zusammenhängende Kurve, zu deren sämtlichen Punkten beliebig kleine Umgebungen mit
abzählbaren Begrenzungen existieren, oder, wie wir statt dessen auch sagen, jede stetig
durchlaufbare halbreguläre Kurve". The statement of that page,
[`Menger1927.theorem_II_semicontinuum`](../../PartII/Semicontinuum.lean#L94) (in [`Menger1927/PartII/Semicontinuum.lean`](../../PartII/Semicontinuum.lean)), assumes local
connectedness; by this theorem, the curves it covers are the semiregular curves that are continuous
images of `[0, 1]`.
