# Urysohn: the Hilbert space as a universal separable metric space

Menger 1927 cites this theorem on p. 105 as "einem Urysohnschen Satz zufolge", without a reference.
It is the theorem of P. Urysohn, *Der Hilbertsche Raum als Urbild der metrischen Räume*,
Mathematische Annalen 92 (1924), 302-304.

## The statement

The Hilbert space is separable, and every separable metric space embeds in it.

| Lean | Statement |
| --- | --- |
| [`External.Urysohn.hilbertSpace_universal`](HilbertSpace.lean#L28) | `ℓ²` (Mathlib's `lp (fun _ : ℕ => ℝ) 2`) is separable, and every separable metric space has a topological embedding into it |

The proof goes through the Hilbert cube: a separable metric space embeds in `[0, 1]^ℕ` by its
distances to the points of a dense sequence, and `[0, 1]^ℕ` embeds in `ℓ²` by `x ↦ (xₙ / 2ⁿ)`.

## How Menger 1927 uses it

As an example, at the start of Part II (p. 105), of a class of spaces with a universal member (the
claim `II:urysohn`): the separable spaces have one, the Hilbert space.
