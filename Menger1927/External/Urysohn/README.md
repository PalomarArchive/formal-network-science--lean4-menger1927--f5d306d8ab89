# Urysohn: the Hilbert space as a universal separable metric space

Menger 1927 cites this theorem on p. 105 as "einem Urysohnschen Satz zufolge", without a reference.
It is Urysohn's embedding theorem, from his work on the metrization problem (P. Urysohn, *Zum
Metrisationsproblem*, Mathematische Annalen 94 (1925), 309-315).

## The statement

The Hilbert space is separable, and every separable metric space embeds in it.

| Lean | Statement |
| --- | --- |
| `External.Urysohn.hilbertSpace_universal` | `ℓ²` (Mathlib's `lp (fun _ : ℕ => ℝ) 2`) is separable, and every separable metric space has a topological embedding into it |

## How Menger 1927 uses it

As an example, at the start of Part II (p. 105), of a class of spaces with a universal member (the
claim `II:urysohn`): the separable spaces have one, the Hilbert space.
