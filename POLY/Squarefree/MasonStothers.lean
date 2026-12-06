/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import Mathlib.FieldTheory.IsAlgClosed.Basic

/-!
# The Mason–Stothers theorem with distinct roots, and Davenport's inequality

Let `F` be a field and `K` an algebraically closed field containing `F` (for instance an algebraic
closure). For `p ∈ F[X]` write `n₀(p)` for the number of distinct roots of `p` in `K`, that is
the cardinality `(p.rootSet K).ncard` of its root set. This file states (synopsis item 3.8):

* **Mason–Stothers**: if `a, b, c ∈ F[X]` are coprime with `a + b + c = 0` and `a', b', c'` are
  not all `0`, then `max(deg a, deg b, deg c) ≤ n₀(abc) - 1`;
* **Fermat's equation for polynomials**: in characteristic `0`, if `u, v, w` are coprime and not
  all constant then `uⁿ + vⁿ = wⁿ` forces `n ≤ 2`;
* **Davenport's inequality**: in characteristic `0`, if `f, g` are coprime and nonconstant then
  `deg(f³ - g²) ≥ deg f / 2 + 1`, with equality for `f = X² + 2`, `g = X³ + 3X`.

Mathlib's `Polynomial.abc` is the bound with the degree of the radical in place of `n₀(abc)`,
and `Polynomial.flt` is Fermat's equation for nonzero entries; over an imperfect field the degree
of the radical can exceed `n₀`, and the statement here is the sharper form. Coprimality of the
three polynomials is expressed by `IsCoprime a b`, which together with `a + b + c = 0` is
equivalent to pairwise coprimality.

## Main results

* `POLY.Polynomial.mason_stothers`: the Mason–Stothers theorem with `n₀(abc)`.
* `POLY.Polynomial.fermat_le_two`: Fermat's equation for polynomials in characteristic `0`.
* `POLY.Polynomial.davenport`: Davenport's inequality.
* `POLY.Polynomial.natDegree_davenport_example`: the equality case.

## References

* S. Lang, *Algebra*, rev. 3rd ed., §IV.7, Theorem 7.1, p. 194, and p. 195.
* V. V. Prasolov, *Polynomials*, Theorem 4.3.1, p. 154, Theorem 4.3.2, p. 155, and Theorem 4.3.3,
  p. 156.
-/

public section

open Polynomial

namespace POLY

namespace Polynomial

variable {F : Type*} [Field F]

/-- **Mason–Stothers theorem.** Let `a, b, c` be polynomials over a field `F` with
`a + b + c = 0`, `a` and `b` coprime, and `a', b', c'` not all zero. Then
`max(deg a, deg b, deg c) ≤ n₀(abc) - 1`, where `n₀(abc)` is the number of distinct roots of
`abc` in an algebraically closed field `K ⊇ F`. (Lang, §IV.7, Theorem 7.1, p. 194, over an
algebraically closed field of characteristic `0`; Prasolov, Theorem 4.3.1, p. 154.) -/
theorem mason_stothers (K : Type*) [Field K] [IsAlgClosed K] [Algebra F K] {a b c : F[X]}
    (hab : IsCoprime a b) (habc : a + b + c = 0)
    (hder : derivative a ≠ 0 ∨ derivative b ≠ 0 ∨ derivative c ≠ 0) :
    max a.natDegree (max b.natDegree c.natDegree) + 1 ≤ ((a * b * c).rootSet K).ncard := by
  sorry

/-- **Fermat's equation for polynomials.** Over a field of characteristic `0`, if `u` and `v` are
coprime, `u, v, w` are not all constant and `uⁿ + vⁿ = wⁿ`, then `n ≤ 2`. (Lang, p. 195;
Prasolov, Theorem 4.3.3, p. 156.) -/
theorem fermat_le_two [CharZero F] {u v w : F[X]} {n : ℕ} (huv : IsCoprime u v)
    (hconst : 0 < u.natDegree ∨ 0 < v.natDegree ∨ 0 < w.natDegree)
    (h : u ^ n + v ^ n = w ^ n) : n ≤ 2 := by
  sorry

/-- **Davenport's inequality.** Over a field of characteristic `0`, if `f` and `g` are coprime
and nonconstant, then `deg(f³ - g²) ≥ deg f / 2 + 1`. (Lang, p. 195; Prasolov, Theorem 4.3.2,
p. 155.) -/
theorem davenport [CharZero F] {f g : F[X]} (hfg : IsCoprime f g) (hf : 0 < f.natDegree)
    (hg : 0 < g.natDegree) : f.natDegree + 2 ≤ 2 * (f ^ 3 - g ^ 2).natDegree := by
  sorry

/-- The identity `(X² + 2)³ - (X³ + 3X)² = 3X² + 8`, over any commutative ring. -/
theorem davenport_example {R : Type*} [CommRing R] :
    ((X ^ 2 + C 2) ^ 3 - (X ^ 3 + C 3 * X) ^ 2 : R[X]) = C 3 * X ^ 2 + C 8 := by
  simp only [map_ofNat]
  ring

/-- **Equality in Davenport's inequality.** In characteristic `0`, `f = X² + 2` and
`g = X³ + 3X` satisfy `deg(f³ - g²) = deg f / 2 + 1`. (Prasolov, Theorem 4.3.2, p. 155.) -/
theorem natDegree_davenport_example [CharZero F] :
    2 * ((X ^ 2 + C 2) ^ 3 - (X ^ 3 + C 3 * X) ^ 2 : F[X]).natDegree =
      (X ^ 2 + C 2 : F[X]).natDegree + 2 := by
  rw [davenport_example]
  have h1 : (C 3 * X ^ 2 + C 8 : F[X]).natDegree = 2 := by
    compute_degree!
  have h2 : (X ^ 2 + C 2 : F[X]).natDegree = 2 := by
    compute_degree!
  rw [h1, h2]

end Polynomial

end POLY
