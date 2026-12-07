/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import Mathlib.Algebra.Polynomial.Degree.Defs
public import Mathlib.Algebra.GroupWithZero.NonZeroDivisors

import Mathlib.Algebra.Polynomial.Degree.Operations
import Mathlib.Tactic.Ring

/-!
# Pseudo-division of polynomials

Let `R` be a commutative ring and `f, g ∈ R[X]` with `g ≠ 0`, `m = deg g`, `n = deg f`,
`b = lc(g)` and `δ = max(n - m + 1, 0)`. Pseudo-division produces `q, r ∈ R[X]` with
`b^δ f = q g + r` and `deg r < m`, without dividing by `b`. The quotient and remainder are unique
when `b` is not a zero divisor, and every common divisor of `f` and `g` divides `r`. This is
synopsis item 2.2.

The algorithm is the division loop in which each step multiplies by `b` instead of dividing by
it: for `j = n - m, …, 1, 0`, with `c` the coefficient of `X^(m + j)` in the current remainder,
`q ← b q + c Xʲ` and `r ← b r - c Xʲ g`. Running time is not formalized.

## Main definitions

* `POLY.Polynomial.pseudoDivExponent f g`: the exponent `δ = n + 1 - m` (natural subtraction).
* `POLY.Polynomial.pseudoDivMod f g`: the pair (pseudo-quotient, pseudo-remainder).
* `POLY.Polynomial.pseudoQuo`, `POLY.Polynomial.pseudoRem`: its components.

## Main results

* `POLY.Polynomial.C_leadingCoeff_pow_mul_eq`: `b^δ f = q g + r`.
* `POLY.Polynomial.degree_pseudoRem_lt`: `deg r < deg g` for `g ≠ 0`.
* `POLY.Polynomial.eq_pseudoQuo_of_eq`: uniqueness of `q` and `r` when `b` is regular.
* `POLY.Polynomial.dvd_pseudoRem`: a common divisor of `f` and `g` divides `r`.

## Implementation notes

For `f = 0` the exponent is `1 - m` (as `natDegree 0 = 0`) rather than `0`; this does not
affect the statements, since then `q = r = 0`. The divisibility statement holds over every
commutative ring, which is more general than the integral-domain hypothesis of the synopsis.

## References

* N. Bourbaki, *Algebra II*, Ch. IV, §1, Proposition 10, p. A.IV.10.
* B. Mishra, *Algorithmic Algebra*, Theorem 5.2.1, p. 168.
* F. Winkler, *Polynomial Algorithms in Computer Algebra*, Theorem 2.2.2, p. 40.
* M. Mignotte, *Mathematics for Computer Algebra*, Theorem 3.1 bis, p. 92.
-/

public section

open Polynomial

namespace POLY

namespace Polynomial

variable {R : Type*} [CommRing R]

/-- The pseudo-division exponent `δ = deg f + 1 - deg g` (natural subtraction, so `δ = 0` when
`deg f < deg g`). -/
def pseudoDivExponent (f g : R[X]) : ℕ := f.natDegree + 1 - g.natDegree

/-- One step of pseudo-division by `g` at index `j`: with `c` the coefficient of `X^(m + j)` in
the current remainder `r` (where `m = deg g`), replace `(q, r)` by
`(lc(g) q + c Xʲ, lc(g) r - c Xʲ g)`. -/
noncomputable def pseudoDivStep (g : R[X]) (j : ℕ) (qr : R[X] × R[X]) : R[X] × R[X] :=
  (C g.leadingCoeff * qr.1 + C (qr.2.coeff (g.natDegree + j)) * X ^ j,
    C g.leadingCoeff * qr.2 - C (qr.2.coeff (g.natDegree + j)) * X ^ j * g)

/-- The state of pseudo-division of `f` by `g` after `k` steps, starting from `(0, f)`; the
step with number `k + 1` treats the index `j = δ - (k + 1)`. -/
noncomputable def pseudoDivModAux (f g : R[X]) : ℕ → R[X] × R[X]
  | 0 => (0, f)
  | k + 1 => pseudoDivStep g (pseudoDivExponent f g - (k + 1)) (pseudoDivModAux f g k)

/-- **Pseudo-division** of `f` by `g`: the pair `(q, r)` obtained after `δ` steps, so that
`lc(g)^δ f = q g + r` with `deg r < deg g` when `g ≠ 0`. -/
noncomputable def pseudoDivMod (f g : R[X]) : R[X] × R[X] :=
  pseudoDivModAux f g (pseudoDivExponent f g)

/-- The pseudo-quotient of `f` by `g`. -/
noncomputable def pseudoQuo (f g : R[X]) : R[X] := (pseudoDivMod f g).1

/-- The pseudo-remainder of `f` by `g`. -/
noncomputable def pseudoRem (f g : R[X]) : R[X] := (pseudoDivMod f g).2

/-- The pseudo-division exponent is `deg f + 1 - deg g`. -/
theorem pseudoDivExponent_def (f g : R[X]) :
    pseudoDivExponent f g = f.natDegree + 1 - g.natDegree := by
  rw [pseudoDivExponent]

/-- The pseudo-division loop starts from `(0, f)`. -/
@[simp]
theorem pseudoDivModAux_zero (f g : R[X]) : pseudoDivModAux f g 0 = (0, f) := by
  rw [pseudoDivModAux]

/-- Step number `k + 1` of the pseudo-division loop treats the index `δ - (k + 1)`. -/
theorem pseudoDivModAux_succ (f g : R[X]) (k : ℕ) :
    pseudoDivModAux f g (k + 1) =
      pseudoDivStep g (pseudoDivExponent f g - (k + 1)) (pseudoDivModAux f g k) := by
  rw [pseudoDivModAux]

/-- Pseudo-division is the pseudo-division loop run for `δ` steps. -/
theorem pseudoDivMod_def (f g : R[X]) :
    pseudoDivMod f g = pseudoDivModAux f g (pseudoDivExponent f g) := by
  rw [pseudoDivMod]

/-- The pseudo-quotient is the first component of `pseudoDivMod`. -/
theorem pseudoQuo_def (f g : R[X]) : pseudoQuo f g = (pseudoDivMod f g).1 := by
  rw [pseudoQuo]

/-- The pseudo-remainder is the second component of `pseudoDivMod`. -/
theorem pseudoRem_def (f g : R[X]) : pseudoRem f g = (pseudoDivMod f g).2 := by
  rw [pseudoRem]

/-- The invariant of the pseudo-division loop: after `k` steps the state `(q, r)` satisfies
`lc(g)^k f = q g + r`. -/
theorem C_leadingCoeff_pow_mul_eq_aux (f g : R[X]) (k : ℕ) :
    C g.leadingCoeff ^ k * f = (pseudoDivModAux f g k).1 * g + (pseudoDivModAux f g k).2 := by
  induction k with
  | zero => simp [pseudoDivModAux]
  | succ k ih =>
    rw [pseudoDivModAux, pseudoDivStep, pow_succ', mul_assoc, ih]
    dsimp only
    ring

/-- **Pseudo-division identity.** For `f, g ∈ R[X]` over a commutative ring,
`lc(g)^δ f = q g + r` with `q = pseudoQuo f g`, `r = pseudoRem f g` and `δ = deg f + 1 - deg g`.
(Bourbaki, Ch. IV, §1, Proposition 10, p. A.IV.10; Mishra, Theorem 5.2.1, p. 168.) -/
theorem C_leadingCoeff_pow_mul_eq (f g : R[X]) :
    C g.leadingCoeff ^ pseudoDivExponent f g * f = pseudoQuo f g * g + pseudoRem f g := by
  rw [pseudoQuo_def, pseudoRem_def, pseudoDivMod_def]
  exact C_leadingCoeff_pow_mul_eq_aux f g _

/-- The degree invariant of the pseudo-division loop: after `k ≤ δ` steps, the coefficients of
the current remainder vanish from the index `deg g + (δ - k)` on. -/
theorem coeff_pseudoDivModAux_eq_zero (f g : R[X]) {k d : ℕ} (hk : k ≤ pseudoDivExponent f g)
    (hd : g.natDegree + (pseudoDivExponent f g - k) ≤ d) :
    (pseudoDivModAux f g k).2.coeff d = 0 := by
  induction k generalizing d with
  | zero =>
    rw [Nat.sub_zero, pseudoDivExponent_def] at hd
    simp only [pseudoDivModAux_zero]
    exact coeff_eq_zero_of_natDegree_lt (by omega)
  | succ k ih =>
    rw [pseudoDivModAux_succ, pseudoDivStep, coeff_sub, coeff_C_mul, mul_assoc, coeff_C_mul,
      coeff_X_pow_mul', ite_eq_left (by omega)]
    rcases hd.lt_or_eq with hd | rfl
    · rw [ih (by omega) (by omega), coeff_eq_zero_of_natDegree_lt (p := g) (by omega)]
      ring
    · rw [Nat.add_sub_cancel]
      exact sub_eq_zero.mpr (mul_comm _ _)

/-- **Pseudo-division: degree of the remainder.** If `g ≠ 0`, the pseudo-remainder of `f` by `g`
has degree less than `deg g`. (Bourbaki, Ch. IV, §1, Proposition 10, p. A.IV.10; Mishra,
Theorem 5.2.1, p. 168.) -/
theorem degree_pseudoRem_lt (f : R[X]) {g : R[X]} (hg : g ≠ 0) :
    (pseudoRem f g).degree < g.degree := by
  rw [degree_eq_natDegree hg, degree_lt_iff_coeff_zero, pseudoRem_def, pseudoDivMod_def]
  intro d hd
  exact coeff_pseudoDivModAux_eq_zero f g le_rfl (by omega)

/-- **Uniqueness of pseudo-division.** If the leading coefficient of `g` is not a zero divisor
(so that `g ≠ 0` unless `R` is trivial) and `lc(g)^δ f = q g + r` with `deg r < deg g`, then `q`
and `r` are the pseudo-quotient and pseudo-remainder. (Mishra, Theorem 5.2.1, p. 168.) -/
theorem eq_pseudoQuo_of_eq {f g q r : R[X]} (hb : g.leadingCoeff ∈ nonZeroDivisors R)
    (h : C g.leadingCoeff ^ pseudoDivExponent f g * f = q * g + r) (hr : r.degree < g.degree) :
    q = pseudoQuo f g ∧ r = pseudoRem f g := by
  nontriviality R
  have hg : g ≠ 0 := fun h ↦ nonZeroDivisors.ne_zero hb (by rw [h, leadingCoeff_zero])
  have h' := C_leadingCoeff_pow_mul_eq f g
  have hq : q = pseudoQuo f g := by
    by_contra hne
    have hsub : (q - pseudoQuo f g) * g = pseudoRem f g - r := by
      rw [sub_mul, sub_eq_sub_iff_add_eq_add, ← h, h', add_comm]
    have hlc : (q - pseudoQuo f g).leadingCoeff * g.leadingCoeff ≠ 0 := by
      rw [Ne, mul_right_mem_nonZeroDivisors_eq_zero_iff hb, leadingCoeff_eq_zero]
      exact sub_ne_zero.mpr hne
    have hdeg := degree_mul' hlc
    rw [hsub] at hdeg
    have hlt : (pseudoRem f g - r).degree < g.degree :=
      (degree_sub_le _ _).trans_lt (max_lt (degree_pseudoRem_lt f hg) hr)
    rw [hdeg, degree_eq_natDegree (sub_ne_zero.mpr hne), degree_eq_natDegree hg] at hlt
    exact absurd hlt (by exact_mod_cast Nat.not_lt.mpr (Nat.le_add_left _ _))
  refine ⟨hq, ?_⟩
  rw [hq] at h
  exact add_left_cancel (h.symm.trans h')

/-- A common divisor of `f` and `g` divides the pseudo-remainder of `f` by `g`, since
`r = lc(g)^δ f - q g`. This holds over every commutative ring. (Mishra, Theorem 5.2.1,
p. 168.) -/
theorem dvd_pseudoRem {d f g : R[X]} (hf : d ∣ f) (hg : d ∣ g) : d ∣ pseudoRem f g := by
  have h := C_leadingCoeff_pow_mul_eq f g
  rw [← sub_eq_of_eq_add' h]
  exact dvd_sub (dvd_mul_of_dvd_right hf _) (dvd_mul_of_dvd_right hg _)

end Polynomial

end POLY
