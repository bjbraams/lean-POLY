/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import POLY.IntegerPolynomial.IntegerValued

/-!
# Prime divisors of the values of a polynomial (Schur)

A prime `p` is a **prime divisor** of a polynomial `f ∈ ℚ[X]` if `p ∣ f(n)` for some `n ∈ ℤ`
with `f(n)` a nonzero integer; for integer-valued `f` this is the usual notion. This file states
Schur's theorem and its companions (synopsis item 16.2):

* every nonconstant integer-valued polynomial has infinitely many prime divisors;
* nonconstant `f₁, …, fₖ ∈ ℤ[X]` have infinitely many common prime divisors;
* a nonzero `f ∈ ℤ[X]` with a rational root has all but finitely many primes as prime divisors;
* the converse fails: every prime is a prime divisor of `(X² - 2)(X² - 3)(X² - 6)`, which has no
  rational root.

## Main definitions

* `POLY.Polynomial.primeDivisors f`: the set of prime divisors of `f`.

## Main results

* `POLY.Polynomial.IsIntegerValued.infinite_primeDivisors`: Schur's theorem.
* `POLY.Polynomial.infinite_setOf_forall_mem_primeDivisors`: common prime divisors.
* `POLY.Polynomial.finite_setOf_not_mem_primeDivisors`: polynomials with a rational root.
* `POLY.Polynomial.mem_primeDivisors_schurExample`: every prime divides a value of
  `(X² - 2)(X² - 3)(X² - 6)`.

## References

* G. Pólya, G. Szegő, *Problems and Theorems in Analysis II*, Part VIII, Problems 101–102 and
  108, p. 131.
* V. V. Prasolov, *Polynomials*, Theorem 5.1.6, pp. 190–191.
-/

public section

open Polynomial

namespace POLY

namespace Polynomial

/-- The **prime divisors** of `f ∈ ℚ[X]`: the primes `p` dividing some nonzero integer value
`f(n)`, `n ∈ ℤ`. -/
def primeDivisors (f : ℚ[X]) : Set ℕ :=
  {p | p.Prime ∧ ∃ n z : ℤ, f.eval (n : ℚ) = z ∧ z ≠ 0 ∧ (p : ℤ) ∣ z}

/-- Membership in the set of prime divisors. -/
theorem mem_primeDivisors {f : ℚ[X]} {p : ℕ} :
    p ∈ primeDivisors f ↔ p.Prime ∧ ∃ n z : ℤ, f.eval (n : ℚ) = z ∧ z ≠ 0 ∧ (p : ℤ) ∣ z :=
  Iff.rfl

/-- For `f ∈ ℤ[X]`, a prime `p` is a prime divisor of `f` if and only if `p ∣ f(n)` for some
`n ∈ ℤ` with `f(n) ≠ 0`. -/
theorem mem_primeDivisors_map_iff {f : ℤ[X]} {p : ℕ} :
    p ∈ primeDivisors (f.map (Int.castRingHom ℚ)) ↔
      p.Prime ∧ ∃ n : ℤ, f.eval n ≠ 0 ∧ (p : ℤ) ∣ f.eval n := by
  rw [mem_primeDivisors]
  refine and_congr_right fun _ ↦ ⟨?_, ?_⟩
  · rintro ⟨n, z, hz, hz0, hp⟩
    refine ⟨n, ?_⟩
    have : f.eval n = z := by
      exact_mod_cast (by simpa [eval_map] using hz : ((f.eval n : ℤ) : ℚ) = z)
    exact this ▸ ⟨hz0, hp⟩
  · rintro ⟨n, hn, hp⟩
    exact ⟨n, f.eval n, by simp [eval_map], hn, hp⟩

/-- **Schur's theorem.** A nonconstant integer-valued polynomial has infinitely many prime
divisors. (Pólya–Szegő, Part VIII, Problem 108, p. 131; Prasolov, Theorem 5.1.6, p. 190, case
`n = 1`.) -/
theorem IsIntegerValued.infinite_primeDivisors {f : ℚ[X]} (hf : IsIntegerValued f)
    (hdeg : 0 < f.natDegree) : (primeDivisors f).Infinite := by
  sorry

/-- **Common prime divisors.** Finitely many nonconstant polynomials `fᵢ ∈ ℤ[X]`, `i ∈ s`, have
infinitely many common prime divisors. (Prasolov, Theorem 5.1.6, pp. 190–191, where the
conclusion is printed with a union but the proof gives the intersection.) -/
theorem infinite_setOf_forall_mem_primeDivisors {ι : Type*} (s : Finset ι) (f : ι → ℤ[X])
    (hf : ∀ i ∈ s, 0 < (f i).natDegree) :
    {p : ℕ | p.Prime ∧ ∀ i ∈ s, p ∈ primeDivisors ((f i).map (Int.castRingHom ℚ))}.Infinite := by
  sorry

/-- If a nonzero `f ∈ ℤ[X]` has a rational root, then all but finitely many primes are prime
divisors of `f`. -/
theorem finite_setOf_not_mem_primeDivisors {f : ℤ[X]} (hf : f ≠ 0) {r : ℚ}
    (hr : (f.map (Int.castRingHom ℚ)).IsRoot r) :
    {p : ℕ | p.Prime ∧ p ∉ primeDivisors (f.map (Int.castRingHom ℚ))}.Finite := by
  sorry

/-- The polynomial `(X² - 2)(X² - 3)(X² - 6) = X⁶ - 11X⁴ + 36X² - 36`. -/
noncomputable def schurExample : ℤ[X] := (X ^ 2 - 2) * (X ^ 2 - 3) * (X ^ 2 - 6)

/-- Unfolding `schurExample`. -/
theorem schurExample_def : schurExample = (X ^ 2 - 2) * (X ^ 2 - 3) * (X ^ 2 - 6) := by
  rw [schurExample]

/-- The polynomial `(X² - 2)(X² - 3)(X² - 6)` has no rational root. -/
theorem not_isRoot_schurExample (r : ℚ) : ¬ (schurExample.map (Int.castRingHom ℚ)).IsRoot r := by
  sorry

/-- Every prime is a prime divisor of `(X² - 2)(X² - 3)(X² - 6)`, although this polynomial has
no rational root. (Pólya–Szegő, Part VIII, Problems 101–102, p. 131.) -/
theorem mem_primeDivisors_schurExample {p : ℕ} (hp : p.Prime) :
    p ∈ primeDivisors (schurExample.map (Int.castRingHom ℚ)) := by
  sorry

end Polynomial

end POLY
