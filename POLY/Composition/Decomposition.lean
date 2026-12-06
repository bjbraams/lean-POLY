/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import Mathlib.Algebra.Polynomial.Div
public import Mathlib.Algebra.Polynomial.Reverse

/-!
# Computing decompositions (Kozen–Landau, von zur Gathen)

Let `R` be a commutative ring, `f ∈ R[x]` monic of degree `n`, and `r ∣ n` a unit of `R`; put
`s = n / r`. A **normal decomposition** of `f` with left degree `r` is `f = g ∘ h` with `g, h`
monic, `deg g = r` and `h(0) = 0`. This file states

* there is at most one normal decomposition with left degree `r`;
* if it exists, the reversal `h* = xˢ h(1/x)` is the unique polynomial of degree less than `s`
  with `h*(0) = 1` and `(h*)ʳ ≡ xⁿ f(1/x) (mod xˢ)`;
* `g` is read off from the `h`-adic expansion `f = ∑ᵢ gᵢ hⁱ`, whose digits `gᵢ` must be
  constants;
* the resulting procedure `POLY.Polynomial.kozenLandau` returns the normal decomposition when
  it exists and `none` otherwise.

The reversal `xⁿ f(1/x)` of a polynomial of degree `n` is Mathlib's `Polynomial.reverse`. The
`r`-th root modulo `xˢ` is computed coefficient by coefficient (`POLY.Polynomial.powRootApprox`);
the running time `O(M(n) log r)` of the algorithm, which uses Newton iteration instead, is not
formalized.

## Main definitions

* `POLY.Polynomial.IsNormalDecomposition f r g h`: `f = g ∘ h` with `g, h` monic, `deg g = r`
  and `h(0) = 0`.
* `POLY.Polynomial.adicDigit h f i`: the `i`-th digit of the `h`-adic expansion of `f`.
* `POLY.Polynomial.powRootApprox u r j`: the `r`-th root of `u` modulo `x^{j+1}` with constant
  term `1`.
* `POLY.Polynomial.kozenLandau f r`: the decomposition procedure.

## Main results

* `POLY.Polynomial.IsNormalDecomposition.unique`: uniqueness when `r` is a unit.
* `POLY.Polynomial.IsNormalDecomposition.dvd_pow_sub_reverse_iff`: the characterization of
  `h*` by the congruence `(h*)ʳ ≡ rev f (mod xˢ)`.
* `POLY.Polynomial.eq_comp_iff_adicDigit_eq`: `f = g ∘ h` iff the `h`-adic digits of `f` are
  the constants `C gᵢ`.
* `POLY.Polynomial.kozenLandau_eq_some_iff`: correctness of the procedure.

## References

* J. von zur Gathen and J. Gerhard, *Modern Computer Algebra*, 3rd ed., Cambridge University
  Press (2013), Exercise 20.3 and Algorithm 20.4, pp. 581–582, with the attribution to Kozen and
  Landau (1989) on p. 576.
-/

public section

open Polynomial

namespace POLY

namespace Polynomial

variable {R : Type*} [CommRing R]

/-- `f = g ∘ h` is a **normal decomposition** with left degree `r`: `g` and `h` are monic,
`deg g = r` and `h(0) = 0` (von zur Gathen–Gerhard, Exercise 20.3, p. 581). -/
def IsNormalDecomposition (f : R[X]) (r : ℕ) (g h : R[X]) : Prop :=
  g.Monic ∧ h.Monic ∧ g.natDegree = r ∧ h.coeff 0 = 0 ∧ f = g.comp h

/-- The defining property of a normal decomposition. -/
theorem isNormalDecomposition_iff {f : R[X]} {r : ℕ} {g h : R[X]} :
    IsNormalDecomposition f r g h ↔
      g.Monic ∧ h.Monic ∧ g.natDegree = r ∧ h.coeff 0 = 0 ∧ f = g.comp h :=
  Iff.rfl

/-- **Uniqueness of normal decompositions.** If `r` is a unit of `R`, a polynomial has at most
one normal decomposition with left degree `r` (von zur Gathen–Gerhard, Exercise 20.3,
p. 581). -/
theorem IsNormalDecomposition.unique {f : R[X]} {r : ℕ} (hr : IsUnit (r : R)) {g h g' h' : R[X]}
    (H : IsNormalDecomposition f r g h) (H' : IsNormalDecomposition f r g' h') :
    g = g' ∧ h = h' := by
  sorry

/-- **The reversal of the right component.** Let `f = g ∘ h` be a normal decomposition with
left degree `r`, a unit of `R`, and put `s = deg f / r`. A polynomial `k` of degree less than
`s` with `k(0) = 1` satisfies `kʳ ≡ xⁿ f(1/x) (mod xˢ)` exactly when `k = h* = xˢ h(1/x)`
(von zur Gathen–Gerhard, Exercise 20.3, p. 581). -/
theorem IsNormalDecomposition.dvd_pow_sub_reverse_iff {f : R[X]} {r : ℕ} (hr : IsUnit (r : R))
    {g h : R[X]} (H : IsNormalDecomposition f r g h) {k : R[X]}
    (hk : k.natDegree < f.natDegree / r) (hk₀ : k.coeff 0 = 1) :
    X ^ (f.natDegree / r) ∣ k ^ r - f.reverse ↔ k = h.reverse := by
  sorry

/-- The `i`-th digit of the `h`-adic expansion `f = ∑ᵢ fᵢ hⁱ` of `f`, for monic `h`:
`fᵢ = (f div hⁱ) mod h`. -/
noncomputable def adicDigit (h f : R[X]) (i : ℕ) : R[X] :=
  (f /ₘ h ^ i) %ₘ h

/-- The defining formula of the `h`-adic digits. -/
theorem adicDigit_def (h f : R[X]) (i : ℕ) : adicDigit h f i = (f /ₘ h ^ i) %ₘ h := by
  rw [adicDigit]

/-- The `h`-adic digits of `f` have degree less than `deg h`, for monic `h`. -/
theorem degree_adicDigit_lt [Nontrivial R] {h : R[X]} (hh : h.Monic) (f : R[X]) (i : ℕ) :
    (adicDigit h f i).degree < h.degree :=
  degree_modByMonic_lt _ hh

/-- **The `h`-adic expansion.** For monic `h` of positive degree,
`f = ∑_{i ≤ deg f} fᵢ hⁱ` with the digits `fᵢ = adicDigit h f i`. -/
theorem sum_adicDigit_mul_pow {h : R[X]} (hh : h.Monic) (hdeg : 0 < h.natDegree) (f : R[X]) :
    ∑ i ∈ Finset.range (f.natDegree + 1), adicDigit h f i * h ^ i = f := by
  sorry

/-- **Reading off the left component.** For monic `h` of positive degree, `f = g ∘ h` exactly
when every `h`-adic digit of `f` is the constant `gᵢ`, the `i`-th coefficient of `g`
(von zur Gathen–Gerhard, Algorithm 20.4, p. 582). -/
theorem eq_comp_iff_adicDigit_eq {h : R[X]} (hh : h.Monic) (hdeg : 0 < h.natDegree)
    (f g : R[X]) : f = g.comp h ↔ ∀ i, adicDigit h f i = C (g.coeff i) := by
  sorry

/-- Coefficient-by-coefficient computation of an `r`-th root of `u` modulo `x^{j+1}`: start
from `1` and fix the coefficient of `x^{j+1}` by `c_{j+1} = r⁻¹ ([x^{j+1}] u - [x^{j+1}] kʳ)`,
where `r⁻¹` is `Ring.inverse r`. -/
noncomputable def powRootApprox (u : R[X]) (r : ℕ) : ℕ → R[X]
  | 0 => 1
  | j + 1 =>
    powRootApprox u r j + C (Ring.inverse (r : R) *
      (u.coeff (j + 1) - (powRootApprox u r j ^ r).coeff (j + 1))) * X ^ (j + 1)

/-- The approximation of the `r`-th root starts at `1`. -/
@[simp]
theorem powRootApprox_zero (u : R[X]) (r : ℕ) : powRootApprox u r 0 = 1 := by
  rw [powRootApprox]

/-- The recursion step of `powRootApprox`. -/
theorem powRootApprox_succ (u : R[X]) (r j : ℕ) :
    powRootApprox u r (j + 1) = powRootApprox u r j + C (Ring.inverse (r : R) *
      (u.coeff (j + 1) - (powRootApprox u r j ^ r).coeff (j + 1))) * X ^ (j + 1) := by
  rw [powRootApprox]

/-- **The `r`-th root modulo `x^{j+1}`.** If `r` is a unit and `u(0) = 1`, then
`powRootApprox u r j` has degree at most `j`, constant term `1`, and its `r`-th power is
congruent to `u` modulo `x^{j+1}`. -/
theorem powRootApprox_spec {u : R[X]} {r : ℕ} (hr : IsUnit (r : R)) (hu : u.coeff 0 = 1)
    (j : ℕ) :
    (powRootApprox u r j).natDegree ≤ j ∧ (powRootApprox u r j).coeff 0 = 1 ∧
      X ^ (j + 1) ∣ powRootApprox u r j ^ r - u := by
  sorry

open Classical in
/-- The **decomposition procedure** of Kozen–Landau and von zur Gathen. With `s = deg f / r`,
compute `h* = powRootApprox (rev f) r (s - 1)`, the `r`-th root of `xⁿ f(1/x)` modulo `xˢ`, put
`h = xˢ h*(1/x)` and `g = ∑_{i ≤ r} [x⁰](fᵢ) xⁱ` from the `h`-adic digits `fᵢ` of `f`, and
return `(g, h)` if this is a normal decomposition of `f` with left degree `r`
(von zur Gathen–Gerhard, Algorithm 20.4, p. 582). -/
noncomputable def kozenLandau (f : R[X]) (r : ℕ) : Option (R[X] × R[X]) :=
  let s := f.natDegree / r
  let h := (powRootApprox f.reverse r (s - 1)).reflect s
  let g := ∑ i ∈ Finset.range (r + 1), C ((adicDigit h f i).coeff 0) * X ^ i
  if IsNormalDecomposition f r g h then some (g, h) else none

/-- Whatever `kozenLandau` returns is a normal decomposition. -/
theorem isNormalDecomposition_of_kozenLandau_eq_some {f : R[X]} {r : ℕ} {g h : R[X]}
    (H : kozenLandau f r = some (g, h)) : IsNormalDecomposition f r g h := by
  unfold kozenLandau at H
  dsimp only at H
  split_ifs at H with hdec
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj H)
  exact hdec

/-- **Correctness of the decomposition procedure.** Let `f` be monic and `r ∣ deg f` a unit
of `R`. Then `kozenLandau f r = some (g, h)` exactly when `f = g ∘ h` is a normal decomposition
with left degree `r`; in particular the procedure returns `none` exactly when no such
decomposition exists (von zur Gathen–Gerhard, Exercise 20.3 and Algorithm 20.4, pp. 581–582).
-/
theorem kozenLandau_eq_some_iff {f : R[X]} (hf : f.Monic) {r : ℕ} (hrn : r ∣ f.natDegree)
    (hr : IsUnit (r : R)) (g h : R[X]) :
    kozenLandau f r = some (g, h) ↔ IsNormalDecomposition f r g h := by
  sorry

/-- The decomposition procedure fails exactly when there is no normal decomposition. -/
theorem kozenLandau_eq_none_iff {f : R[X]} (hf : f.Monic) {r : ℕ} (hrn : r ∣ f.natDegree)
    (hr : IsUnit (r : R)) :
    kozenLandau f r = none ↔ ∀ g h : R[X], ¬ IsNormalDecomposition f r g h := by
  rw [Option.eq_none_iff_forall_ne_some, Prod.forall]
  simp only [Ne, kozenLandau_eq_some_iff hf hrn hr]

end Polynomial

end POLY
