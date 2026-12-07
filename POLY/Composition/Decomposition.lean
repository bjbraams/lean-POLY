/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import Mathlib.Algebra.Polynomial.Div
public import Mathlib.Algebra.Polynomial.Reverse
public import Mathlib.RingTheory.Coprime.Basic

import Mathlib.Algebra.Ring.GeomSum
import Mathlib.RingTheory.Coprime.Lemmas
import Mathlib.Tactic.LinearCombination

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

* `POLY.Polynomial.sum_adicDigit_mul_pow`: the `h`-adic expansion.
* `POLY.Polynomial.X_pow_dvd_sub_of_X_pow_dvd_pow_sub_pow`: uniqueness of `r`-th roots modulo
  `xˢ` with constant term `1`.
* `POLY.Polynomial.IsNormalDecomposition.X_pow_dvd_reverse_sub`: `xⁿ f(1/x) ≡ (h*)ʳ (mod xˢ)`.
* `POLY.Polynomial.IsNormalDecomposition.unique`: uniqueness when `r` is a unit.
* `POLY.Polynomial.IsNormalDecomposition.dvd_pow_sub_reverse_iff`: the characterization of
  `h*` by the congruence `(h*)ʳ ≡ rev f (mod xˢ)`.
* `POLY.Polynomial.eq_comp_iff_adicDigit_eq`: `f = g ∘ h` iff the `h`-adic digits of `f` are
  the constants `C gᵢ`.
* `POLY.Polynomial.powRootApprox_spec`: the `r`-th root modulo `x^{j+1}`.
* `POLY.Polynomial.kozenLandau_eq_some_iff`: correctness of the procedure.
* `POLY.Polynomial.kozenLandau_map`: the procedure commutes with injective ring homomorphisms.
* `POLY.Polynomial.exists_comp_of_map_eq_comp`: a decomposition over an extension field with
  `char F ∤ deg f` descends to `F` (Schinzel, Theorem 6, p. 20).

## References

* J. von zur Gathen and J. Gerhard, *Modern Computer Algebra*, 3rd ed., Cambridge University
  Press (2013), Exercise 20.3 and Algorithm 20.4, pp. 581–582, with the attribution to Kozen and
  Landau (1989) on p. 576.
* A. Schinzel, *Polynomials with Special Regard to Reducibility*, Cambridge University Press
  (2000), Theorem 6, p. 20.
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

/-- Division by `h^{i+1}` is division by `h^i` followed by division by `h`, for monic `h`. -/
theorem divByMonic_pow_succ {h : R[X]} (hh : h.Monic) (f : R[X]) (i : ℕ) :
    f /ₘ h ^ (i + 1) = (f /ₘ h ^ i) /ₘ h := by
  nontriviality R
  have hi := hh.pow i
  refine ((div_modByMonic_unique ((f /ₘ h ^ i) /ₘ h) (f %ₘ h ^ i + h ^ i * ((f /ₘ h ^ i) %ₘ h))
    (hh.pow (i + 1)) ⟨?_, ?_⟩).1)
  · conv_rhs => rw [← modByMonic_add_div f (h ^ i), ← modByMonic_add_div (f /ₘ h ^ i) h]
    ring
  · have h1 := degree_modByMonic_lt f hi
    have h2 := degree_modByMonic_lt (f /ₘ h ^ i) hh
    rw [pow_succ, hh.degree_mul]
    refine (degree_add_le _ _).trans_lt (max_lt (h1.trans_le ?_) ?_)
    · exact le_add_of_nonneg_right (zero_le_degree_iff.mpr hh.ne_zero)
    · rw [mul_comm, hi.degree_mul, add_comm]
      exact WithBot.add_lt_add_left (degree_eq_bot.not.mpr hi.ne_zero) h2

/-- The partial `h`-adic expansion: `f = ∑_{i<N} fᵢ hⁱ + h^N (f div h^N)`. -/
theorem sum_range_adicDigit_add {h : R[X]} (hh : h.Monic) (f : R[X]) (N : ℕ) :
    ∑ i ∈ Finset.range N, adicDigit h f i * h ^ i + h ^ N * (f /ₘ h ^ N) = f := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [Finset.sum_range_succ, divByMonic_pow_succ hh, adicDigit_def]
    conv_rhs => rw [← ih, ← modByMonic_add_div (f /ₘ h ^ N) h]
    ring

/-- `f div h^N = 0` once `N > deg f`, for monic `h` of positive degree. -/
theorem divByMonic_pow_eq_zero {h : R[X]} (hh : h.Monic) (hdeg : 0 < h.natDegree) {f : R[X]}
    {N : ℕ} (hN : f.natDegree < N) : f /ₘ h ^ N = 0 := by
  nontriviality R
  rw [divByMonic_eq_zero_iff (hh.pow N)]
  refine degree_lt_degree ?_
  rw [hh.natDegree_pow]
  nlinarith

/-- **The `h`-adic expansion.** For monic `h` of positive degree,
`f = ∑_{i ≤ deg f} fᵢ hⁱ` with the digits `fᵢ = adicDigit h f i`. -/
theorem sum_adicDigit_mul_pow {h : R[X]} (hh : h.Monic) (hdeg : 0 < h.natDegree) (f : R[X]) :
    ∑ i ∈ Finset.range (f.natDegree + 1), adicDigit h f i * h ^ i = f := by
  have := sum_range_adicDigit_add hh f (f.natDegree + 1)
  rwa [divByMonic_pow_eq_zero hh hdeg (Nat.lt_succ_self _), mul_zero, add_zero] at this

/-- Division of `P ∘ h` by `h`: the quotient is `(P div x) ∘ h` and the remainder is the constant
`P(0)`. -/
theorem comp_divByMonic_X {h : R[X]} (hh : h.Monic) (hdeg : 0 < h.natDegree) (P : R[X]) :
    (P.comp h) /ₘ h = (P /ₘ X).comp h ∧ (P.comp h) %ₘ h = C (P.coeff 0) := by
  nontriviality R
  refine div_modByMonic_unique _ _ hh ⟨?_, ?_⟩
  · conv_rhs => rw [← modByMonic_add_div P X]
    rw [modByMonic_X, add_comp, C_comp, mul_comp, X_comp, coeff_zero_eq_eval_zero]
  · exact degree_C_le.trans_lt (natDegree_pos_iff_degree_pos.mp hdeg)

/-- The constant term of `g div xⁱ` is the `i`-th coefficient of `g`. -/
theorem coeff_zero_divByMonic_X_pow (g : R[X]) (i : ℕ) : (g /ₘ X ^ i).coeff 0 = g.coeff i := by
  nontriviality R
  have := congrArg (fun p ↦ p.coeff i) (modByMonic_add_div g (X ^ i))
  simp only [coeff_add] at this
  rwa [coeff_eq_zero_of_degree_lt ((degree_modByMonic_lt g (monic_X_pow i)).trans_le
    (by rw [degree_X_pow])), zero_add, coeff_X_pow_mul', ite_eq_left le_rfl, Nat.sub_self] at this

/-- Division of `g ∘ h` by `hⁱ` is `(g div xⁱ) ∘ h`. -/
theorem comp_divByMonic_pow {h : R[X]} (hh : h.Monic) (hdeg : 0 < h.natDegree) (g : R[X])
    (i : ℕ) : (g.comp h) /ₘ h ^ i = (g /ₘ X ^ i).comp h := by
  induction i with
  | zero => simp
  | succ i ih =>
    rw [divByMonic_pow_succ hh, ih, (comp_divByMonic_X hh hdeg _).1,
      ← divByMonic_pow_succ monic_X]

/-- **Reading off the left component.** For monic `h` of positive degree, `f = g ∘ h` exactly
when every `h`-adic digit of `f` is the constant `gᵢ`, the `i`-th coefficient of `g`
(von zur Gathen–Gerhard, Algorithm 20.4, p. 582). -/
theorem eq_comp_iff_adicDigit_eq {h : R[X]} (hh : h.Monic) (hdeg : 0 < h.natDegree)
    (f g : R[X]) : f = g.comp h ↔ ∀ i, adicDigit h f i = C (g.coeff i) := by
  constructor
  · rintro rfl i
    rw [adicDigit_def, comp_divByMonic_pow hh hdeg, (comp_divByMonic_X hh hdeg _).2,
      coeff_zero_divByMonic_X_pow]
  · intro H
    have hg : ∀ i, f.natDegree < i → g.coeff i = 0 := fun i hi ↦ by
      have := H i
      rw [adicDigit_def, divByMonic_pow_eq_zero hh hdeg hi, zero_modByMonic, eq_comm,
        C_eq_zero] at this
      exact this
    have hgdeg : g.natDegree < f.natDegree + 1 :=
      Nat.lt_succ_of_le (natDegree_le_iff_coeff_eq_zero.mpr fun i hi ↦ hg i (by exact_mod_cast hi))
    conv_lhs => rw [← sum_adicDigit_mul_pow hh hdeg f]
    rw [comp, eval₂_eq_sum_range' C hgdeg]
    simp only [H]

/-! ### The reversal of the right component -/

/-- A polynomial of degree less than `s` divisible by `xˢ` is zero. -/
theorem eq_zero_of_X_pow_dvd {p : R[X]} {s : ℕ} (hdvd : X ^ s ∣ p) (hp : p.natDegree < s) :
    p = 0 := by
  ext d
  rw [coeff_zero]
  rcases lt_or_ge d s with hd | hd
  · exact X_pow_dvd_iff.mp hdvd d hd
  · exact coeff_eq_zero_of_natDegree_lt (by omega)

/-- A polynomial whose constant term is a unit is coprime to `x`. -/
theorem isCoprime_X_of_isUnit_coeff_zero {W : R[X]} (hW : IsUnit (W.coeff 0)) : IsCoprime X W := by
  obtain ⟨u, hu⟩ := hW
  refine ⟨-(C (↑u⁻¹ : R) * (W /ₘ X)), C (↑u⁻¹ : R), ?_⟩
  have hW : W = C (u : R) + X * (W /ₘ X) := by
    conv_lhs => rw [← modByMonic_add_div W X, modByMonic_X, ← coeff_zero_eq_eval_zero, ← hu]
  have hinv : C (↑u⁻¹ : R) * C (u : R) = 1 := by rw [← C_mul, Units.inv_mul, C_1]
  linear_combination C (↑u⁻¹ : R) * hW + hinv

/-- **Uniqueness of `r`-th roots modulo `xˢ`.** If `r` is a unit and `k(0) = k'(0) = 1`, then
`kʳ ≡ k'ʳ (mod xˢ)` implies `k ≡ k' (mod xˢ)`. -/
theorem X_pow_dvd_sub_of_X_pow_dvd_pow_sub_pow {r s : ℕ} (hr : IsUnit (r : R)) {k k' : R[X]}
    (hk : k.coeff 0 = 1) (hk' : k'.coeff 0 = 1) (h : X ^ s ∣ k ^ r - k' ^ r) :
    X ^ s ∣ k - k' := by
  rw [← geom_sum₂_mul] at h
  refine (IsCoprime.pow_left (isCoprime_X_of_isUnit_coeff_zero ?_)).dvd_of_dvd_mul_left h
  rw [finsetSum_coeff]
  simp only [coeff_zero_eq_eval_zero] at hk hk' ⊢
  simp [hk, hk', hr]

/-- The right component of a normal decomposition is nonconstant. -/
theorem IsNormalDecomposition.one_le_natDegree [Nontrivial R] {f : R[X]} {r : ℕ} {g h : R[X]}
    (H : IsNormalDecomposition f r g h) : 1 ≤ h.natDegree := by
  by_contra h0
  have := H.2.1.natDegree_eq_zero.mp (by omega)
  have h00 := H.2.2.2.1
  rw [this, coeff_one, ite_eq_left rfl] at h00
  exact one_ne_zero h00

/-- In a normal decomposition `deg f = r · deg h`. -/
theorem IsNormalDecomposition.natDegree_eq [Nontrivial R] {f : R[X]} {r : ℕ} {g h : R[X]}
    (H : IsNormalDecomposition f r g h) : f.natDegree = r * h.natDegree := by
  obtain ⟨hg, hh, hr, -, rfl⟩ := H
  rw [natDegree_comp_eq_of_mul_ne_zero (by simp [hg.leadingCoeff, hh.leadingCoeff]), hr]

/-- `reflect (i s) (pⁱ) = (reflect s p)ⁱ` for `deg p ≤ s`. -/
theorem reflect_pow (p : R[X]) (s i : ℕ) (hp : p.natDegree ≤ s) :
    reflect (i * s) (p ^ i) = reflect s p ^ i := by
  induction i with
  | zero => simp
  | succ i ih =>
    rw [pow_succ, pow_succ, add_mul, one_mul, reflect_mul _ _ ((natDegree_pow_le).trans
      (Nat.mul_le_mul_left i hp)) hp, ih]

/-- `reflect` commutes with finite sums. -/
theorem reflect_sum_range (N n : ℕ) (p : ℕ → R[X]) :
    reflect N (∑ i ∈ Finset.range n, p i) = ∑ i ∈ Finset.range n, reflect N (p i) := by
  induction n with
  | zero => simp
  | succ n ih => rw [Finset.sum_range_succ, Finset.sum_range_succ, reflect_add, ih]

/-- For a normal decomposition `f = g ∘ h` with `s = deg h`, `xⁿ f(1/x) ≡ (h*)ʳ (mod xˢ)`, where
`h* = xˢ h(1/x)`. -/
theorem IsNormalDecomposition.X_pow_dvd_reverse_sub [Nontrivial R] {f : R[X]} {r : ℕ}
    {g h : R[X]} (H : IsNormalDecomposition f r g h) :
    X ^ h.natDegree ∣ f.reverse - h.reverse ^ r := by
  set s := h.natDegree
  have hfdeg := H.natDegree_eq
  obtain ⟨hg, hh, hr, -, rfl⟩ := H
  have hterm : ∀ i ∈ Finset.range (r + 1), reflect (r * s) (C (g.coeff i) * h ^ i) =
      C (g.coeff i) * h.reverse ^ i * X ^ ((r - i) * s) := by
    intro i hi
    rw [Finset.mem_range] at hi
    rw [reflect_C_mul, show r * s = i * s + (r - i) * s by
      rw [← add_mul, Nat.add_sub_cancel' (by omega)], ← mul_one (h ^ i),
      reflect_mul _ _ ((natDegree_pow_le).trans (le_refl _)) (by simp), reflect_one,
      reflect_pow _ _ _ le_rfl, mul_assoc]
    rfl
  rw [reverse, hfdeg, comp, eval₂_eq_sum_range, hr, reflect_sum_range, Finset.sum_congr rfl hterm,
    Finset.sum_range_succ, ← hr, coeff_natDegree, hg.leadingCoeff, hr, Nat.sub_self, zero_mul,
    pow_zero, mul_one, C_1, one_mul, add_sub_cancel_right]
  refine Finset.dvd_sum fun i hi ↦ Dvd.dvd.mul_left (pow_dvd_pow _ ?_) _
  rw [Finset.mem_range] at hi
  exact Nat.le_mul_of_pos_left _ (by omega)

/-- The reversal `h*` of the right component has degree less than `deg h`, as `h(0) = 0`. -/
theorem IsNormalDecomposition.natDegree_reverse_lt [Nontrivial R] {f : R[X]} {r : ℕ}
    {g h : R[X]} (H : IsNormalDecomposition f r g h) : h.reverse.natDegree < h.natDegree := by
  have hs := H.one_le_natDegree
  have ht : h.natTrailingDegree ≠ 0 := by
    rw [Ne, natTrailingDegree_eq_zero, not_or, not_not]
    exact ⟨H.2.1.ne_zero, H.2.2.2.1⟩
  rw [reverse_natDegree]
  omega

/-- In a normal decomposition with `r` a unit, `deg f / r = deg h`. -/
theorem IsNormalDecomposition.natDegree_div [Nontrivial R] {f : R[X]} {r : ℕ}
    (hr : IsUnit (r : R)) {g h : R[X]} (H : IsNormalDecomposition f r g h) :
    f.natDegree / r = h.natDegree := by
  have hr0 : r ≠ 0 := by rintro rfl; simp at hr
  rw [H.natDegree_eq, Nat.mul_div_cancel_left _ (Nat.pos_of_ne_zero hr0)]

/-- **The reversal of the right component.** Let `f = g ∘ h` be a normal decomposition with
left degree `r`, a unit of `R`, and put `s = deg f / r`. A polynomial `k` of degree less than
`s` with `k(0) = 1` satisfies `kʳ ≡ xⁿ f(1/x) (mod xˢ)` exactly when `k = h* = xˢ h(1/x)`
(von zur Gathen–Gerhard, Exercise 20.3, p. 581). -/
theorem IsNormalDecomposition.dvd_pow_sub_reverse_iff {f : R[X]} {r : ℕ} (hr : IsUnit (r : R))
    {g h : R[X]} (H : IsNormalDecomposition f r g h) {k : R[X]}
    (hk : k.natDegree < f.natDegree / r) (hk₀ : k.coeff 0 = 1) :
    X ^ (f.natDegree / r) ∣ k ^ r - f.reverse ↔ k = h.reverse := by
  nontriviality R
  rw [H.natDegree_div hr] at hk ⊢
  have key := H.X_pow_dvd_reverse_sub
  constructor
  · intro hd
    have h2 : X ^ h.natDegree ∣ k ^ r - h.reverse ^ r := by
      have := dvd_add hd key
      rwa [sub_add_sub_cancel] at this
    have h3 := X_pow_dvd_sub_of_X_pow_dvd_pow_sub_pow hr hk₀
      (by rw [coeff_zero_reverse, H.2.1.leadingCoeff]) h2
    exact sub_eq_zero.mp (eq_zero_of_X_pow_dvd h3 ((natDegree_sub_le _ _).trans_lt
      (max_lt hk H.natDegree_reverse_lt)))
  · rintro rfl
    rw [← neg_sub]
    exact (dvd_neg).mpr key

/-- **Uniqueness of normal decompositions.** If `r` is a unit of `R`, a polynomial has at most
one normal decomposition with left degree `r` (von zur Gathen–Gerhard, Exercise 20.3,
p. 581). -/
theorem IsNormalDecomposition.unique {f : R[X]} {r : ℕ} (hr : IsUnit (r : R)) {g h g' h' : R[X]}
    (H : IsNormalDecomposition f r g h) (H' : IsNormalDecomposition f r g' h') :
    g = g' ∧ h = h' := by
  nontriviality R
  have hss := (H.natDegree_div hr).symm.trans (H'.natDegree_div hr)
  have hrev : h.reverse = h'.reverse := by
    have h0 : h'.reverse.coeff 0 = 1 := by rw [coeff_zero_reverse, H'.2.1.leadingCoeff]
    have := (H.dvd_pow_sub_reverse_iff hr (k := h'.reverse) (by
      rw [H.natDegree_div hr, hss]; exact H'.natDegree_reverse_lt) h0).mp
    exact (this ((H'.dvd_pow_sub_reverse_iff hr (by
      rw [H'.natDegree_div hr]; exact H'.natDegree_reverse_lt) h0).mpr rfl)).symm
  have hh : h = h' := by
    rw [← reflect_reflect (p := h) (N := h.natDegree), ← reverse, hrev, reverse, hss,
      reflect_reflect]
  subst hh
  refine ⟨?_, rfl⟩
  have hd := H.one_le_natDegree
  have e := (eq_comp_iff_adicDigit_eq H.2.1 hd f g).mp H.2.2.2.2
  have e' := (eq_comp_iff_adicDigit_eq H.2.1 hd f g').mp H'.2.2.2.2
  ext i
  exact C_injective ((e i).symm.trans (e' i))

/-! ### The decomposition procedure -/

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

/-- `b² ∣ (a + b)ⁿ - aⁿ - n aⁿ⁻¹ b`. -/
theorem sq_dvd_add_pow_sub {S : Type*} [CommRing S] (a b : S) (n : ℕ) :
    b ^ 2 ∣ (a + b) ^ n - a ^ n - n * a ^ (n - 1) * b := by
  induction n with
  | zero => simp
  | succ n ih =>
    rcases n with _ | n
    · exact ⟨0, by simp⟩
    · obtain ⟨Q, hQ⟩ := ih
      refine ⟨(a + b) * Q + (n + 1) * a ^ n, ?_⟩
      rw [sub_sub, sub_eq_iff_eq_add] at hQ
      rw [pow_succ, hQ]
      simp only [Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one]
      ring

/-- **The `r`-th root modulo `x^{j+1}`.** If `r` is a unit and `u(0) = 1`, then
`powRootApprox u r j` has degree at most `j`, constant term `1`, and its `r`-th power is
congruent to `u` modulo `x^{j+1}`. -/
theorem powRootApprox_spec {u : R[X]} {r : ℕ} (hr : IsUnit (r : R)) (hu : u.coeff 0 = 1)
    (j : ℕ) :
    (powRootApprox u r j).natDegree ≤ j ∧ (powRootApprox u r j).coeff 0 = 1 ∧
      X ^ (j + 1) ∣ powRootApprox u r j ^ r - u := by
  induction j with
  | zero =>
    refine ⟨by simp, by simp, ?_⟩
    rw [zero_add, pow_one, X_dvd_iff, powRootApprox_zero, one_pow, coeff_sub, coeff_one, hu,
      ite_eq_left rfl, sub_self]
  | succ j ih =>
    obtain ⟨hdeg, h0, hdvd⟩ := ih
    set k := powRootApprox u r j
    set c := Ring.inverse (r : R) * (u.coeff (j + 1) - (k ^ r).coeff (j + 1)) with hc
    rw [powRootApprox_succ]
    refine ⟨natDegree_add_le_of_degree_le ?_ ?_, ?_, ?_⟩
    · exact hdeg.trans (Nat.le_succ j)
    · exact natDegree_C_mul_X_pow_le c (j + 1)
    · rw [coeff_add, h0, coeff_C_mul_X_pow, ite_eq_right (by omega), add_zero]
    · obtain ⟨w, hw⟩ := hdvd
      obtain ⟨Q, hQ⟩ := sq_dvd_add_pow_sub k (C c * X ^ (j + 1)) r
      have hw0 : w.coeff 0 = (k ^ r).coeff (j + 1) - u.coeff (j + 1) := by
        have := congrArg (fun p ↦ p.coeff (j + 1)) hw
        simp only [coeff_sub] at this
        rw [this, coeff_X_pow_mul', ite_eq_left le_rfl, Nat.sub_self]
      have hX : X ∣ k ^ (r - 1) - 1 := by
        rw [X_dvd_iff, coeff_sub, coeff_zero_eq_eval_zero, eval_pow, ← coeff_zero_eq_eval_zero, h0,
          one_pow, coeff_one, ite_eq_left rfl, sub_self]
      obtain ⟨v, hv⟩ := hX
      have hrc : (r : R) * c = u.coeff (j + 1) - (k ^ r).coeff (j + 1) := by
        rw [hc, ← mul_assoc, Ring.mul_inverse_cancel _ hr, one_mul]
      have hw' : w = C (w.coeff 0) + X * (w /ₘ X) := by
        conv_lhs => rw [← modByMonic_add_div w X, modByMonic_X, ← coeff_zero_eq_eval_zero]
      have hsplit : (k + C c * X ^ (j + 1)) ^ r - u =
          ((k + C c * X ^ (j + 1)) ^ r - k ^ r - (r : R[X]) * k ^ (r - 1) * (C c * X ^ (j + 1))) +
            (r : R[X]) * C c * X ^ (j + 1) * (k ^ (r - 1) - 1) +
              ((k ^ r - u) + (r : R[X]) * C c * X ^ (j + 1)) := by
        ring
      have hlast :
          (k ^ r - u) + (r : R[X]) * C c * X ^ (j + 1) = X ^ (j + 1 + 1) * (w /ₘ X) := by
        rw [hw]
        conv_lhs => rw [hw']
        have : (r : R[X]) * C c = - C (w.coeff 0) := by
          rw [← C_eq_natCast, ← C_mul, hrc, hw0, ← C_neg, neg_sub]
        linear_combination (X ^ (j + 1)) * this
      rw [hsplit, hQ, hv, hlast]
      refine dvd_add (dvd_add (Dvd.dvd.mul_right ?_ _)
        (Dvd.intro ((r : R[X]) * C c * v) (by ring))) (dvd_mul_right _ _)
      rw [mul_pow, ← pow_mul]
      exact Dvd.dvd.mul_left (pow_dvd_pow _ (by omega)) _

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

/-- **Correctness of the decomposition procedure.** Let `r` be a unit of `R`.
Then `kozenLandau f r = some (g, h)` exactly when `f = g ∘ h` is a normal decomposition with left
degree `r`; in particular the procedure returns `none` exactly when no such decomposition exists
(von zur Gathen–Gerhard, Exercise 20.3 and Algorithm 20.4, pp. 581–582). The condition
`r ∣ deg f` of the source is not needed: without it there is no normal decomposition, and the
procedure returns `none`. Likewise `f` need not be assumed monic: a polynomial with a normal
decomposition is monic. -/
theorem kozenLandau_eq_some_iff {f : R[X]} {r : ℕ} (hr : IsUnit (r : R)) (g h : R[X]) :
    kozenLandau f r = some (g, h) ↔ IsNormalDecomposition f r g h := by
  refine ⟨isNormalDecomposition_of_kozenLandau_eq_some, fun H ↦ ?_⟩
  rcases subsingleton_or_nontrivial R with hR | hR
  · unfold kozenLandau
    dsimp only
    rw [Subsingleton.elim ((powRootApprox f.reverse r (f.natDegree / r - 1)).reflect
      (f.natDegree / r)) h, Subsingleton.elim (∑ i ∈ Finset.range (r + 1),
        C ((adicDigit h f i).coeff 0) * X ^ i) g, ite_eq_left H]
  have hs := H.one_le_natDegree
  have hf : f.Monic := H.2.2.2.2 ▸ H.1.comp H.2.1 (by omega)
  have hfs := H.natDegree_div hr
  obtain ⟨hdeg, h0, hdvd⟩ := powRootApprox_spec hr
    (by rw [coeff_zero_reverse, hf.leadingCoeff]) (f.natDegree / r - 1)
  rw [hfs, Nat.sub_add_cancel hs] at hdvd
  have hk : powRootApprox f.reverse r (f.natDegree / r - 1) = h.reverse :=
    (H.dvd_pow_sub_reverse_iff hr (by omega) h0).mp (by rwa [hfs])
  have hh' : (powRootApprox f.reverse r (f.natDegree / r - 1)).reflect (f.natDegree / r) = h := by
    rw [hk, hfs, reverse, reflect_reflect]
  have hg' : ∑ i ∈ Finset.range (r + 1), C ((adicDigit h f i).coeff 0) * X ^ i = g := by
    have e := (eq_comp_iff_adicDigit_eq H.2.1 hs f g).mp H.2.2.2.2
    simp only [e, coeff_C_zero]
    exact (as_sum_range_C_mul_X_pow' g (by rw [H.2.2.1]; omega)).symm
  unfold kozenLandau
  dsimp only
  rw [hh', hg', ite_eq_left H]

/-- The decomposition procedure fails exactly when there is no normal decomposition. -/
theorem kozenLandau_eq_none_iff {f : R[X]} {r : ℕ} (hr : IsUnit (r : R)) :
    kozenLandau f r = none ↔ ∀ g h : R[X], ¬ IsNormalDecomposition f r g h := by
  rw [Option.eq_none_iff_forall_ne_some, Prod.forall]
  simp only [Ne, kozenLandau_eq_some_iff hr]

section Field

variable {K : Type*} [Field K]

/-- Over a field, a decomposition `f = g ∘ h` of a monic `f` with `h` nonconstant can be
normalized: `f = g' ∘ h'` is a normal decomposition with `deg g' = deg g` and `deg h' = deg h`,
where `h' = c⁻¹ (h - h(0))` for the leading coefficient `c` of `h`. -/
theorem exists_isNormalDecomposition {f g h : K[X]} (hf : f.Monic) (hfgh : f = g.comp h)
    (hh : 0 < h.natDegree) :
    ∃ g' h', IsNormalDecomposition f g.natDegree g' h' ∧ h'.natDegree = h.natDegree := by
  have hc : h.leadingCoeff ≠ 0 := leadingCoeff_ne_zero.mpr (by rintro rfl; simp at hh)
  set h' := C h.leadingCoeff⁻¹ * (h - C (h.coeff 0))
  set l := C h.leadingCoeff * X + C (h.coeff 0)
  have hl : l.natDegree = 1 := by
    simp only [l]
    rw [natDegree_add_C, natDegree_C_mul_X _ hc]
  have hlh : l.comp h' = h := by
    simp only [l, h', add_comp, mul_comp, C_comp, X_comp, ← mul_assoc, ← C_mul,
      mul_inv_cancel₀ hc, C_1, one_mul, sub_add_cancel]
  have hdeg' : h'.natDegree = h.natDegree := by
    simp only [h']
    rw [natDegree_C_mul (inv_ne_zero hc), natDegree_sub_C]
  have hm' : h'.Monic := by
    have hlt : (C (h.coeff 0)).degree < h.degree := by
      refine degree_C_le.trans_lt ?_
      rw [degree_eq_natDegree (leadingCoeff_ne_zero.mp hc)]
      exact WithBot.coe_lt_coe.mpr hh
    rw [Monic, leadingCoeff_mul, leadingCoeff_C, leadingCoeff_sub_of_degree_lt hlt,
      inv_mul_cancel₀ hc]
  have hf' : f = (g.comp l).comp h' := by rw [comp_assoc, hlh, hfgh]
  have hd0 : h'.natDegree ≠ 0 := by omega
  refine ⟨g.comp l, h', ⟨?_, hm', by rw [natDegree_comp, hl, mul_one], ?_, hf'⟩, hdeg'⟩
  · have := congrArg leadingCoeff hf'
    rwa [leadingCoeff_comp hd0, hm'.leadingCoeff, one_pow, mul_one, hf.leadingCoeff, eq_comm]
      at this
  · simp [h']

end Field

/-! ### Compatibility with injective ring homomorphisms -/

section Map

variable {S : Type*} [CommRing S] {φ : R →+* S}

/-- The approximate `r`-th root commutes with ring homomorphisms when `r` is a unit. -/
theorem map_powRootApprox {r : ℕ} (hr : IsUnit (r : R)) (u : R[X]) (j : ℕ) :
    (powRootApprox u r j).map φ = powRootApprox (u.map φ) r j := by
  induction j with
  | zero => rw [powRootApprox_zero, powRootApprox_zero, Polynomial.map_one]
  | succ j ih =>
    rw [powRootApprox_succ, powRootApprox_succ, Polynomial.map_add, Polynomial.map_mul, map_C,
      Polynomial.map_pow, map_X, ih, map_mul, hr.map_ringInverse, map_natCast, map_sub, ← coeff_map,
      ← coeff_map, Polynomial.map_pow, ih]

/-- Normal decompositions are detected after an injective ring homomorphism. -/
theorem isNormalDecomposition_map_iff (hφ : Function.Injective φ) {f g h : R[X]} {r : ℕ} :
    IsNormalDecomposition (f.map φ) r (g.map φ) (h.map φ) ↔ IsNormalDecomposition f r g h := by
  simp only [isNormalDecomposition_iff, natDegree_map_eq_of_injective hφ, coeff_map,
    ← map_comp, (map_injective φ hφ).eq_iff, map_eq_zero_iff φ hφ, ← hφ.monic_map_iff]

/-- The decomposition procedure commutes with injective ring homomorphisms, when `r` is a unit. -/
theorem kozenLandau_map (hφ : Function.Injective φ) {r : ℕ} (hr : IsUnit (r : R)) (f : R[X]) :
    kozenLandau (f.map φ) r = (kozenLandau f r).map (Prod.map (map φ) (map φ)) := by
  have hrev : (f.map φ).reverse = f.reverse.map φ := by
    rw [reverse, reverse, natDegree_map_eq_of_injective hφ, reflect_map]
  have hh : (powRootApprox (f.map φ).reverse r ((f.map φ).natDegree / r - 1)).reflect
      ((f.map φ).natDegree / r) =
      ((powRootApprox f.reverse r (f.natDegree / r - 1)).reflect (f.natDegree / r)).map φ := by
    rw [natDegree_map_eq_of_injective hφ, hrev, ← map_powRootApprox hr, reflect_map]
  unfold kozenLandau
  dsimp only
  rw [hh]
  set h := (powRootApprox f.reverse r (f.natDegree / r - 1)).reflect (f.natDegree / r)
  by_cases hm : h.Monic
  · have hg : ∑ i ∈ Finset.range (r + 1), C ((adicDigit (h.map φ) (f.map φ) i).coeff 0) * X ^ i =
        (∑ i ∈ Finset.range (r + 1), C ((adicDigit h f i).coeff 0) * X ^ i).map φ := by
      rw [Polynomial.map_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Polynomial.map_mul, map_C, Polynomial.map_pow, map_X, adicDigit_def, adicDigit_def,
        ← Polynomial.map_pow, ← map_divByMonic φ (hm.pow _), ← map_modByMonic φ hm, coeff_map]
    rw [hg, isNormalDecomposition_map_iff hφ]
    split_ifs <;> rfl
  · have hm' : ¬ (h.map φ).Monic := by rwa [← hφ.monic_map_iff]
    rw [ite_eq_right (fun H ↦ hm' H.2.1), ite_eq_right (fun H ↦ hm H.2.1), Option.map_none]

end Map

section Field

variable {K : Type*} [Field K]

/-- **Descent of decompositions.** Let `φ : F → K` be a homomorphism of fields and `f ∈ F[x]` with
`char F ∤ deg f`. If `f^φ = G ∘ H` over `K` with `H` nonconstant, then `f = g ∘ h` over `F` with
`deg g = deg G` and `deg h = deg H`: the decomposition procedure computes the normal
decomposition by rational operations on the coefficients, and it commutes with `φ`
(Schinzel, Theorem 6, p. 20). -/
theorem exists_comp_of_map_eq_comp {F : Type*} [Field F] (φ : F →+* K) {f : F[X]}
    (hdeg : (f.natDegree : F) ≠ 0) {G H : K[X]} (hGH : f.map φ = G.comp H)
    (hH : 0 < H.natDegree) :
    ∃ g h : F[X], f = g.comp h ∧ g.natDegree = G.natDegree ∧ h.natDegree = H.natDegree := by
  have hφ : Function.Injective φ :=
    (injective_iff_map_eq_zero φ).mpr fun x hx ↦ by_contra fun h ↦ (map_ne_zero φ).mpr h hx
  have hf0 : f ≠ 0 := by rintro rfl; simp at hdeg
  have hc : f.leadingCoeff ≠ 0 := leadingCoeff_ne_zero.mpr hf0
  set f₀ := C f.leadingCoeff⁻¹ * f
  have hf₀ : f₀.Monic := by
    rw [Monic, leadingCoeff_mul, leadingCoeff_C, inv_mul_cancel₀ hc]
  have hGH₀ : f₀.map φ = (C (φ f.leadingCoeff⁻¹) * G).comp H := by
    rw [Polynomial.map_mul, map_C, hGH, mul_comp, C_comp]
  have hφc : φ f.leadingCoeff⁻¹ ≠ 0 := (map_ne_zero φ).mpr (inv_ne_zero hc)
  have hGdeg : (C (φ f.leadingCoeff⁻¹) * G).natDegree = G.natDegree := natDegree_C_mul hφc
  obtain ⟨G', H', hN, hH'⟩ := exists_isNormalDecomposition (hf₀.map φ) hGH₀ hH
  rw [hGdeg] at hN
  have hfdeg : f.natDegree = G.natDegree * H.natDegree := by
    rw [← natDegree_map_eq_of_injective hφ f, hGH, natDegree_comp]
  have hr : IsUnit (G.natDegree : F) := by
    refine Ne.isUnit fun h0 ↦ hdeg ?_
    rw [hfdeg, Nat.cast_mul, h0, zero_mul]
  have hrK : IsUnit (G.natDegree : K) := by simpa using hr.map φ
  have hK := (kozenLandau_eq_some_iff hrK G' H').mpr hN
  rw [kozenLandau_map hφ hr, Option.map_eq_some_iff] at hK
  obtain ⟨⟨g, h⟩, hgh, he⟩ := hK
  obtain ⟨-, rfl⟩ := Prod.mk.inj he
  have hn := isNormalDecomposition_of_kozenLandau_eq_some hgh
  refine ⟨C f.leadingCoeff * g, h, ?_, by rw [natDegree_C_mul hc, hn.2.2.1], ?_⟩
  · rw [mul_comp, C_comp, ← hn.2.2.2.2, ← mul_assoc, ← C_mul, mul_inv_cancel₀ hc, C_1, one_mul]
  · rw [← hH', natDegree_map_eq_of_injective hφ]

end Field

end Polynomial

end POLY
