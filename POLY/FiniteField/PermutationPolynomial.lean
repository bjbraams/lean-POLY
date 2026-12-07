/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import Mathlib.FieldTheory.Finite.Basic
public import Mathlib.RingTheory.Polynomial.Dickson
public import Mathlib.FieldTheory.Finite.GaloisField
public import Mathlib.RingTheory.RootsOfUnity.PrimitiveRoots
import Mathlib.FieldTheory.Finite.Extension
import TauCeti.RingTheory.Polynomial.Dickson
import TauCeti.FieldTheory.Finite.RootsOfUnity
import TauCeti.FieldTheory.Finite.Card
import TauCeti.FieldTheory.Finite.FrobeniusFixed

/-!
# Permutation polynomials of finite fields

A polynomial `f` over a finite field `𝔽_q` is a permutation polynomial if `c ↦ f(c)` is a
bijection of `𝔽_q`. This file defines permutation polynomials and proves Hermite's criterion,
the classification of linear and monomial permutation polynomials, and the criterion for
Dickson polynomials (synopsis item 9.7).

The Dickson polynomial `D_k(x, a)` of the source, characterized by
`D_k(y + a/y, a) = y^k + (a/y)^k`, is Mathlib's `Polynomial.dickson 1 a k`.

## Main definitions

* `POLY.Polynomial.IsPermutationPolynomial f`: `c ↦ f(c)` is a bijection of the ring.

## Main results

* `POLY.Polynomial.IsPermutationPolynomial.comp`: compositions of permutation polynomials are
  permutation polynomials.
* `POLY.Polynomial.isPermutationPolynomial_iff_hermite` (Hermite's criterion).
* `POLY.Polynomial.not_isPermutationPolynomial_of_natDegree_dvd_card_sub_one`: no permutation
  polynomial has a degree `d > 1` dividing `q - 1`.
* `POLY.Polynomial.isPermutationPolynomial_of_natDegree_eq_one` and
  `POLY.Polynomial.isPermutationPolynomial_X_pow_iff`: polynomials of degree `1` are
  permutation polynomials, and `x^k` is one if and only if `gcd(k, q - 1) = 1`.
* `POLY.Polynomial.isPermutationPolynomial_dickson_iff`: for `a ≠ 0`, `D_k(x, a)` is a
  permutation polynomial if and only if `gcd(k, q² - 1) = 1`.

The Dickson criterion follows Lidl–Niederreiter. Every `b ∈ 𝔽_q` has the form `u + a/u` with
`u` in the quadratic extension `𝔽_{q²}` (Mathlib's `FiniteField.Extension`), and TauCeti's
`Polynomial.dickson_one_eval_add` gives `D_k(u + a/u, a) = u^k + (a/u)^k`; so `gcd(k, q² - 1) = 1`
makes `D_k` injective. Conversely, for a prime `r` dividing `k` and `q² - 1`, a nontrivial
`r`-th root of unity `β` (TauCeti's `TauCeti.exists_isPrimitiveRoot_of_dvd_natCard_sub_one`)
gives two points `u + a/u ≠ βu + a/(βu)` of `𝔽_q` with the same value, with `u = 1` if
`r ∣ q - 1` and `u^{q+1} = a` (Mathlib's `FiniteField.norm_surjective`) if `r ∣ q + 1`; such
points lie in `𝔽_q` by TauCeti's `TauCeti.FiniteField.pow_card_eq_self_iff_mem_range_algebraMap`.
For `r = 2`, `D_k` is even.

## References

* R. Lidl and H. Niederreiter, *Finite Fields*, Theorem 7.4 and Corollary 7.5, p. 349,
  Theorem 7.8, p. 351, and Theorem 7.16, p. 356.
-/

public section

open Polynomial

namespace POLY

namespace Polynomial

section Ring

variable {R : Type*} [CommRing R]

/-- A polynomial `f` over `R` is a **permutation polynomial** of `R` if the polynomial function
`c ↦ f(c)` is a bijection of `R`. See Lidl–Niederreiter, *Finite Fields*, p. 347. -/
def IsPermutationPolynomial (f : R[X]) : Prop :=
  Function.Bijective fun c : R ↦ f.eval c

/-- Unfolding `POLY.Polynomial.IsPermutationPolynomial`. -/
theorem isPermutationPolynomial_iff {f : R[X]} :
    IsPermutationPolynomial f ↔ Function.Bijective fun c : R ↦ f.eval c := by
  rw [IsPermutationPolynomial]

/-- The composition `f ∘ g` of permutation polynomials is a permutation polynomial.
See Lidl–Niederreiter, *Finite Fields*, p. 351. -/
theorem IsPermutationPolynomial.comp {f g : R[X]} (hf : IsPermutationPolynomial f)
    (hg : IsPermutationPolynomial g) : IsPermutationPolynomial (f.comp g) := by
  rw [isPermutationPolynomial_iff] at *
  simp only [eval_comp]
  exact hf.comp hg

/-- The polynomial `x` is a permutation polynomial. -/
theorem isPermutationPolynomial_X : IsPermutationPolynomial (X : R[X]) := by
  simp only [isPermutationPolynomial_iff, eval_X]
  exact Function.bijective_id

/-- Over a finite ring a polynomial is a permutation polynomial if and only if its polynomial
function is injective. -/
theorem isPermutationPolynomial_iff_injective [Finite R] {f : R[X]} :
    IsPermutationPolynomial f ↔ Function.Injective fun c : R ↦ f.eval c := by
  rw [isPermutationPolynomial_iff]
  exact ⟨fun h ↦ h.1, Finite.injective_iff_bijective.mp⟩

/-- Over a finite ring a polynomial is a permutation polynomial if and only if its polynomial
function is surjective. -/
theorem isPermutationPolynomial_iff_surjective [Finite R] {f : R[X]} :
    IsPermutationPolynomial f ↔ Function.Surjective fun c : R ↦ f.eval c := by
  rw [isPermutationPolynomial_iff]
  exact ⟨fun h ↦ h.2, Finite.surjective_iff_bijective.mp⟩

end Ring

variable {K : Type*} [Field K] [Fintype K]

/-- For a family `g` of elements of `𝔽_q`, `∑ g(c)^{q-1}` is the number of `c` with
`g(c) ≠ 0`, read in `𝔽_q`. -/
theorem sum_pow_card_sub_one_eq_card {ι : Type*} [Fintype ι] [DecidableEq K] (g : ι → K) :
    ∑ c, g c ^ (Fintype.card K - 1) = ((Finset.univ.filter fun c ↦ g c ≠ 0).card : K) := by
  rw [Finset.card_filter, Nat.cast_sum]
  refine Finset.sum_congr rfl fun c _ ↦ ?_
  split_ifs with h
  · rw [FiniteField.pow_card_sub_one_eq_one _ h, Nat.cast_one]
  · rw [not_not.mp h, zero_pow (by have := Fintype.one_lt_card (α := K); lia), Nat.cast_zero]

/-- For a polynomial `g` of degree less than `q`, `∑_{c ∈ 𝔽_q} g(c) = -a_{q-1}`, the negative of
its coefficient of `x^{q-1}`. -/
theorem sum_eval_eq_neg_coeff {g : K[X]} (hg : g.natDegree < Fintype.card K) :
    ∑ c, g.eval c = -g.coeff (Fintype.card K - 1) := by
  classical
  have hq := Fintype.one_lt_card (α := K)
  simp only [eval_eq_sum_range' hg]
  rw [Finset.sum_comm]
  simp only [← Finset.mul_sum]
  rw [Finset.sum_eq_single (Fintype.card K - 1)]
  · rw [sum_pow_card_sub_one_eq_card, Finset.filter_ne', Finset.card_erase_of_mem
      (Finset.mem_univ _), Finset.card_univ, Nat.cast_sub hq.le, FiniteField.cast_card_eq_zero,
      Nat.cast_one, zero_sub, mul_neg_one]
  · intro i hi hne
    rw [FiniteField.sum_pow_lt_card_sub_one K i (by rw [Finset.mem_range] at hi; lia), mul_zero]
  · intro h
    exact absurd (Finset.mem_range.mpr (by lia)) h

/-- Reduction modulo `x^q - x` does not change the polynomial function on `𝔽_q`. -/
theorem eval_modByMonic_X_pow_card_sub_X (g : K[X]) (c : K) :
    (g %ₘ (X ^ Fintype.card K - X)).eval c = g.eval c := by
  conv_rhs => rw [← modByMonic_add_div g (X ^ Fintype.card K - X)]
  rw [eval_add, eval_mul, eval_sub, eval_pow, eval_X, FiniteField.pow_card, sub_self, zero_mul,
    add_zero]

/-- The polynomial `x^q - x` over `𝔽_q` is monic. -/
theorem monic_X_pow_card_sub_X : (X ^ Fintype.card K - X : K[X]).Monic :=
  monic_X_pow_sub ((degree_X_le (R := K)).trans_lt
    (by exact_mod_cast Fintype.one_lt_card (α := K)))

/-- The remainder of `g` on division by `x^q - x` has degree at most `q - 2` if and only if
`∑_{c ∈ 𝔽_q} g(c) = 0`. -/
theorem degree_modByMonic_X_pow_card_sub_X_le_iff (g : K[X]) :
    (g %ₘ (X ^ Fintype.card K - X)).degree ≤ (Fintype.card K - 2 : ℕ) ↔
      ∑ c, g.eval c = 0 := by
  have hq := Fintype.one_lt_card (α := K)
  have hdeg : (g %ₘ (X ^ Fintype.card K - X)).natDegree < Fintype.card K := by
    have := natDegree_modByMonic_lt g (monic_X_pow_card_sub_X (K := K))
      fun h ↦ by
        have := congrArg natDegree h
        rw [natDegree_X_pow_sub_X hq, natDegree_one] at this
        lia
    rwa [natDegree_X_pow_sub_X hq] at this
  simp_rw [← eval_modByMonic_X_pow_card_sub_X g]
  rw [sum_eval_eq_neg_coeff hdeg, neg_eq_zero, degree_le_iff_coeff_zero]
  constructor
  · intro h
    exact h _ (by exact_mod_cast (by lia : Fintype.card K - 2 < Fintype.card K - 1))
  · intro h m hm
    have hm' : Fintype.card K - 2 < m := by exact_mod_cast hm
    rcases eq_or_lt_of_le (show Fintype.card K - 1 ≤ m by lia) with rfl | hlt
    · exact h
    · exact coeff_eq_zero_of_natDegree_lt (by lia)

/-- The counting step of Hermite's criterion: if `f` has exactly one root in `𝔽_q` and
`∑_{c} f(c)^t = 0` for `1 ≤ t ≤ q - 2`, then every value `a` is taken a number of times that is
`≡ 1` modulo the characteristic. -/
theorem cast_card_fiber_eq_one {f : K[X]} [DecidableEq K] (hroot : ∃! c : K, f.eval c = 0)
    (hsum : ∀ t, 1 ≤ t → t ≤ Fintype.card K - 2 → ∑ c, (f.eval c) ^ t = 0) (a : K) :
    ((Finset.univ.filter fun c ↦ f.eval c = a).card : K) = 1 := by
  have hq := Fintype.one_lt_card (α := K)
  obtain ⟨c₀, hc₀, huniq⟩ := hroot
  have hS : ∑ c, (f.eval c) ^ (Fintype.card K - 1) = -1 := by
    have hfilt : (Finset.univ.filter fun c ↦ f.eval c ≠ 0) = Finset.univ.erase c₀ := by
      ext c
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase, and_true]
      exact ⟨fun h hc ↦ h (hc ▸ hc₀), fun h hc ↦ h (huniq c hc)⟩
    rw [sum_pow_card_sub_one_eq_card, hfilt, Finset.card_erase_of_mem (Finset.mem_univ _),
      Finset.card_univ, Nat.cast_sub hq.le, FiniteField.cast_card_eq_zero, Nat.cast_one,
      zero_sub]
  have h1 : ∑ c, (f.eval c - a) ^ (Fintype.card K - 1) = -1 := by
    simp_rw [sub_eq_add_neg, add_pow]
    rw [Finset.sum_comm, Finset.sum_eq_single (Fintype.card K - 1)]
    · simp only [Nat.sub_self, pow_zero, mul_one, Nat.choose_self, Nat.cast_one]
      exact hS
    · intro m hm hne
      rw [Finset.mem_range] at hm
      simp_rw [mul_assoc]
      rw [← Finset.sum_mul]
      rcases Nat.eq_zero_or_pos m with rfl | hm0
      · simp
      · rw [hsum m hm0 (by lia), zero_mul]
    · intro h
      exact absurd (Finset.mem_range.mpr (by lia)) h
  have h2 : ((Finset.univ.filter fun c ↦ f.eval c = a).card : K) =
      ∑ c, (1 - (f.eval c - a) ^ (Fintype.card K - 1)) := by
    rw [Finset.card_filter, Nat.cast_sum]
    refine Finset.sum_congr rfl fun c _ ↦ ?_
    split_ifs with h
    · rw [h, sub_self, zero_pow (by lia), sub_zero, Nat.cast_one]
    · rw [FiniteField.pow_card_sub_one_eq_one _ (sub_ne_zero.mpr h), sub_self, Nat.cast_zero]
  rw [h2, Finset.sum_sub_distrib, h1, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
    FiniteField.cast_card_eq_zero, zero_mul, zero_sub, neg_neg]

/-- **Hermite's criterion**: let `K = 𝔽_q` have characteristic `p`. A polynomial `f ∈ 𝔽_q[x]`
is a permutation polynomial if and only if `f` has exactly one root in `𝔽_q` and, for each
integer `t` with `1 ≤ t ≤ q - 2` and `p ∤ t`, the remainder of `f^t` on division by `x^q - x`
has degree at most `q - 2`. See Lidl–Niederreiter, *Finite Fields*, Theorem 7.4, p. 349. -/
theorem isPermutationPolynomial_iff_hermite {f : K[X]} :
    IsPermutationPolynomial f ↔
      (∃! c : K, f.eval c = 0) ∧
        ∀ t : ℕ, 1 ≤ t → t ≤ Fintype.card K - 2 → ¬ ringChar K ∣ t →
          ((f ^ t) %ₘ (X ^ Fintype.card K - X)).degree ≤ (Fintype.card K - 2 : ℕ) := by
  classical
  have hq := Fintype.one_lt_card (α := K)
  simp_rw [degree_modByMonic_X_pow_card_sub_X_le_iff, eval_pow]
  constructor
  · intro hf
    refine ⟨?_, fun t ht1 ht2 _ ↦ ?_⟩
    · obtain ⟨c, hc⟩ := hf.2 0
      exact ⟨c, hc, fun c' hc' ↦ hf.1 (hc'.trans hc.symm)⟩
    · rw [hf.sum_comp (fun x ↦ x ^ t)]
      exact FiniteField.sum_pow_lt_card_sub_one K t (by lia)
  · rintro ⟨hroot, hsum⟩
    have hsum' : ∀ t, 1 ≤ t → t ≤ Fintype.card K - 2 → ∑ c, (f.eval c) ^ t = 0 := by
      intro t ht1 ht2
      have hp := CharP.char_is_prime K (ringChar K)
      have := Fact.mk hp
      obtain ⟨e, s, hs, rfl⟩ := Nat.exists_eq_pow_mul_and_not_dvd (n := t) (by lia)
        (ringChar K) hp.one_lt.ne'
      have hs1 : 1 ≤ s := Nat.pos_of_ne_zero (by rintro rfl; simp at ht1)
      have hst : s ≤ ringChar K ^ e * s := Nat.le_mul_of_pos_left _ (pow_pos hp.pos _)
      simp_rw [mul_comm (ringChar K ^ e) s, pow_mul]
      rw [← sum_pow_char_pow, hsum s hs1 (hst.trans ht2) hs, zero_pow (pow_pos hp.pos _).ne']
    rw [isPermutationPolynomial_iff_surjective]
    intro a
    have h := cast_card_fiber_eq_one hroot hsum' a
    obtain ⟨c, hc⟩ := Finset.card_pos.mp (Nat.pos_of_ne_zero fun h0 ↦ by
      rw [h0, Nat.cast_zero] at h
      exact zero_ne_one h)
    exact ⟨c, (Finset.mem_filter.mp hc).2⟩

/-- If `d > 1` divides `q - 1`, there is no permutation polynomial of `𝔽_q` of degree `d`.
See Lidl–Niederreiter, *Finite Fields*, Corollary 7.5, p. 349. -/
theorem not_isPermutationPolynomial_of_natDegree_dvd_card_sub_one {f : K[X]}
    (hd : 1 < f.natDegree) (hdvd : f.natDegree ∣ Fintype.card K - 1) :
    ¬ IsPermutationPolynomial f := by
  intro hf
  have hq := Fintype.one_lt_card (α := K)
  obtain ⟨t, ht⟩ := hdvd
  have ht1 : 1 ≤ t := Nat.pos_of_ne_zero (by rintro rfl; lia)
  have ht2 : t ≤ Fintype.card K - 2 := by
    have h2t : 2 * t ≤ Fintype.card K - 1 := ht ▸ Nat.mul_le_mul_right t hd
    lia
  have hpt : ¬ ringChar K ∣ t := by
    intro h
    have hpq : ringChar K ∣ Fintype.card K := by
      rw [← CharP.cast_eq_zero_iff K, FiniteField.cast_card_eq_zero]
    have hp := CharP.char_is_prime K (ringChar K)
    have h1 : ringChar K ∣ Fintype.card K - 1 := ht ▸ h.mul_left _
    have : ringChar K ∣ 1 := by
      have := Nat.dvd_sub hpq h1
      rwa [Nat.sub_sub_self hq.le] at this
    exact hp.one_lt.ne' (Nat.dvd_one.mp this)
  have h := (isPermutationPolynomial_iff_hermite.mp hf).2 t ht1 ht2 hpt
  have hf0 : f ≠ 0 := ne_zero_of_natDegree_gt hd
  have hdeg : (f ^ t).natDegree = Fintype.card K - 1 := by
    rw [natDegree_pow, ht, mul_comm]
  rw [(modByMonic_eq_self_iff monic_X_pow_card_sub_X).mpr ?_] at h
  · rw [degree_eq_natDegree (pow_ne_zero _ hf0), hdeg, Nat.cast_le] at h
    lia
  · rw [degree_eq_natDegree (pow_ne_zero _ hf0), hdeg, degree_eq_natDegree
      (monic_X_pow_card_sub_X (K := K)).ne_zero, natDegree_X_pow_sub_X hq]
    exact_mod_cast (by lia : Fintype.card K - 1 < Fintype.card K)

/-- Every polynomial of degree `1` over a field is a permutation polynomial.
See Lidl–Niederreiter, *Finite Fields*, Theorem 7.8, p. 351. -/
theorem isPermutationPolynomial_of_natDegree_eq_one {f : K[X]} (hf : f.natDegree = 1) :
    IsPermutationPolynomial f := by
  have ha : f.coeff 1 ≠ 0 := by
    rw [← hf]
    exact leadingCoeff_ne_zero.mpr (ne_zero_of_natDegree_gt (n := 0) (by lia))
  rw [isPermutationPolynomial_iff_injective, eq_X_add_C_of_natDegree_le_one hf.le]
  intro x y hxy
  simpa [ha] using hxy

/-- For `k ≥ 1`, the monomial `x^k` is a permutation polynomial of `𝔽_q` if and only if
`gcd(k, q - 1) = 1`. See Lidl–Niederreiter, *Finite Fields*, Theorem 7.8, p. 351. -/
theorem isPermutationPolynomial_X_pow_iff {k : ℕ} (hk : 1 ≤ k) :
    IsPermutationPolynomial (X ^ k : K[X]) ↔ Nat.Coprime k (Fintype.card K - 1) := by
  classical
  have hcard : Nat.card Kˣ = Fintype.card K - 1 := by
    rw [Nat.card_eq_fintype_card, Fintype.card_units]
  rw [isPermutationPolynomial_iff_injective]
  simp only [eval_pow, eval_X]
  constructor
  · intro h
    by_contra hc
    obtain ⟨p, hp, hpk, hpq⟩ := Nat.Prime.not_coprime_iff_dvd.mp hc
    have := Fact.mk hp
    obtain ⟨u, hu⟩ := exists_prime_orderOf_dvd_card' (G := Kˣ) p (hcard ▸ hpq)
    have h1 : ((u : K)) ^ k = 1 ^ k := by
      rw [one_pow, ← Units.val_pow_eq_pow_val, orderOf_dvd_iff_pow_eq_one.mp (hu ▸ hpk),
        Units.val_one]
    have := h h1
    rw [← Units.val_one, Units.val_inj] at this
    rw [this, orderOf_one] at hu
    exact hp.one_lt.ne hu
  · intro hc x y hxy
    dsimp only at hxy
    rcases eq_or_ne x 0 with rfl | hx
    · rw [zero_pow (by lia : k ≠ 0)] at hxy
      exact (pow_eq_zero_iff (by lia : k ≠ 0)).mp hxy.symm |>.symm
    rcases eq_or_ne y 0 with rfl | hy
    · rw [zero_pow (by lia : k ≠ 0)] at hxy
      exact (pow_eq_zero_iff (by lia : k ≠ 0)).mp hxy
    have hb := (Nat.Coprime.pow_left_bijective (G := Kˣ) (hcard ▸ hc.symm)).1
    have : Units.mk0 x hx = Units.mk0 y hy :=
      hb (Units.ext (by simpa using hxy))
    simpa using congrArg Units.val this

omit [Fintype K] in
/-- `q² - 1 = (q + 1)(q - 1)` for the cardinality `q` of a finite field. -/
private lemma card_sq_sub_one [Fintype K] :
    Fintype.card K ^ 2 - 1 = (Fintype.card K + 1) * (Fintype.card K - 1) := by
  have hq := Fintype.one_lt_card (α := K)
  obtain ⟨m, hm⟩ : ∃ m, Fintype.card K = m + 1 := ⟨_, (Nat.succ_pred_eq_of_pos (by lia)).symm⟩
  rw [hm]
  ring_nf
  lia

omit [Fintype K] in
/-- Over an extension `E` of degree `2`, every `b ∈ K` has the form `u + a/u`. -/
theorem exists_add_div_eq {E : Type*} [Field E] [Algebra K E] [Finite E]
    (hE : Module.finrank K E = 2) {a : K} (ha : a ≠ 0) (b : K) :
    ∃ u : E, u ≠ 0 ∧ u + algebraMap K E a / u = algebraMap K E b := by
  set g : K[X] := X ^ 2 - C b * X + C a with hg
  have hgdeg : g.natDegree = 2 := by rw [hg]; compute_degree!
  have hg0 : g ≠ 0 := fun h ↦ by simp [h] at hgdeg
  have hgu : ¬ IsUnit g := fun h ↦ by
    rw [natDegree_eq_zero_of_isUnit h] at hgdeg
    exact absurd hgdeg (by norm_num)
  obtain ⟨h, hirr, hdvd⟩ := WfDvdMonoid.exists_irreducible_factor hgu hg0
  have := Fact.mk hirr
  have hfin : Module.finrank K (AdjoinRoot h) = h.natDegree := by
    rw [(AdjoinRoot.powerBasis hirr.ne_zero).finrank, AdjoinRoot.powerBasis_dim]
  have hle : h.natDegree ≤ 2 := hgdeg ▸ natDegree_le_of_dvd hdvd hg0
  have hpos := hirr.natDegree_pos
  obtain ⟨φ⟩ := FiniteField.nonempty_algHom_of_finrank_dvd (F := K) (K := AdjoinRoot h)
    (L := E) (by rw [hfin, hE]; interval_cases h.natDegree <;> norm_num)
  set u := φ (AdjoinRoot.root h)
  have hu : aeval u g = 0 := by
    obtain ⟨c, hc⟩ := hdvd
    rw [hc, map_mul, aeval_algHom_apply, AdjoinRoot.aeval_eq, AdjoinRoot.mk_self, map_zero,
      zero_mul]
  simp only [hg, map_add, map_sub, map_pow, map_mul, aeval_X, aeval_C] at hu
  have hu0 : u ≠ 0 := by
    rintro h0
    rw [h0] at hu
    simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero, sub_self,
      zero_add, FaithfulSMul.algebraMap_eq_zero_iff] at hu
    exact ha hu
  refine ⟨u, hu0, ?_⟩
  field_simp
  linear_combination hu

omit [Fintype K] in
/-- Evaluation of a Dickson polynomial commutes with an algebra map. -/
theorem algebraMap_eval_dickson {E : Type*} [Field E] [Algebra K E] (a b : K) (k : ℕ) :
    algebraMap K E ((dickson 1 a k).eval b) =
      (dickson 1 (algebraMap K E a) k).eval (algebraMap K E b) := by
  rw [← aeval_algebraMap_apply_eq_algebraMap_eval, aeval_def, eval₂_eq_eval_map, map_dickson]

/-- If `β^k = 1`, `β ≠ 1` and `β u² ≠ A`, then `u + A/u` and `βu + A/(βu)` are distinct points
with the same value of `D_k(·, A)`. -/
theorem dickson_eval_add_div_mul {F : Type*} [Field F] {A u β : F} {k : ℕ} (hu : u ≠ 0)
    (hβ : β ≠ 0) (hβk : β ^ k = 1) (hβ1 : β ≠ 1) (hβA : β * u ^ 2 ≠ A) :
    (dickson 1 A k).eval (u + A / u) = (dickson 1 A k).eval (β * u + A / (β * u)) ∧
      u + A / u ≠ β * u + A / (β * u) := by
  refine ⟨?_, fun h ↦ ?_⟩
  · rw [Polynomial.dickson_one_eval_add (mul_div_cancel₀ A hu),
      Polynomial.dickson_one_eval_add (mul_div_cancel₀ A (mul_ne_zero hβ hu)), mul_pow, hβk,
      div_pow, div_pow, mul_pow, hβk, one_mul]
  · have : (β - 1) * (β * u ^ 2 - A) = 0 := by
      field_simp at h
      linear_combination -h
    rcases mul_eq_zero.mp this with h1 | h1
    · exact hβ1 (sub_eq_zero.mp h1)
    · exact hβA (sub_eq_zero.mp h1)

/-- A primitive `r`-th root of unity, `r ≥ 3`, yields an `r`-th root of unity different from `1`
and from any prescribed `v`. -/
theorem exists_pow_eq_one_ne {F : Type*} [Field F] {r : ℕ} {ζ : F} (hζ : IsPrimitiveRoot ζ r)
    (hr : 3 ≤ r) (v : F) : ∃ β : F, β ^ r = 1 ∧ β ≠ 1 ∧ β ≠ v := by
  have h1 : ζ ≠ 1 := hζ.ne_one (by lia)
  have h2 : ζ ^ 2 ≠ 1 := hζ.pow_ne_one_of_pos_of_lt (by norm_num) (by lia)
  by_cases hv : ζ = v
  · refine ⟨ζ ^ 2, by rw [← pow_mul, mul_comm, pow_mul, hζ.pow_eq_one, one_pow], h2, ?_⟩
    rw [← hv]
    intro h
    refine h1 (mul_left_cancel₀ (hζ.ne_zero (by lia)) ?_)
    rw [mul_one, ← sq, h]
  · exact ⟨ζ, hζ.pow_eq_one, h1, hv⟩

omit [Fintype K] in
/-- If `u^{q+1} = a` in an extension `E` of `K = 𝔽_q`, then `u + a/u` lies in `K`. -/
theorem exists_algebraMap_eq_add_div [Finite K] {E : Type*} [Field E] [Finite E] [Algebra K E]
    {a : K} {u : E} (hu : u ≠ 0) (hua : u ^ (Nat.card K + 1) = algebraMap K E a) :
    ∃ b : K, algebraMap K E b = u + algebraMap K E a / u := by
  have := Fintype.ofFinite K
  have hq : u ^ Fintype.card K = algebraMap K E a / u := by
    rw [eq_div_iff hu, ← pow_succ, ← hua, Nat.card_eq_fintype_card]
  have hf := FiniteField.coe_frobeniusAlgHom K E
  have key : (u + algebraMap K E a / u) ^ Fintype.card K = u + algebraMap K E a / u := by
    have h1 := congrFun hf (u + algebraMap K E a / u)
    rw [map_add, map_div₀, AlgHom.commutes, congrFun hf u, hq] at h1
    have ha0 : algebraMap K E a ≠ 0 := by rw [← hua]; exact pow_ne_zero _ hu
    rw [← h1, div_div_cancel₀ ha0, add_comm]
  obtain ⟨b, hb⟩ := (TauCeti.FiniteField.pow_card_eq_self_iff_mem_range_algebraMap _).mp key
  exact ⟨b, hb⟩

/-- The `⇐` direction of the Dickson criterion. -/
theorem injective_dickson_of_coprime {k : ℕ} (hk : 1 ≤ k) {a : K} (ha : a ≠ 0)
    (hc : Nat.Coprime k (Fintype.card K ^ 2 - 1)) :
    Function.Injective fun c : K ↦ (dickson 1 a k).eval c := by
  have := Fact.mk (CharP.char_is_prime K (ringChar K))
  let E := FiniteField.Extension K (ringChar K) 2
  let _ : Fintype E := Fintype.ofFinite E
  have hE : Module.finrank K E = 2 := FiniteField.finrank_extension K _ 2
  have hcE : Fintype.card E = Fintype.card K ^ 2 := by
    rw [← Nat.card_eq_fintype_card, FiniteField.natCard_extension, Nat.card_eq_fintype_card]
  have hpow : Function.Injective fun x : E ↦ x ^ k := by
    have := ((isPermutationPolynomial_X_pow_iff (K := E) hk).mpr (hcE ▸ hc)).1
    simpa using this
  intro b c hbc
  dsimp only at hbc
  obtain ⟨u, hu0, hu⟩ := exists_add_div_eq hE ha b
  obtain ⟨v, hv0, hv⟩ := exists_add_div_eq hE ha c
  set A := algebraMap K E a
  have h := congrArg (algebraMap K E) hbc
  rw [algebraMap_eval_dickson, algebraMap_eval_dickson, ← hu, ← hv,
    Polynomial.dickson_one_eval_add (mul_div_cancel₀ A hu0),
    Polynomial.dickson_one_eval_add (mul_div_cancel₀ A hv0)] at h
  have hprod : (u ^ k - v ^ k) * (u ^ k - (A / v) ^ k) = 0 := by
    have h1 : u ^ k * (A / u) ^ k = A ^ k := by rw [← mul_pow, mul_div_cancel₀ A hu0]
    have h2 : v ^ k * (A / v) ^ k = A ^ k := by rw [← mul_pow, mul_div_cancel₀ A hv0]
    linear_combination u ^ k * h - h1 + h2
  refine (algebraMap K E).injective ?_
  rw [← hu, ← hv]
  rcases mul_eq_zero.mp hprod with h3 | h3
  · rw [hpow (sub_eq_zero.mp h3)]
  · rw [hpow (sub_eq_zero.mp h3), div_div_cancel₀ (by simpa [A] using ha), add_comm]

/-- The `⇒` direction of the Dickson criterion, for an odd prime `r` dividing `k` and `q + 1`. -/
theorem not_injective_dickson_of_dvd_card_add_one {k r : ℕ} (hr : r.Prime) (hr3 : 3 ≤ r)
    (hrk : r ∣ k) (hrq : r ∣ Fintype.card K + 1) {a : K} (ha : a ≠ 0) :
    ¬ Function.Injective fun c : K ↦ (dickson 1 a k).eval c := by
  intro hinj
  have := Fact.mk (CharP.char_is_prime K (ringChar K))
  let E := FiniteField.Extension K (ringChar K) 2
  have hcE : Nat.card E = Fintype.card K ^ 2 := by
    rw [FiniteField.natCard_extension, Nat.card_eq_fintype_card]
  have hq := Fintype.one_lt_card (α := K)
  have hsq := card_sq_sub_one (K := K)
  set A := algebraMap K E a
  obtain ⟨γ, hγ⟩ := FiniteField.norm_surjective K E a
  have hγA : γ ^ (Nat.card K + 1) = A := by
    rw [show A = algebraMap K E (Algebra.norm K γ) by rw [hγ], FiniteField.algebraMap_norm_eq_pow,
      hcE, Nat.card_eq_fintype_card, hsq,
      Nat.mul_div_cancel _ (by lia)]
  have hγ0 : γ ≠ 0 := by
    rintro rfl
    exact ha (by simpa [A] using hγA.symm)
  obtain ⟨ζ, hζ⟩ := TauCeti.exists_isPrimitiveRoot_of_dvd_natCard_sub_one (F := E)
    (d := r) (by rw [hcE, hsq]; exact dvd_mul_of_dvd_left hrq _)
  obtain ⟨β, hβr, hβ1, hβv⟩ := exists_pow_eq_one_ne hζ hr3 (A / γ ^ 2)
  have hβ0 : β ≠ 0 := fun h ↦ by simp [h, hr.ne_zero] at hβr
  have hβA : β * γ ^ 2 ≠ A := fun h ↦ hβv (by rw [← h, mul_div_cancel_right₀ _ (by simpa)])
  have hβk : β ^ k = 1 := by obtain ⟨m, rfl⟩ := hrk; rw [pow_mul, hβr, one_pow]
  have hβq : β ^ (Nat.card K + 1) = 1 := by
    obtain ⟨m, hm⟩ := hrq
    rw [Nat.card_eq_fintype_card, hm, pow_mul, hβr, one_pow]
  obtain ⟨b, hb⟩ := exists_algebraMap_eq_add_div hγ0 hγA
  obtain ⟨c, hc⟩ := exists_algebraMap_eq_add_div (mul_ne_zero hβ0 hγ0)
    (by rw [mul_pow, hβq, one_mul, hγA])
  obtain ⟨h1, h2⟩ := dickson_eval_add_div_mul hγ0 hβ0 hβk hβ1 hβA
  refine h2 (hb ▸ hc ▸ congrArg (algebraMap K E) (hinj ?_))
  apply (algebraMap K E).injective
  simp only [algebraMap_eval_dickson, hb, hc]
  exact h1

/-- The `⇒` direction of the Dickson criterion, for an odd prime `r` dividing `k` and `q - 1`. -/
theorem not_injective_dickson_of_dvd_card_sub_one {k r : ℕ} (hr3 : 3 ≤ r) (hrk : r ∣ k)
    (hrq : r ∣ Fintype.card K - 1) (a : K) :
    ¬ Function.Injective fun c : K ↦ (dickson 1 a k).eval c := by
  intro hinj
  obtain ⟨ζ, hζ⟩ := TauCeti.exists_isPrimitiveRoot_of_dvd_natCard_sub_one (F := K) (d := r)
    (by rwa [Nat.card_eq_fintype_card])
  obtain ⟨β, hβr, hβ1, hβv⟩ := exists_pow_eq_one_ne hζ hr3 a
  have hβ0 : β ≠ 0 := fun h ↦ by simp [h, (by lia : r ≠ 0)] at hβr
  have hβk : β ^ k = 1 := by obtain ⟨m, rfl⟩ := hrk; rw [pow_mul, hβr, one_pow]
  obtain ⟨h1, h2⟩ := dickson_eval_add_div_mul (A := a) one_ne_zero hβ0 hβk hβ1
    (by rwa [one_pow, mul_one])
  exact h2 (hinj h1)

/-- **Dickson permutation polynomials**: for `k ≥ 1` and `a ∈ 𝔽_q^×`, the Dickson polynomial
`D_k(x, a)` (Mathlib's `Polynomial.dickson 1 a k`) is a permutation polynomial of `𝔽_q` if and
only if `gcd(k, q² - 1) = 1`. See Lidl–Niederreiter, *Finite Fields*, Theorem 7.16, p. 356. -/
theorem isPermutationPolynomial_dickson_iff {k : ℕ} (hk : 1 ≤ k) {a : K} (ha : a ≠ 0) :
    IsPermutationPolynomial (dickson 1 a k) ↔ Nat.Coprime k (Fintype.card K ^ 2 - 1) := by
  rw [isPermutationPolynomial_iff_injective]
  refine ⟨fun hinj ↦ ?_, injective_dickson_of_coprime hk ha⟩
  by_contra hc
  obtain ⟨r, hr, hrk, hrq⟩ := Nat.Prime.not_coprime_iff_dvd.mp hc
  have hq := Fintype.one_lt_card (α := K)
  have hsq := card_sq_sub_one (K := K)
  rcases hr.eq_two_or_odd' with rfl | hodd
  · have hodd : Odd (Nat.card K) := by
      rw [Nat.card_eq_fintype_card, ← Nat.not_even_iff_odd]
      rintro ⟨m, hm⟩
      have : 1 ≤ m ^ 2 := Nat.one_le_pow _ _ (by lia)
      rw [hm] at hrq
      ring_nf at hrq
      lia
    have h2 := TauCeti.FiniteField.ringChar_ne_two_of_odd_card hodd
    have h := @hinj (-1) 1 (by
      dsimp only
      rw [Polynomial.dickson_eval_neg, (even_iff_two_dvd.mpr hrk).neg_one_pow, one_mul])
    exact Ring.neg_one_ne_one_of_char_ne_two h2 h
  have hr3 : 3 ≤ r := by obtain ⟨m, hm⟩ := hodd; have := hr.two_le; lia
  rw [hsq] at hrq
  rcases (Nat.Prime.dvd_mul hr).mp hrq with h | h
  · exact not_injective_dickson_of_dvd_card_add_one hr hr3 hrk h ha hinj
  · exact not_injective_dickson_of_dvd_card_sub_one hr3 hrk h a hinj

end Polynomial

end POLY
