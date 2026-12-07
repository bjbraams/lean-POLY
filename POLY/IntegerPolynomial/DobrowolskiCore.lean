/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import POLY.IntegerPolynomial.Lehmer
public import POLY.IntegerPolynomial.ConfluentVandermonde
public import POLY.IntegerPolynomial.DobrowolskiArith

/-!
# The Cantor–Straus inequality

Let `P ∈ ℤ[X]` be monic, irreducible, neither `X` nor cyclotomic, of degree `d`, with complex
roots `α₁, …, α_d`, and suppose that `x ↦ xⁿ` is injective on the roots for every `n ≥ 1`. For
`k ≥ 1` and a finite set `Q` of primes, the confluent Vandermonde determinant on the points
`αⱼ` (each repeated `k` times) and `αⱼ^p` (`p ∈ Q`) has, by Hadamard's inequality and by the
integrality of resultants together with Dobrowolski's lemma,

`2 d k ∑_{p ∈ Q} log p ≤ d (2k² + |Q|) log n + 2 n (k + ∑_{p ∈ Q} p) log M(P)`,

where `n = d (k + |Q|)`.

## Main results

* `POLY.Polynomial.eq_of_pow_eq_pow`: `αᵢ^a = αⱼ^b` with `a, b ≥ 1` forces `a = b`.
* `POLY.Polynomial.cantorStraus_inequality`: the inequality above.

## References

* F. Brunault, W. Zudilin, *Many Variations of Mahler Measures*, proof of Theorem 2.5,
  pp. 19–22.
* D. C. Cantor, E. G. Straus, *On a conjecture of D. H. Lehmer*, Acta Arith. 42 (1982).
-/

public section

open Polynomial

namespace POLY

namespace Polynomial

section Roots

variable {P : ℤ[X]}

/-- A monic irreducible `P ∈ ℤ[X]` stays irreducible in `ℚ[X]`. -/
theorem irreducible_map_rat (hm : P.Monic) (hirr : Irreducible P) :
    Irreducible (P.map (Int.castRingHom ℚ)) :=
  (hm.irreducible_iff_irreducible_map_fraction_map (K := ℚ)).mp hirr

/-- The complex roots of a monic irreducible `P ∈ ℤ[X]` are simple. -/
theorem nodup_roots_map_complex (hm : P.Monic) (hirr : Irreducible P) :
    (P.map (Int.castRingHom ℂ)).roots.Nodup := by
  have h : P.map (Int.castRingHom ℂ) = (P.map (Int.castRingHom ℚ)).map (algebraMap ℚ ℂ) := by
    rw [Polynomial.map_map]
    congr 1
  rw [h]
  exact nodup_roots ((irreducible_map_rat hm hirr).separable.map)

/-- Evaluating the image in `ℚ[X]` of an integer polynomial at a complex number. -/
theorem aeval_map_int_rat (p : ℤ[X]) (w : ℂ) :
    aeval w (p.map (Int.castRingHom ℚ)) = (p.map (Int.castRingHom ℂ)).eval w := by
  have hc : (algebraMap ℚ ℂ).comp (Int.castRingHom ℚ) = Int.castRingHom ℂ := RingHom.ext_int _ _
  rw [aeval_def, eval₂_map, hc, eval_map]

/-- Every complex root of a monic irreducible `P ∈ ℤ[X]` has minimal polynomial `P` over `ℚ`. -/
theorem minpoly_eq_of_mem_roots (hm : P.Monic) (hirr : Irreducible P) {x : ℂ}
    (hx : x ∈ (P.map (Int.castRingHom ℂ)).roots) :
    minpoly ℚ x = P.map (Int.castRingHom ℚ) := by
  refine (minpoly.eq_of_irreducible_of_monic (irreducible_map_rat hm hirr) ?_
    (hm.map _)).symm
  rw [aeval_map_int_rat]
  exact (mem_roots'.mp hx).2

/-- The Mahler measure of a monic `P ∈ ℤ[X]` is `∏ max(1, |α|)` over its complex roots. -/
theorem mahlerMeasure_eq_prod_max (hm : P.Monic) :
    (P.map (Int.castRingHom ℂ)).mahlerMeasure =
      ((P.map (Int.castRingHom ℂ)).roots.map fun z ↦ max 1 ‖z‖).prod := by
  rw [mahlerMeasure_eq_leadingCoeff_mul_prod_roots, (hm.map _).leadingCoeff, norm_one, one_mul]

/-- A monic irreducible `P ∈ ℤ[X]` that is neither `X` nor cyclotomic has a complex root of
absolute value greater than `1`. -/
theorem exists_one_lt_norm_of_mem_roots (hm : P.Monic) (hirr : Irreducible P) (hX : P ≠ X)
    (hcyc : ∀ n : ℕ, P ≠ cyclotomic n ℤ) :
    ∃ z ∈ (P.map (Int.castRingHom ℂ)).roots, 1 < ‖z‖ := by
  by_contra! h
  have h1 := one_lt_mahlerMeasure_of_irreducible hm hirr hX hcyc
  rw [mahlerMeasure_eq_prod_max hm, Multiset.map_congr rfl fun z hz ↦ max_eq_left (h z hz),
    Multiset.map_const', Multiset.prod_replicate, one_pow] at h1
  exact lt_irrefl _ h1

/-- If `Q(x^a) = 0` for a root `x` of a monic irreducible `P ∈ ℤ[X]`, then `Q(z^a) = 0` for every
root `z` of `P`: `P` divides `Q(X^a)`. -/
theorem aeval_pow_eq_zero_of_mem_roots (hm : P.Monic) (hirr : Irreducible P) {x : ℂ}
    (hx : x ∈ (P.map (Int.castRingHom ℂ)).roots) {a : ℕ} {Q : ℚ[X]} (hQ : aeval (x ^ a) Q = 0)
    {z : ℂ} (hz : z ∈ (P.map (Int.castRingHom ℂ)).roots) : aeval (z ^ a) Q = 0 := by
  have hdvd : minpoly ℚ x ∣ Q.comp (X ^ a) := minpoly.dvd ℚ x (by simpa [aeval_comp] using hQ)
  rw [minpoly_eq_of_mem_roots hm hirr hx, ← minpoly_eq_of_mem_roots hm hirr hz] at hdvd
  obtain ⟨T, hT⟩ := hdvd
  simpa [aeval_comp] using congrArg (aeval z) hT

/-- Every complex root of the minimal polynomial of `x^a`, for a root `x` of a monic `P ∈ ℤ[X]`,
is the `a`-th power of a root of `P`: that minimal polynomial divides `∏ (X - αᵢ^a)`. -/
theorem exists_eq_pow_of_aeval_minpoly_eq_zero (hm : P.Monic) {x : ℂ}
    (hx : x ∈ (P.map (Int.castRingHom ℂ)).roots) {a : ℕ} {w : ℂ}
    (hw : aeval w (minpoly ℚ (x ^ a)) = 0) :
    ∃ z ∈ (P.map (Int.castRingHom ℂ)).roots, w = z ^ a := by
  have hx' : aeval (x ^ a) ((powRootsPoly P a).map (Int.castRingHom ℚ)) = 0 := by
    rw [aeval_map_int_rat, ← IsRoot.def, ← mem_roots ((monic_powRootsPoly hm a).map _).ne_zero,
      roots_map_powRootsPoly hm]
    exact Multiset.mem_map_of_mem _ hx
  obtain ⟨T, hT⟩ := minpoly.dvd ℚ (x ^ a) hx'
  have hw' := congrArg (aeval w) hT
  rw [map_mul, hw, zero_mul, aeval_map_int_rat, ← IsRoot.def,
    ← mem_roots ((monic_powRootsPoly hm a).map _).ne_zero, roots_map_powRootsPoly hm] at hw'
  obtain ⟨z, hz, rfl⟩ := Multiset.mem_map.mp hw'
  exact ⟨z, hz, rfl⟩

/-- For a monic irreducible `P ∈ ℤ[X]`, neither `X` nor cyclotomic, an equality `x^a = y^b`
between powers of complex roots forces `a = b`. Otherwise the minimal polynomial `Q` of `x^a`
has as roots exactly the `a`-th and also exactly the `b`-th powers of the roots of `P`, so the
largest absolute value `ρ > 1` of a root of `P` satisfies `ρ^a = ρ^b`. -/
theorem eq_of_pow_eq_pow (hm : P.Monic) (hirr : Irreducible P) (hX : P ≠ X)
    (hcyc : ∀ n : ℕ, P ≠ cyclotomic n ℤ) {x y : ℂ} (hx : x ∈ (P.map (Int.castRingHom ℂ)).roots)
    (hy : y ∈ (P.map (Int.castRingHom ℂ)).roots) {a b : ℕ} (h : x ^ a = y ^ b) : a = b := by
  by_contra hab
  set R := (P.map (Int.castRingHom ℂ)).roots
  have hQa : ∀ z ∈ R, aeval (z ^ a) (minpoly ℚ (x ^ a)) = 0 := fun z hz ↦
    aeval_pow_eq_zero_of_mem_roots hm hirr hx (minpoly.aeval ℚ _) hz
  have hQb : ∀ z ∈ R, aeval (z ^ b) (minpoly ℚ (x ^ a)) = 0 := fun z hz ↦
    aeval_pow_eq_zero_of_mem_roots hm hirr hy (by rw [← h]; exact minpoly.aeval ℚ _) hz
  obtain ⟨z₀, hz₀, hmax⟩ := R.toFinset.exists_max_image (‖·‖) ⟨x, Multiset.mem_toFinset.mpr hx⟩
  rw [Multiset.mem_toFinset] at hz₀
  have hmax' : ∀ z ∈ R, ‖z‖ ≤ ‖z₀‖ := fun z hz ↦ hmax z (Multiset.mem_toFinset.mpr hz)
  obtain ⟨z₁, hz₁, e₁⟩ := exists_eq_pow_of_aeval_minpoly_eq_zero hm hx (hQb z₀ hz₀)
  obtain ⟨z₂, hz₂, e₂⟩ := exists_eq_pow_of_aeval_minpoly_eq_zero hm hy (h ▸ hQa z₀ hz₀)
  have h1 : ‖z₀‖ ^ b ≤ ‖z₀‖ ^ a := by
    rw [← norm_pow, e₁, norm_pow]
    exact pow_le_pow_left₀ (norm_nonneg _) (hmax' _ hz₁) _
  have h2 : ‖z₀‖ ^ a ≤ ‖z₀‖ ^ b := by
    rw [← norm_pow, e₂, norm_pow]
    exact pow_le_pow_left₀ (norm_nonneg _) (hmax' _ hz₂) _
  obtain ⟨w, hw, hw1⟩ := exists_one_lt_norm_of_mem_roots hm hirr hX hcyc
  have hρ : 1 < ‖z₀‖ := hw1.trans_le (hmax' w hw)
  rcases lt_or_gt_of_ne hab with hlt | hlt
  · exact absurd h1 (not_le.mpr (pow_lt_pow_right₀ hρ hlt))
  · exact absurd h2 (not_le.mpr (pow_lt_pow_right₀ hρ hlt))

end Roots

section Blocks

/-- `|a - b|` for `b ≠ a`, and `1` for `b = a`: the factor contributed by a pair of points to the
confluent Vandermonde determinant. -/
noncomputable def sepNorm (a b : ℂ) : ℝ := if b ≠ a then ‖a - b‖ else 1

/-- `sepNorm a b = |a - b|` for `b ≠ a`. -/
theorem sepNorm_of_ne {a b : ℂ} (h : b ≠ a) : sepNorm a b = ‖a - b‖ := by
  simp [sepNorm, h]

/-- `sepNorm a a = 1`. -/
theorem sepNorm_of_eq {a b : ℂ} (h : b = a) : sepNorm a b = 1 := by
  simp [sepNorm, h]

/-- `sepNorm` is nonnegative. -/
theorem sepNorm_nonneg (a b : ℂ) : 0 ≤ sepNorm a b := by
  unfold sepNorm
  split_ifs <;> positivity

/-- `sepNorm` is symmetric. -/
theorem sepNorm_comm (a b : ℂ) : sepNorm a b = sepNorm b a := by
  rcases eq_or_ne b a with h | h
  · rw [sepNorm_of_eq h, sepNorm_of_eq h.symm]
  · rw [sepNorm_of_ne h, sepNorm_of_ne (Ne.symm h), norm_sub_rev]

variable {P : ℤ[X]} {R : Finset ℂ}

/-- The block of the confluent discriminant for one exponent `a`, when `x ↦ x^a` is injective
on the roots. -/
theorem one_le_prod_prod_sepNorm_pow (hP : P.Monic)
    (hR : R.val = (P.map (Int.castRingHom ℂ)).roots) {a : ℕ} (h : Set.InjOn (· ^ a) (R : Set ℂ)) :
    1 ≤ ∏ x ∈ R, ∏ y ∈ R, sepNorm (x ^ a) (y ^ a) := by
  refine (one_le_prod_prod_erase_norm_pow_sub_pow hP hR h).trans_eq
    (Finset.prod_congr rfl fun x hx ↦ ?_)
  rw [← Finset.prod_erase (s := R) (a := x) (f := fun y ↦ sepNorm (x ^ a) (y ^ a))
    (sepNorm_of_eq rfl)]
  refine Finset.prod_congr rfl fun y hy ↦ ?_
  obtain ⟨hyx, hy⟩ := Finset.mem_erase.mp hy
  exact (sepNorm_of_ne fun e ↦ hyx (h hy hx e)).symm

/-- The block of the confluent discriminant for two exponents `a, b`, when `x^a = y^b` never
holds on the roots. -/
theorem one_le_prod_prod_sepNorm_pow_pow (hP : P.Monic)
    (hR : R.val = (P.map (Int.castRingHom ℂ)).roots) {a b : ℕ}
    (h : ∀ x ∈ R, ∀ y ∈ R, x ^ a ≠ y ^ b) :
    1 ≤ ∏ x ∈ R, ∏ y ∈ R, sepNorm (x ^ a) (y ^ b) := by
  refine (one_le_prod_prod_norm_pow_sub_pow hP hR h).trans_eq
    (Finset.prod_congr rfl fun x hx ↦ Finset.prod_congr rfl fun y hy ↦ ?_)
  exact (sepNorm_of_ne fun e ↦ h x hx y hy e.symm).symm

/-- The block of the confluent discriminant between the points `x^p` and `y`, for a prime `p`:
Dobrowolski's lemma. -/
theorem pow_card_le_prod_prod_sepNorm (hP : P.Monic)
    (hR : R.val = (P.map (Int.castRingHom ℂ)).roots) {p : ℕ} (hp : p.Prime)
    (h : ∀ x ∈ R, ∀ y ∈ R, x ^ p ≠ y) :
    (p : ℝ) ^ R.card ≤ ∏ x ∈ R, ∏ y ∈ R, sepNorm (x ^ p) y := by
  refine (pow_card_le_prod_prod_norm_pow_sub hP hR hp h).trans_eq
    (Finset.prod_congr rfl fun x hx ↦ Finset.prod_congr rfl fun y hy ↦ ?_)
  exact (sepNorm_of_ne fun e ↦ h x hx y hy e.symm).symm

end Blocks

section CantorStraus

/-- The points of the Cantor–Straus determinant: each `x ∈ R` repeated `k` times (indexed by
`R × Fin k`), and the powers `x^p` for `p ∈ Q` and `x ∈ R` (indexed by `Q × R`). -/
noncomputable def cantorStrausPoints (R : Finset ℂ) (k : ℕ) (Q : Finset ℕ) :
    (R × Fin k) ⊕ (Q × R) → ℂ :=
  Sum.elim (fun c ↦ c.1) (fun c ↦ (c.2 : ℂ) ^ (c.1 : ℕ))

/-- The product over the points `u` with `y u ≠ y c` of `|y c - y u|`, written with
`sepNorm`. -/
theorem prod_filter_ne_eq_prod_sepNorm {ι : Type*} [Fintype ι] (y : ι → ℂ) (c : ι) :
    ∏ u ∈ Finset.univ.filter (fun u ↦ y u ≠ y c), ‖y c - y u‖ = ∏ u, sepNorm (y c) (y u) := by
  rw [Finset.prod_filter]
  rfl

/-- A double product over the elements of a finset, written over its coercion to a type. -/
theorem prod_prod_coe_sort (R : Finset ℂ) (G : ℂ → ℂ → ℝ) :
    ∏ x : R, ∏ y : R, G x y = ∏ x ∈ R, ∏ y ∈ R, G x y := by
  rw [← Finset.prod_coe_sort R (fun x ↦ ∏ y ∈ R, G x y)]
  exact Finset.prod_congr rfl fun x _ ↦ Finset.prod_coe_sort R (G x)

variable {P : ℤ[X]} {R : Finset ℂ} {k : ℕ} {Q : Finset ℕ}

/-- The block bounds for the Cantor–Straus points: the root–root block is at least `1`, each
block pairing roots with `p`-th powers is at least `p^d`, and each power–power block is at
least `1`. -/
theorem blocks_cantorStraus (hP : P.Monic) (hR : R.val = (P.map (Int.castRingHom ℂ)).roots)
    (hpow : ∀ x ∈ R, ∀ y ∈ R, ∀ a b : ℕ, x ^ a = y ^ b → a = b)
    (hinj : ∀ p ∈ Q, Set.InjOn (· ^ p) (R : Set ℂ)) (hQ : ∀ p ∈ Q, p.Prime) :
    1 ≤ ∏ x : R, ∏ y : R, sepNorm x y ∧
      (∀ p : Q, (p : ℝ) ^ R.card ≤ ∏ x : R, ∏ y : R, sepNorm (x ^ (p : ℕ)) y) ∧
      (∀ p : Q, (p : ℝ) ^ R.card ≤ ∏ x : R, ∏ y : R, sepNorm x (y ^ (p : ℕ))) ∧
      ∀ p q : Q, 1 ≤ ∏ x : R, ∏ y : R, sepNorm (x ^ (p : ℕ)) (y ^ (q : ℕ)) := by
  have b1 : 1 ≤ ∏ x : R, ∏ y : R, sepNorm x y := by
    rw [prod_prod_coe_sort R sepNorm]
    simpa using one_le_prod_prod_sepNorm_pow (a := 1) hP hR (by simp)
  have b2 : ∀ p : Q, (p : ℝ) ^ R.card ≤ ∏ x : R, ∏ y : R, sepNorm (x ^ (p : ℕ)) y := by
    intro p
    rw [prod_prod_coe_sort R (fun x y ↦ sepNorm (x ^ (p : ℕ)) y)]
    refine pow_card_le_prod_prod_sepNorm hP hR (hQ p p.2) fun x hx y hy e ↦ ?_
    have := hpow x hx y hy p 1 (by rw [e, pow_one])
    exact (hQ p p.2).one_lt.ne' this
  have b2' : ∀ p : Q, (p : ℝ) ^ R.card ≤ ∏ x : R, ∏ y : R, sepNorm x (y ^ (p : ℕ)) := by
    intro p
    rw [Finset.prod_comm]
    simpa only [sepNorm_comm] using b2 p
  have b3 : ∀ p q : Q, 1 ≤ ∏ x : R, ∏ y : R, sepNorm (x ^ (p : ℕ)) (y ^ (q : ℕ)) := by
    intro p q
    rw [prod_prod_coe_sort R (fun x y ↦ sepNorm (x ^ (p : ℕ)) (y ^ (q : ℕ)))]
    by_cases hpq : (p : ℕ) = q
    · rw [← hpq]
      exact one_le_prod_prod_sepNorm_pow hP hR (hinj p p.2)
    · exact one_le_prod_prod_sepNorm_pow_pow hP hR fun x hx y hy e ↦ hpq (hpow x hx y hy _ _ e)
  exact ⟨b1, b2, b2', b3⟩

/-- **Lower bound.** The confluent discriminant of the Cantor–Straus points is at least
`(∏_{p ∈ Q} p^d)^(2k)`: it is a product of resultants, each a nonzero integer, and the blocks
pairing `x` with `y^p` contribute `p^d` by Dobrowolski's lemma. -/
theorem pow_prod_le_prod_prod_sepNorm (hP : P.Monic)
    (hR : R.val = (P.map (Int.castRingHom ℂ)).roots)
    (hpow : ∀ x ∈ R, ∀ y ∈ R, ∀ a b : ℕ, x ^ a = y ^ b → a = b)
    (hinj : ∀ p ∈ Q, Set.InjOn (· ^ p) (R : Set ℂ)) (hQ : ∀ p ∈ Q, p.Prime) :
    (∏ p : Q, (p : ℝ) ^ R.card) ^ (2 * k) ≤
      ∏ c, ∏ u, sepNorm (cantorStrausPoints R k Q c) (cantorStrausPoints R k Q u) := by
  obtain ⟨b1, b2, b2', b3⟩ := blocks_cantorStraus hP hR hpow hinj hQ
  simp only [Fintype.prod_sum_type, Fintype.prod_prod_type, cantorStrausPoints, Sum.elim_inl,
    Sum.elim_inr, Finset.prod_const, Finset.card_univ, Fintype.card_fin, Finset.prod_mul_distrib,
    Finset.prod_pow]
  set X := (∏ p : Q, (p : ℝ)) ^ R.card
  have hX0 : 0 ≤ X := by positivity
  have hXe : X = ∏ p : Q, (p : ℝ) ^ R.card := (Finset.prod_pow _ _ _).symm
  have hnn : ∀ a b : ℂ, 0 ≤ sepNorm a b := sepNorm_nonneg
  have n2 : ∀ (f : ℂ → ℂ → ℂ) (g : ℂ → ℂ → ℂ), 0 ≤ ∏ x : R, ∏ y : R, sepNorm (f x y) (g x y) :=
    fun f g ↦ Finset.prod_nonneg fun _ _ ↦ Finset.prod_nonneg fun _ _ ↦ sepNorm_nonneg _ _
  have hW : X ≤ ∏ p : Q, ∏ x : R, ∏ y : R, sepNorm (x ^ (p : ℕ)) y := by
    rw [hXe]
    exact Finset.prod_le_prod₀ (fun _ _ ↦ by positivity) fun p _ ↦ b2 p
  have hV : X ≤ ∏ x : R, ∏ p : Q, ∏ y : R, sepNorm x (y ^ (p : ℕ)) := by
    rw [hXe, Finset.prod_comm]
    exact Finset.prod_le_prod₀ (fun _ _ ↦ by positivity) fun p _ ↦ b2' p
  have hZ : 1 ≤ ∏ p : Q, ∏ x : R, ∏ q : Q, ∏ y : R, sepNorm (x ^ (p : ℕ)) (y ^ (q : ℕ)) :=
    Finset.one_le_prod₀ fun p _ ↦ by
      rw [Finset.prod_comm]
      exact Finset.one_le_prod₀ fun q _ ↦ b3 p q
  have hW0 : 0 ≤ ∏ p : Q, ∏ x : R, ∏ y : R, sepNorm (x ^ (p : ℕ)) y :=
    Finset.prod_nonneg fun p _ ↦ n2 (fun x _ ↦ x ^ (p : ℕ)) fun _ y ↦ y
  have hV0 : 0 ≤ ∏ x : R, ∏ p : Q, ∏ y : R, sepNorm x (y ^ (p : ℕ)) :=
    Finset.prod_nonneg fun x _ ↦ Finset.prod_nonneg fun p _ ↦
      Finset.prod_nonneg fun _ _ ↦ sepNorm_nonneg _ _
  have h1 : X ≤ (∏ x : R, ∏ y : R, sepNorm x y) ^ k *
      ∏ p : Q, ∏ x : R, ∏ y : R, sepNorm (x ^ (p : ℕ)) y :=
    hW.trans (le_mul_of_one_le_left hW0 (one_le_pow₀ b1))
  have h2 : X ^ k ≤ (∏ x : R, ∏ p : Q, ∏ y : R, sepNorm x (y ^ (p : ℕ))) ^ k *
      ∏ p : Q, ∏ x : R, ∏ q : Q, ∏ y : R, sepNorm (x ^ (p : ℕ)) (y ^ (q : ℕ)) :=
    (pow_le_pow_left₀ hX0 hV k).trans (le_mul_of_one_le_right (pow_nonneg hV0 k) hZ)
  rw [mul_comm 2 k, pow_mul, sq]
  exact mul_le_mul (pow_le_pow_left₀ hX0 h1 k) h2 (pow_nonneg hX0 k)
    (pow_nonneg (hX0.trans h1) k)

/-- In the Cantor–Straus family, a root `x` occurs exactly `k` times and a power `x^p` exactly
once, so `2 m_c - 1` is at most `2k`, respectively `1`. -/
theorem card_filter_cantorStrausPoints_le
    (hpow : ∀ x ∈ R, ∀ y ∈ R, ∀ a b : ℕ, x ^ a = y ^ b → a = b)
    (hinj : ∀ p ∈ Q, Set.InjOn (· ^ p) (R : Set ℂ)) (hQ : ∀ p ∈ Q, p.Prime)
    (c : (R × Fin k) ⊕ (Q × R)) :
    2 * (Finset.univ.filter fun u ↦
      cantorStrausPoints R k Q u = cantorStrausPoints R k Q c).card - 1 ≤
        Sum.elim (fun _ ↦ 2 * k) (fun _ ↦ 1) c := by
  rcases c with ⟨x, i⟩ | ⟨p, x⟩
  · have hsub : (Finset.univ.filter fun u ↦
        cantorStrausPoints R k Q u = cantorStrausPoints R k Q (Sum.inl (x, i))) ⊆
          Finset.univ.image fun i' ↦ Sum.inl (x, i') := by
      intro u hu
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hu
      rcases u with ⟨x', i'⟩ | ⟨q, x'⟩
      · simp only [cantorStrausPoints, Sum.elim_inl] at hu
        simp [Subtype.ext hu]
      · simp only [cantorStrausPoints, Sum.elim_inl, Sum.elim_inr] at hu
        have := hpow x' x'.2 x x.2 q 1 (by rw [hu, pow_one])
        exact absurd this (hQ q q.2).one_lt.ne'
    have := (Finset.card_le_card hsub).trans Finset.card_image_le
    simp only [Finset.card_univ, Fintype.card_fin] at this
    simp only [Sum.elim_inl]
    omega
  · have hsub : (Finset.univ.filter fun u ↦
        cantorStrausPoints R k Q u = cantorStrausPoints R k Q (Sum.inr (p, x))) ⊆
          {Sum.inr (p, x)} := by
      intro u hu
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hu
      rcases u with ⟨x', i'⟩ | ⟨q, x'⟩
      · simp only [cantorStrausPoints, Sum.elim_inl, Sum.elim_inr] at hu
        have := hpow x' x'.2 x x.2 1 p (by rw [hu, pow_one])
        exact absurd this.symm (hQ p p.2).one_lt.ne'
      · simp only [cantorStrausPoints, Sum.elim_inr] at hu
        have hqp := hpow x' x'.2 x x.2 q p hu
        have hqp' : q = p := Subtype.ext hqp
        subst hqp'
        have := hinj q q.2 x'.2 x.2 hu
        simp [Subtype.ext this]
    have := Finset.card_le_card hsub
    simp only [Finset.card_singleton] at this
    simp only [Sum.elim_inr]
    omega

/-- **Upper bound.** The logarithm of Hadamard's bound for the Cantor–Straus points is at most
`d (2k² + |Q|) log n + 2n (k + ∑_{p ∈ Q} p) ∑_{x ∈ R} log max(1, |x|)`. -/
theorem log_prod_cantorStraus_le (hpow : ∀ x ∈ R, ∀ y ∈ R, ∀ a b : ℕ, x ^ a = y ^ b → a = b)
    (hinj : ∀ p ∈ Q, Set.InjOn (· ^ p) (R : Set ℂ)) (hQ : ∀ p ∈ Q, p.Prime)
    (hn : 0 < Fintype.card ((R × Fin k) ⊕ (Q × R))) :
    Real.log (∏ c, ((Fintype.card ((R × Fin k) ⊕ (Q × R)) : ℝ) ^ (2 * (Finset.univ.filter fun u ↦
      cantorStrausPoints R k Q u = cantorStrausPoints R k Q c).card - 1) *
        max 1 ‖cantorStrausPoints R k Q c‖ ^ (2 * Fintype.card ((R × Fin k) ⊕ (Q × R))))) ≤
      R.card * (2 * k ^ 2 + Q.card) * Real.log (Fintype.card ((R × Fin k) ⊕ (Q × R))) +
        2 * Fintype.card ((R × Fin k) ⊕ (Q × R)) * (k + ∑ p ∈ Q, (p : ℝ)) *
          ∑ x ∈ R, Real.log (max 1 ‖x‖) := by
  set n := Fintype.card ((R × Fin k) ⊕ (Q × R))
  set y := cantorStrausPoints R k Q
  have hN : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hlogN : 0 ≤ Real.log n := Real.log_nonneg hN
  set e : (R × Fin k) ⊕ (Q × R) → ℕ := Sum.elim (fun _ ↦ 2 * k) (fun _ ↦ 1)
  set w : (R × Fin k) ⊕ (Q × R) → ℝ := Sum.elim (fun c ↦ max 1 ‖(c.1 : ℂ)‖)
    (fun c ↦ max 1 ‖(c.2 : ℂ)‖ ^ (c.1 : ℕ))
  have hw : ∀ c, max 1 ‖y c‖ ≤ w c := by
    rintro (⟨x, i⟩ | ⟨p, x⟩)
    · exact le_rfl
    · simp only [y, w, cantorStrausPoints, Sum.elim_inr, norm_pow]
      exact max_le (one_le_pow₀ (le_max_left _ _))
        (pow_le_pow_left₀ (norm_nonneg _) (le_max_right _ _) _)
  rw [Real.log_prod fun c _ ↦ by positivity]
  calc ∑ c, Real.log ((n : ℝ) ^ (2 * (Finset.univ.filter fun u ↦ y u = y c).card - 1) *
        max 1 ‖y c‖ ^ (2 * n))
      ≤ ∑ c, (e c * Real.log n + 2 * n * Real.log (w c)) := by
        refine Finset.sum_le_sum fun c _ ↦ ?_
        rw [Real.log_mul (by positivity) (by positivity), Real.log_pow, Real.log_pow]
        have h1 : ((2 * (Finset.univ.filter fun u ↦ y u = y c).card - 1 : ℕ) : ℝ) ≤ e c := by
          exact_mod_cast card_filter_cantorStrausPoints_le hpow hinj hQ c
        have h2 : Real.log (max 1 ‖y c‖) ≤ Real.log (w c) :=
          Real.log_le_log (by positivity) (hw c)
        push_cast
        nlinarith
    _ = _ := by
        simp only [e, w, Fintype.sum_sum_type, Fintype.sum_prod_type, Sum.elim_inl,
          Sum.elim_inr, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
          nsmul_eq_mul, Finset.sum_add_distrib, Real.log_pow]
        have e1 : ∑ x : R, Real.log (max 1 ‖(x : ℂ)‖) = ∑ x ∈ R, Real.log (max 1 ‖x‖) :=
          Finset.sum_coe_sort R fun x ↦ Real.log (max 1 ‖x‖)
        have e2 : ∑ p : Q, ((p : ℕ) : ℝ) = ∑ p ∈ Q, (p : ℝ) := Finset.sum_coe_sort Q fun p ↦ (p : ℝ)
        have e3 : ∑ p : Q, ∑ x : R, 2 * (n : ℝ) * ((p : ℕ) * Real.log (max 1 ‖(x : ℂ)‖)) =
            2 * n * ((∑ p : Q, ((p : ℕ) : ℝ)) * ∑ x : R, Real.log (max 1 ‖(x : ℂ)‖)) := by
          rw [Finset.sum_mul_sum, Finset.mul_sum]
          refine Finset.sum_congr rfl fun p _ ↦ ?_
          rw [Finset.mul_sum]
        have e4 : ∑ x : R, (k : ℝ) * (2 * n * Real.log (max 1 ‖(x : ℂ)‖)) =
            k * 2 * n * ∑ x : R, Real.log (max 1 ‖(x : ℂ)‖) := by
          rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun x _ ↦ by ring
        rw [e3, e4, e1, e2, Fintype.card_prod, Fintype.card_prod, Fintype.card_coe,
          Fintype.card_coe, Fintype.card_fin]
        push_cast
        ring

/-- **The Cantor–Straus inequality.** Let `P ∈ ℤ[X]` be monic, irreducible, neither `X` nor
cyclotomic, of degree `d`, with `x ↦ xⁿ` injective on its complex roots for `n ≥ 1`. For `k ≥ 1`
and a finite set `Q` of primes, with `n = d (k + |Q|)`,
`2 d k ∑_{p ∈ Q} log p ≤ d (2k² + |Q|) log n + 2 n (k + ∑_{p ∈ Q} p) log M(P)`.
(Brunault–Zudilin, estimates (2.5) and (2.7), p. 22.) -/
theorem cantorStraus_inequality (hm : P.Monic) (hirr : Irreducible P) (hX : P ≠ X)
    (hcyc : ∀ n : ℕ, P ≠ cyclotomic n ℤ)
    (hinj : ∀ x ∈ (P.map (Int.castRingHom ℂ)).roots, ∀ y ∈ (P.map (Int.castRingHom ℂ)).roots,
      ∀ n : ℕ, 0 < n → x ^ n = y ^ n → x = y)
    {k : ℕ} (hk : 1 ≤ k) {Q : Finset ℕ} (hQ : ∀ p ∈ Q, p.Prime) :
    2 * P.natDegree * k * ∑ p ∈ Q, Real.log p ≤
      P.natDegree * (2 * k ^ 2 + Q.card) * Real.log (P.natDegree * (k + Q.card)) +
        2 * (P.natDegree * (k + Q.card)) * (k + ∑ p ∈ Q, (p : ℝ)) *
          Real.log (P.map (Int.castRingHom ℂ)).mahlerMeasure := by
  set s := (P.map (Int.castRingHom ℂ)).roots
  have hnd : s.Nodup := nodup_roots_map_complex hm hirr
  set R := s.toFinset
  have hR : R.val = s := by rw [Multiset.toFinset_val, hnd.dedup]
  have hd : R.card = P.natDegree := by
    rw [Multiset.toFinset_card_of_nodup hnd, ← hm.natDegree_map (Int.castRingHom ℂ)]
    exact (splits_iff_card_roots.mp (IsAlgClosed.splits _))
  have hd1 : 1 ≤ R.card := by
    rw [hd]
    exact Nat.one_le_iff_ne_zero.mpr fun h ↦ hirr.not_isUnit
      (by rw [hm.natDegree_eq_zero.mp h]; exact isUnit_one)
  have hpow : ∀ x ∈ R, ∀ y ∈ R, ∀ a b : ℕ, x ^ a = y ^ b → a = b := fun x hx y hy a b h ↦
    eq_of_pow_eq_pow hm hirr hX hcyc (Multiset.mem_toFinset.mp hx) (Multiset.mem_toFinset.mp hy) h
  have hinjQ : ∀ p ∈ Q, Set.InjOn (· ^ p) (R : Set ℂ) := fun p hp x hx y hy h ↦
    hinj x (Multiset.mem_toFinset.mp hx) y (Multiset.mem_toFinset.mp hy) p (hQ p hp).pos h
  have hcard : Fintype.card ((R × Fin k) ⊕ (Q × R)) = R.card * k + Q.card * R.card := by
    rw [Fintype.card_sum, Fintype.card_prod, Fintype.card_prod, Fintype.card_coe,
      Fintype.card_coe, Fintype.card_fin]
  have hn : 0 < Fintype.card ((R × Fin k) ⊕ (Q × R)) := by
    rw [hcard]
    exact Nat.add_pos_left (Nat.mul_pos hd1 hk) _
  have hA := prod_prod_norm_sub_le (cantorStrausPoints R k Q)
  simp only [prod_filter_ne_eq_prod_sepNorm] at hA
  have hlow := (pow_prod_le_prod_prod_sepNorm (k := k) hm hR hpow hinjQ hQ).trans hA
  have hlowpos : 0 < (∏ p : Q, (p : ℝ) ^ R.card) ^ (2 * k) := by
    have : ∀ p : Q, (0 : ℝ) < p := fun p ↦ by exact_mod_cast (hQ p p.2).pos
    exact pow_pos (Finset.prod_pos fun p _ ↦ pow_pos (this p) _) _
  have hlog := (Real.log_le_log hlowpos hlow).trans
    (log_prod_cantorStraus_le (k := k) hpow hinjQ hQ hn)
  rw [Real.log_pow, Real.log_prod fun p _ ↦ by have := (hQ p p.2).pos; positivity] at hlog
  simp only [Real.log_pow] at hlog
  rw [Finset.sum_coe_sort Q (fun p ↦ (R.card : ℝ) * Real.log p), hcard, hd] at hlog
  have hR' : (P.map (Int.castRingHom ℂ)).roots = R.val := hR.symm
  rw [mahlerMeasure_eq_prod_max hm, hR', ← Finset.prod_eq_multiset_prod,
    Real.log_prod fun x _ ↦ by positivity]
  rw [← Finset.mul_sum] at hlog
  push_cast at hlog ⊢
  have e : (P.natDegree : ℝ) * k + Q.card * P.natDegree = P.natDegree * (k + Q.card) := by ring
  rw [e] at hlog
  linarith

end CantorStraus

end Polynomial

end POLY
