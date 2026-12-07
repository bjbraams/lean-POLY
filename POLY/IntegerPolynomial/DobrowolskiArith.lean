/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import Mathlib.RingTheory.Polynomial.Resultant.Basic
public import Mathlib.Analysis.Complex.Polynomial.Basic
public import Mathlib.FieldTheory.Finite.Basic

/-!
# Integrality lemmas for Dobrowolski's bound

Let `P ∈ ℤ[X]` be monic with complex roots `α₁, …, α_d`. This file collects the arithmetic
facts used in the Cantor–Straus proof of Dobrowolski's bound:

* `POLY.Polynomial.powRootsPoly P a`, the integer polynomial `∏ (X - αᵢ^a)`, constructed as the
  resultant `Res_Y(P(Y), X - Yᵃ)`;
* products `∏ᵢ ∏ⱼ (βᵢ - γⱼ)` over the roots of two monic integer polynomials, and products
  `∏ᵢ G(αᵢ)` for `G ∈ ℤ[X]`, are integers (resultants), hence have absolute value at least `1`
  when nonzero;
* the Frobenius congruence `P(X^p) ≡ P(X)^p (mod p)`, whence `∏ᵢ P(αᵢ^p)` is divisible by `p^d`
  (Dobrowolski's lemma).

## Main results

* `POLY.Polynomial.map_powRootsPoly`: `powRootsPoly P a = ∏ (X - αᵢ^a)` in `ℂ[X]`.
* `POLY.Polynomial.one_le_prod_prod_norm_pow_sub_pow`: `∏ᵢ ∏ⱼ |αᵢ^a - αⱼ^b| ≥ 1` when no factor
  vanishes.
* `POLY.Polynomial.one_le_prod_prod_erase_norm_pow_sub_pow`: `∏_{i ≠ j} |αᵢ^a - αⱼ^a| ≥ 1` when
  `x ↦ x^a` is injective on the roots.
* `POLY.Polynomial.pow_card_le_prod_prod_norm_pow_sub`: `∏ᵢ ∏ⱼ |αᵢ^p - αⱼ| ≥ p^d` for a prime
  `p` when no factor vanishes.

## References

* F. Brunault, W. Zudilin, *Many Variations of Mahler Measures*, Lemma 2.9, p. 21.
* D. C. Cantor, E. G. Straus, *On a conjecture of D. H. Lehmer*, Acta Arith. 42 (1982).
-/

public section

open Polynomial

namespace POLY

namespace Polynomial

/-- The integer polynomial `∏ (X - αᵢ^a)`, the product running over the complex roots `αᵢ` of
`P`, defined as the resultant `Res_Y(P(Y), X - Yᵃ)` over `ℤ[X]`. -/
noncomputable def powRootsPoly (P : ℤ[X]) (a : ℕ) : ℤ[X] :=
  resultant (P.map (C : ℤ →+* ℤ[X])) (C (X : ℤ[X]) - X ^ a) P.natDegree a

/-- For monic `P`, `powRootsPoly P a = ∏ (X - αᵢ^a)` over the complex roots `αᵢ` of `P`. -/
theorem map_powRootsPoly {P : ℤ[X]} (hP : P.Monic) (a : ℕ) :
    (powRootsPoly P a).map (Int.castRingHom ℂ) =
      ((P.map (Int.castRingHom ℂ)).roots.map fun α ↦ X - C (α ^ a)).prod := by
  refine Polynomial.funext fun x ↦ ?_
  set φ : ℤ[X] →+* ℂ := eval₂RingHom (Int.castRingHom ℂ) x
  have hPm : (P.map (C : ℤ →+* ℤ[X])).map φ = P.map (Int.castRingHom ℂ) := by
    rw [Polynomial.map_map]
    congr 1
    ext
    simp [φ]
  have hg : (C (X : ℤ[X]) - X ^ a : ℤ[X][X]).map φ = C x - X ^ a := by simp [φ]
  have hdeg : (P.map (Int.castRingHom ℂ)).natDegree = P.natDegree := hP.natDegree_map _
  have hga : (C x - X ^ a : ℂ[X]).natDegree ≤ a :=
    (natDegree_sub_le _ _).trans (by simp)
  rw [eval_map, ← coe_eval₂RingHom, powRootsPoly, ← resultant_map_map, hPm, hg, ← hdeg,
    resultant_eq_prod_eval _ _ _ hga (IsAlgClosed.splits _), (hP.map _).leadingCoeff, one_pow,
    one_mul, eval_multiset_prod, Multiset.map_map]
  congr 1
  refine Multiset.map_congr rfl fun α _ ↦ ?_
  simp

/-- `powRootsPoly P a` is monic for monic `P`. -/
theorem monic_powRootsPoly {P : ℤ[X]} (hP : P.Monic) (a : ℕ) : (powRootsPoly P a).Monic := by
  refine monic_of_injective (RingHom.injective_int (Int.castRingHom ℂ)) ?_
  rw [map_powRootsPoly hP]
  exact monic_multiset_prod_of_monic _ _ fun _ _ ↦ monic_X_sub_C _

/-- The complex roots of `powRootsPoly P a` are the `a`-th powers of those of `P`. -/
theorem roots_map_powRootsPoly {P : ℤ[X]} (hP : P.Monic) (a : ℕ) :
    ((powRootsPoly P a).map (Int.castRingHom ℂ)).roots =
      (P.map (Int.castRingHom ℂ)).roots.map (· ^ a) := by
  have h : (fun α : ℂ ↦ X - C (α ^ a)) = (fun β ↦ X - C β) ∘ (· ^ a) := rfl
  rw [map_powRootsPoly hP, h, ← Multiset.map_map, roots_multiset_prod_X_sub_C]

/-- For monic `A, B ∈ ℤ[X]`, the product `∏ᵢ ∏ⱼ (βᵢ - γⱼ)` over their complex roots is the
integer `Res(A, B)`. -/
theorem prod_roots_sub_eq_resultant {A B : ℤ[X]} (hA : A.Monic) (hB : B.Monic) :
    ((A.map (Int.castRingHom ℂ)).roots.map fun x ↦
      ((B.map (Int.castRingHom ℂ)).roots.map fun y ↦ x - y).prod).prod =
        ((resultant A B : ℤ) : ℂ) := by
  rw [← Multiset.prod_map_product_eq_prod_prod _ _ fun ij : ℂ × ℂ ↦ ij.1 - ij.2,
    ← resultant_eq_prod_roots_sub _ _ (hA.map _) (hB.map _)
    (IsAlgClosed.splits _) (IsAlgClosed.splits _), hA.natDegree_map, hB.natDegree_map,
    resultant_map_map]
  rfl

/-- For monic `A ∈ ℤ[X]` and any `G ∈ ℤ[X]`, the product `∏ᵢ G(βᵢ)` over the complex roots of
`A` is the integer `Res(A, G)`. -/
theorem prod_roots_eval_eq_resultant {A : ℤ[X]} (hA : A.Monic) (G : ℤ[X]) :
    ((A.map (Int.castRingHom ℂ)).roots.map fun x ↦ (G.map (Int.castRingHom ℂ)).eval x).prod =
      ((resultant A G A.natDegree G.natDegree : ℤ) : ℂ) := by
  have h := resultant_eq_prod_eval (A.map (Int.castRingHom ℂ)) (G.map (Int.castRingHom ℂ))
    G.natDegree natDegree_map_le (IsAlgClosed.splits _)
  rw [(hA.map _).leadingCoeff, one_pow, one_mul, hA.natDegree_map, resultant_map_map] at h
  exact h.symm

/-- A nonzero integer has absolute value at least `1` in `ℂ`. -/
theorem one_le_norm_intCast {z : ℤ} (hz : (z : ℂ) ≠ 0) : 1 ≤ ‖(z : ℂ)‖ := by
  rw [Complex.norm_intCast]
  exact_mod_cast Int.one_le_abs (by exact_mod_cast hz)

/-- **Frobenius congruence.** For a prime `p`, `P(X^p) = P(X)^p + p G(X)` with `G ∈ ℤ[X]`. -/
theorem exists_expand_eq_pow_add (P : ℤ[X]) (p : ℕ) [Fact p.Prime] :
    ∃ G : ℤ[X], expand ℤ p P = P ^ p + C (p : ℤ) * G := by
  have h : (expand ℤ p P - P ^ p).map (Int.castRingHom (ZMod p)) = 0 := by
    rw [Polynomial.map_sub, map_expand, Polynomial.map_pow, ZMod.expand_card, sub_self]
  have hmem : expand ℤ p P - P ^ p ∈ Ideal.span {C (p : ℤ)} := by
    rw [← Set.image_singleton, ← Ideal.map_span, Ideal.mem_map_C_iff]
    intro n
    rw [Ideal.mem_span_singleton, ← ZMod.intCast_zmod_eq_zero_iff_dvd, ← eq_intCast
      (Int.castRingHom (ZMod p)), ← coeff_map, h, coeff_zero]
  obtain ⟨G, hG⟩ := Ideal.mem_span_singleton.mp hmem
  exact ⟨G, by rw [← hG]; ring⟩

/-- If no factor vanishes, `∏_{x ∈ R} ∏_{y ∈ R} |x^a - y^b| ≥ 1`, where `R` is the set of
complex roots of a monic `P ∈ ℤ[X]` with simple roots: the product is `Res(P_a, P_b)`. -/
theorem one_le_prod_prod_norm_pow_sub_pow {P : ℤ[X]} (hP : P.Monic) {R : Finset ℂ}
    (hR : R.val = (P.map (Int.castRingHom ℂ)).roots) {a b : ℕ}
    (h : ∀ x ∈ R, ∀ y ∈ R, x ^ a ≠ y ^ b) :
    1 ≤ ∏ x ∈ R, ∏ y ∈ R, ‖x ^ a - y ^ b‖ := by
  have key : ∏ x ∈ R, ∏ y ∈ R, (x ^ a - y ^ b) =
      ((resultant (powRootsPoly P a) (powRootsPoly P b) : ℤ) : ℂ) := by
    rw [← prod_roots_sub_eq_resultant (monic_powRootsPoly hP a) (monic_powRootsPoly hP b),
      roots_map_powRootsPoly hP, roots_map_powRootsPoly hP, ← hR]
    simp only [Finset.prod_eq_multiset_prod, Multiset.map_map, Function.comp_def]
  have hne : ∏ x ∈ R, ∏ y ∈ R, (x ^ a - y ^ b) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun x hx ↦
      Finset.prod_ne_zero_iff.mpr fun y hy ↦ sub_ne_zero.mpr (h x hx y hy)
  simp_rw [← norm_prod]
  rw [key] at hne ⊢
  exact one_le_norm_intCast hne

/-- If `x ↦ x^a` is injective on the set `R` of complex roots of a monic `P ∈ ℤ[X]` with simple
roots, then `∏_{x ∈ R} ∏_{y ∈ R, y ≠ x} |x^a - y^a| ≥ 1`: the product is `Res(P_a, P_a')`. -/
theorem one_le_prod_prod_erase_norm_pow_sub_pow {P : ℤ[X]} (hP : P.Monic) {R : Finset ℂ}
    (hR : R.val = (P.map (Int.castRingHom ℂ)).roots) {a : ℕ} (h : Set.InjOn (· ^ a) (R : Set ℂ)) :
    1 ≤ ∏ x ∈ R, ∏ y ∈ R.erase x, ‖x ^ a - y ^ a‖ := by
  set B := powRootsPoly P a
  have ht : (B.map (Int.castRingHom ℂ)).roots = R.val.map (· ^ a) := by
    rw [roots_map_powRootsPoly hP, hR]
  have key : ∏ x ∈ R, ∏ y ∈ R.erase x, (x ^ a - y ^ a) =
      ((resultant B (derivative B) B.natDegree (derivative B).natDegree : ℤ) : ℂ) := by
    rw [← prod_roots_eval_eq_resultant (monic_powRootsPoly hP a), ht, Multiset.map_map,
      Finset.prod_eq_multiset_prod]
    congr 1
    refine Multiset.map_congr rfl fun x hx ↦ ?_
    rw [Function.comp_apply, ← Polynomial.derivative_map,
      (IsAlgClosed.splits _).eval_root_derivative ((monic_powRootsPoly hP a).map _)
        (by rw [ht]; exact Multiset.mem_map_of_mem _ hx),
      ht, ← Multiset.map_erase_of_mem _ _ hx, Multiset.map_map, Finset.prod_eq_multiset_prod,
      Finset.erase_val]
    rfl
  have hne : ∏ x ∈ R, ∏ y ∈ R.erase x, (x ^ a - y ^ a) ≠ 0 := by
    refine Finset.prod_ne_zero_iff.mpr fun x hx ↦ Finset.prod_ne_zero_iff.mpr fun y hy ↦ ?_
    obtain ⟨hyx, hy⟩ := Finset.mem_erase.mp hy
    exact sub_ne_zero.mpr fun hxy ↦ hyx (h hy hx hxy.symm)
  simp_rw [← norm_prod]
  rw [key] at hne ⊢
  exact one_le_norm_intCast hne

/-- **Dobrowolski's lemma.** For a prime `p`, if no factor vanishes, then
`∏_{x ∈ R} ∏_{y ∈ R} |x^p - y| ≥ p^d`, where `R` is the set of the `d` complex roots of a monic
`P ∈ ℤ[X]` with simple roots: the product is `∏ P(x^p) = p^d ∏ G(x)` with `G ∈ ℤ[X]`.
(Brunault–Zudilin, Lemma 2.9, p. 21.) -/
theorem pow_card_le_prod_prod_norm_pow_sub {P : ℤ[X]} (hP : P.Monic) {R : Finset ℂ}
    (hR : R.val = (P.map (Int.castRingHom ℂ)).roots) {p : ℕ} (hp : p.Prime)
    (h : ∀ x ∈ R, ∀ y ∈ R, x ^ p ≠ y) :
    (p : ℝ) ^ R.card ≤ ∏ x ∈ R, ∏ y ∈ R, ‖x ^ p - y‖ := by
  have := Fact.mk hp
  obtain ⟨G, hG⟩ := exists_expand_eq_pow_add P p
  have hrow : ∀ x ∈ R, ∏ y ∈ R, (x ^ p - y) = p * (G.map (Int.castRingHom ℂ)).eval x := by
    intro x hx
    have hx' : x ∈ (P.map (Int.castRingHom ℂ)).roots := by rw [← hR]; exact hx
    have h0 : (P.map (Int.castRingHom ℂ)).eval x = 0 := (mem_roots'.mp hx').2
    rw [Finset.prod_eq_multiset_prod, hR,
      ← (IsAlgClosed.splits _).eval_eq_prod_roots_of_monic (hP.map _), ← expand_eval,
      ← map_expand, hG]
    simp [h0, hp.ne_zero]
  have key : ∏ x ∈ R, ∏ y ∈ R, (x ^ p - y) =
      (p : ℂ) ^ R.card * ((resultant P G P.natDegree G.natDegree : ℤ) : ℂ) := by
    rw [Finset.prod_congr rfl hrow, Finset.prod_mul_distrib, Finset.prod_const,
      ← prod_roots_eval_eq_resultant hP, ← hR, Finset.prod_eq_multiset_prod]
  have hne : ∏ x ∈ R, ∏ y ∈ R, (x ^ p - y) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun x hx ↦
      Finset.prod_ne_zero_iff.mpr fun y hy ↦ sub_ne_zero.mpr (h x hx y hy)
  rw [key, mul_ne_zero_iff] at hne
  simp_rw [← norm_prod]
  rw [key, norm_mul, norm_pow, Complex.norm_natCast]
  exact le_mul_of_one_le_right (by positivity) (one_le_norm_intCast hne.2)
