/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import Mathlib.RingTheory.MvPolynomial.Homogeneous
public import Mathlib.RingTheory.MvPolynomial.WeightedHomogeneous
import TauCeti.RingTheory.MvPolynomial.Homogeneous

/-!
# Leading forms of products and substitutions

For a polynomial `p` of total degree at most `a`, the homogeneous component of degree `a` is the
leading form of `p` (or `0`). Leading forms are multiplicative: if `deg p ≤ a` and `deg q ≤ b`,
then the component of degree `a + b` of `p q` is the product of the components of degrees `a`
and `b`. Consequently, if `deg fᵢ ≤ dᵢ` and `gᵢ` is the component of degree `dᵢ` of `fᵢ`, then
for a polynomial `φ` whose monomials have weight at most `k` for the weights `dᵢ`, the
substitution `φ(f)` has total degree at most `k`, and its component of degree `k` is `ψ(g)`,
where `ψ` is the weighted homogeneous component of weight `k` of `φ`.

TauCeti provides the homogeneous components of a product with a form
(`MvPolynomial.IsHomogeneous.homogeneousComponent_mul_right`).

## Main results

* `POLY.MvPolynomial.homogeneousComponent_add_mul`: leading forms are multiplicative.
* `POLY.MvPolynomial.totalDegree_aeval_le_of_weight_le`: the degree of a substitution.
* `POLY.MvPolynomial.homogeneousComponent_aeval_of_weight_le`: the leading form of a
  substitution.
-/

public section

namespace POLY

namespace MvPolynomial

open _root_.MvPolynomial Finset

variable {σ τ R : Type*} [CommSemiring R]

/-- **Leading forms are multiplicative.** If `deg p ≤ a` and `deg q ≤ b`, then the component of
degree `a + b` of `p q` is the product of the components of degrees `a` and `b`. -/
theorem homogeneousComponent_add_mul {p q : MvPolynomial σ R} {a b : ℕ}
    (hp : p.totalDegree ≤ a) (hq : q.totalDegree ≤ b) :
    homogeneousComponent (a + b) (p * q) =
      homogeneousComponent a p * homogeneousComponent b q := by
  conv_lhs => rw [← sum_homogeneousComponent q, Finset.mul_sum, map_sum]
  rw [Finset.sum_eq_single b]
  · rw [(homogeneousComponent_isHomogeneous b q).homogeneousComponent_mul_right]
    simp only [Nat.le_add_left, ↓reduceIte, Nat.add_sub_cancel]
  · intro j hj hjb
    have hj' := Finset.mem_range.1 hj
    rw [(homogeneousComponent_isHomogeneous j q).homogeneousComponent_mul_right]
    split_ifs
    · rw [homogeneousComponent_eq_zero _ p (by omega), zero_mul]
    · rfl
  · intro hb
    rw [homogeneousComponent_eq_zero _ q (by rw [Finset.mem_range] at hb; omega), mul_zero,
      map_zero]

/-- Leading forms of finite products. -/
theorem homogeneousComponent_prod {ι : Type*} (s : Finset ι) (p : ι → MvPolynomial σ R)
    (a : ι → ℕ) (h : ∀ i ∈ s, (p i).totalDegree ≤ a i) :
    homogeneousComponent (∑ i ∈ s, a i) (∏ i ∈ s, p i) =
      ∏ i ∈ s, homogeneousComponent (a i) (p i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    have hs (j : ι) (hj : j ∈ s) : (p j).totalDegree ≤ a j := h j (mem_insert_of_mem hj)
    rw [sum_insert hi, prod_insert hi, prod_insert hi,
      homogeneousComponent_add_mul (h i (mem_insert_self i s))
        ((totalDegree_finsetProd _ _).trans (sum_le_sum hs)), ih hs]

/-- Leading forms of powers. -/
theorem homogeneousComponent_pow {p : MvPolynomial σ R} {a : ℕ} (hp : p.totalDegree ≤ a)
    (k : ℕ) : homogeneousComponent (k * a) (p ^ k) = homogeneousComponent a p ^ k := by
  simpa using homogeneousComponent_prod (range k) (fun _ ↦ p) (fun _ ↦ a) fun _ _ ↦ hp

/-- The total degree of a monomial `∏ᵢ fᵢ ^ αᵢ` is at most its weight `∑ᵢ αᵢ dᵢ` when
`deg fᵢ ≤ dᵢ`. -/
theorem totalDegree_prod_pow_le {f : τ → MvPolynomial σ R} {d : τ → ℕ}
    (hf : ∀ i, (f i).totalDegree ≤ d i) (α : τ →₀ ℕ) :
    (α.prod fun i k ↦ f i ^ k).totalDegree ≤ Finsupp.weight d α := by
  rw [Finsupp.weight_apply, Finsupp.prod, Finsupp.sum]
  refine (totalDegree_finsetProd _ _).trans (sum_le_sum fun i _ ↦ ?_)
  exact (totalDegree_pow _ _).trans (by rw [smul_eq_mul]; exact Nat.mul_le_mul_left _ (hf i))

/-- The leading form of a monomial `∏ᵢ fᵢ ^ αᵢ`, of degree its weight `∑ᵢ αᵢ dᵢ`, is
`∏ᵢ gᵢ ^ αᵢ`, where `gᵢ` is the component of degree `dᵢ ≥ deg fᵢ` of `fᵢ`. -/
theorem homogeneousComponent_prod_pow {f : τ → MvPolynomial σ R} {d : τ → ℕ}
    (hf : ∀ i, (f i).totalDegree ≤ d i) (α : τ →₀ ℕ) :
    homogeneousComponent (Finsupp.weight d α) (α.prod fun i k ↦ f i ^ k) =
      α.prod fun i k ↦ homogeneousComponent (d i) (f i) ^ k := by
  rw [Finsupp.weight_apply, Finsupp.prod, Finsupp.prod, Finsupp.sum]
  simp_rw [smul_eq_mul]
  rw [homogeneousComponent_prod _ _ _ fun i _ ↦ (totalDegree_pow _ _).trans
    (Nat.mul_le_mul_left _ (hf i))]
  exact prod_congr rfl fun i _ ↦ homogeneousComponent_pow (hf i) _

/-- **The degree of a substitution.** If `deg fᵢ ≤ dᵢ` and every monomial of `φ` has weight at
most `k` for the weights `dᵢ`, then `deg φ(f) ≤ k`. -/
theorem totalDegree_aeval_le_of_weight_le {f : τ → MvPolynomial σ R} {d : τ → ℕ}
    (hf : ∀ i, (f i).totalDegree ≤ d i) {φ : MvPolynomial τ R} {k : ℕ}
    (hφ : ∀ α ∈ φ.support, Finsupp.weight d α ≤ k) : (aeval f φ).totalDegree ≤ k := by
  conv_lhs => rw [φ.as_sum, map_sum]
  refine totalDegree_finsetSum_le fun α hα ↦ ?_
  rw [aeval_monomial, algebraMap_eq]
  exact (totalDegree_mul _ _).trans (by
    rw [totalDegree_C, zero_add]; exact (totalDegree_prod_pow_le hf α).trans (hφ α hα))

/-- **The leading form of a substitution.** Let `deg fᵢ ≤ dᵢ` and let `gᵢ` be the component of
degree `dᵢ` of `fᵢ`. If every monomial of `φ` has weight at most `k` for the weights `dᵢ`, then
the component of degree `k` of `φ(f)` is `ψ(g)`, where `ψ` is the weighted homogeneous component
of weight `k` of `φ`. -/
theorem homogeneousComponent_aeval_of_weight_le {f : τ → MvPolynomial σ R} {d : τ → ℕ}
    (hf : ∀ i, (f i).totalDegree ≤ d i) {φ : MvPolynomial τ R} {k : ℕ}
    (hφ : ∀ α ∈ φ.support, Finsupp.weight d α ≤ k) :
    homogeneousComponent k (aeval f φ) =
      aeval (fun i ↦ homogeneousComponent (d i) (f i)) (weightedHomogeneousComponent d k φ) := by
  classical
  conv_lhs => rw [φ.as_sum, map_sum, map_sum]
  rw [weightedHomogeneousComponent_apply, map_sum, sum_filter]
  refine sum_congr rfl fun α hα ↦ ?_
  rw [aeval_monomial, aeval_monomial, algebraMap_eq, homogeneousComponent_C_mul]
  split_ifs with h
  · rw [← h, homogeneousComponent_prod_pow hf]
  · rw [homogeneousComponent_eq_zero _ _ (lt_of_le_of_lt (totalDegree_prod_pow_le hf α)
      (lt_of_le_of_ne (hφ α hα) h)), mul_zero]

end MvPolynomial

end POLY
