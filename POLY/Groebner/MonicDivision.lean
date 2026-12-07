/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import Mathlib.Data.Finsupp.MonomialOrder.DegLex
public import Mathlib.LinearAlgebra.Matrix.Adjugate
public import Mathlib.RingTheory.MvPolynomial.MonomialOrder
import Mathlib.Algebra.MvPolynomial.NoZeroDivisors
import Mathlib.RingTheory.MvPolynomial.Groebner

/-!
# Division by a polynomial that is monic in `x₀` with respect to total degree

Let `Δ ∈ K[x₀, …, xₙ]` have total degree `e` and suppose that the coefficient of `x₀ ^ e` in `Δ`
is nonzero. Then the leading monomial of `Δ` for the degree-lexicographic order is `x₀ ^ e`, and
division with remainder by `Δ` does not raise the total degree: every `f` is `g Δ + r` with
`deg g ≤ deg f - e`, `deg r ≤ deg f`, and `r` of degree less than `e` in `x₀`. The remainder is
unique in the sense that a multiple of `Δ` of degree less than `e` in `x₀` vanishes. This is the
division step of Hermann's method for linear systems over polynomial rings.

The degree in `x₀` is read off through `MvPolynomial.finSuccEquiv`, which identifies
`K[x₀, …, xₙ]` with `K[x₁, …, xₙ][x₀]`.

The file also records the total degree bounds for determinants and adjugates of matrices of
polynomials.

## Main results

* `POLY.MvPolynomial.exists_eq_mul_add_of_coeff_single_ne_zero`: division with degree bounds.
* `POLY.MvPolynomial.eq_zero_of_coeff_finSuccEquiv_mul`: uniqueness of the remainder.
* `POLY.MvPolynomial.totalDegree_det_le`, `POLY.MvPolynomial.totalDegree_adjugate_le`.
-/

public section

namespace POLY

open _root_.MvPolynomial Finsupp
open scoped MonomialOrder

namespace MvPolynomial

variable {K : Type*} [Field K] {n : ℕ}

/-- If the coefficient of `x₀ ^ e` in `Δ` is nonzero, where `e` is the total degree of `Δ`, then
`x₀ ^ e` is the degree-lexicographic leading monomial of `Δ`. -/
theorem degLex_degree_eq_single {Δ : MvPolynomial (Fin (n + 1)) K}
    (hΔ : Δ.coeff (single 0 Δ.totalDegree) ≠ 0) :
    MonomialOrder.degLex.degree Δ = single 0 Δ.totalDegree := by
  set e := Δ.totalDegree
  set D := MonomialOrder.degLex.degree Δ
  have h1 : single 0 e ≼[MonomialOrder.degLex] D :=
    MonomialOrder.degLex.le_degree (MvPolynomial.mem_support_iff.mpr hΔ)
  have h2 : D.degree = e := degree_degLexDegree
  by_contra hne
  have hlt : D 0 < e := by
    have hsum : D 0 + ∑ i : Fin n, D i.succ = e := by
      rw [← h2, degree_eq_sum, Fin.sum_univ_succ]
    refine lt_of_le_of_ne (by omega) fun h0 ↦ hne ?_
    have hz : ∀ i : Fin n, D i.succ = 0 := fun i ↦ by
      have := Finset.single_le_sum (f := fun i : Fin n ↦ D i.succ) (fun _ _ ↦ Nat.zero_le _)
        (Finset.mem_univ i)
      omega
    ext i
    refine Fin.cases ?_ (fun i ↦ ?_) i
    · simp [h0]
    · simp [hz i]
  refine absurd h1 (not_le.mpr ?_)
  rw [MonomialOrder.degLex_lt_iff, DegLex.lt_iff]
  refine Or.inr ⟨by simp [h2], ?_⟩
  rw [Finsupp.Lex.lt_iff]
  exact ⟨0, fun j hj ↦ absurd hj (Fin.not_lt_zero j), by simpa using hlt⟩

/-- **Division with total degree bounds.** If the coefficient of `x₀ ^ e` in `Δ` is nonzero,
where `e = deg Δ`, then every `f` is `g Δ + r` with `deg g ≤ deg f - e`, `deg r ≤ deg f`, and every
monomial of `r` of degree less than `e` in `x₀`. -/
theorem exists_eq_mul_add_of_coeff_single_ne_zero {Δ : MvPolynomial (Fin (n + 1)) K}
    (hΔ : Δ.coeff (single 0 Δ.totalDegree) ≠ 0) (f : MvPolynomial (Fin (n + 1)) K) :
    ∃ g r : MvPolynomial (Fin (n + 1)) K, f = g * Δ + r ∧
      g.totalDegree ≤ f.totalDegree - Δ.totalDegree ∧ r.totalDegree ≤ f.totalDegree ∧
      ∀ c ∈ r.support, c 0 < Δ.totalDegree := by
  have hΔ0 : Δ ≠ 0 := by rintro rfl; simp at hΔ
  have hunit : IsUnit (MonomialOrder.degLex.leadingCoeff Δ) :=
    isUnit_iff_ne_zero.mpr (MonomialOrder.leadingCoeff_ne_zero_iff.mpr hΔ0)
  obtain ⟨g, r, hfgr, hdeg, hr⟩ := MonomialOrder.degLex.div_single hunit f
  have hgΔ : (g * Δ).totalDegree ≤ f.totalDegree := by
    rw [mul_comm]; exact degLex_totalDegree_monotone hdeg
  refine ⟨g, r, hfgr, ?_, ?_, fun c hc ↦ ?_⟩
  · rcases eq_or_ne g 0 with rfl | hg
    · simp
    · rw [totalDegree_mul_of_isDomain hg hΔ0] at hgΔ
      omega
  · have : r = f - g * Δ := by rw [hfgr]; ring
    rw [this]
    exact (totalDegree_sub _ _).trans (max_le le_rfl hgΔ)
  · have := hr c hc
    rw [degLex_degree_eq_single hΔ, Finsupp.single_le_iff] at this
    omega

/-- The coefficients of `x₀ ^ t` with `t ≥ e` of a polynomial vanish if and only if all its
monomials have degree less than `e` in `x₀`. -/
theorem coeff_finSuccEquiv_eq_zero_iff {R : Type*} [CommSemiring R]
    (p : MvPolynomial (Fin (n + 1)) R) (e : ℕ) :
    (∀ t, e ≤ t → (finSuccEquiv R n p).coeff t = 0) ↔ ∀ c ∈ p.support, c 0 < e := by
  constructor
  · intro h c hc
    by_contra hce
    have := congrArg (fun q ↦ q.coeff c.tail) (h (c 0) (not_lt.mp hce))
    simp only [finSuccEquiv_coeff_coeff, cons_tail, AddMonoidAlgebra.coeff_zero] at this
    exact (MvPolynomial.mem_support_iff.mp hc) this
  · intro h t ht
    ext m
    rw [finSuccEquiv_coeff_coeff, AddMonoidAlgebra.coeff_zero]
    by_contra hm
    have := h _ (MvPolynomial.mem_support_iff.mpr hm)
    rw [cons_zero] at this
    omega

/-- **Uniqueness of the remainder.** If the coefficient of `x₀ ^ e` in `Δ` is nonzero, where
`e = deg Δ`, and the product `h Δ` has degree less than `e` in `x₀`, then `h = 0`. -/
theorem eq_zero_of_coeff_finSuccEquiv_mul {Δ h : MvPolynomial (Fin (n + 1)) K}
    (hΔ : Δ.coeff (single 0 Δ.totalDegree) ≠ 0)
    (hlow : ∀ t, Δ.totalDegree ≤ t → (finSuccEquiv K n (h * Δ)).coeff t = 0) : h = 0 := by
  have hΔ0 : Δ ≠ 0 := by rintro rfl; simp at hΔ
  by_contra hh
  rw [coeff_finSuccEquiv_eq_zero_iff] at hlow
  have hmem := (MonomialOrder.degLex.degree_mem_support_iff (h * Δ)).mpr (mul_ne_zero hh hΔ0)
  have := hlow _ hmem
  rw [MonomialOrder.degree_mul hh hΔ0, degLex_degree_eq_single hΔ] at this
  simp at this

/-- A polynomial over `R` whose coefficients vanish from degree `e` on is the sum of its first
`e` terms. -/
theorem _root_.POLY.Polynomial.eq_sum_fin_of_coeff_eq_zero {R : Type*} [Semiring R]
    {P : Polynomial R} {e : ℕ} (hP : ∀ t, e ≤ t → P.coeff t = 0) :
    P = ∑ s : Fin e, Polynomial.C (P.coeff s) * Polynomial.X ^ (s : ℕ) := by
  ext t
  simp only [Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul_X_pow]
  rcases lt_or_ge t e with ht | ht
  · rw [Finset.sum_eq_single ⟨t, ht⟩ (fun s _ hs ↦ ite_eq_right fun h ↦ hs (Fin.ext h.symm))
      (by simp)]
    simp
  · rw [hP t ht, Finset.sum_eq_zero fun s _ ↦ ite_eq_right (by omega)]

/-- The total degree of a determinant of an `r × r` matrix of polynomials of total degree at most
`d` is at most `r * d`. -/
theorem totalDegree_det_le {R σ ι : Type*} [CommRing R] [Fintype ι] [DecidableEq ι]
    (M : Matrix ι ι (MvPolynomial σ R)) {d : ℕ} (hM : ∀ i j, (M i j).totalDegree ≤ d) :
    M.det.totalDegree ≤ Fintype.card ι * d := by
  rw [Matrix.det_apply']
  refine totalDegree_finsetSum_le fun σ' _ ↦ (totalDegree_mul _ _).trans ?_
  have h1 : ((Equiv.Perm.sign σ' : ℤ) : MvPolynomial σ R).totalDegree = 0 := by
    rw [← map_intCast (C : R →+* MvPolynomial σ R)]; exact totalDegree_C _
  rw [h1, zero_add]
  refine (totalDegree_finsetProd _ _).trans ?_
  calc ∑ i, (M (σ' i) i).totalDegree ≤ ∑ _i : ι, d := Finset.sum_le_sum fun i _ ↦ hM _ _
    _ = Fintype.card ι * d := by simp

/-- The entries of the adjugate of an `r × r` matrix of polynomials of total degree at most `d`
have total degree at most `r * d`. -/
theorem totalDegree_adjugate_le {R σ ι : Type*} [CommRing R] [Fintype ι] [DecidableEq ι]
    (M : Matrix ι ι (MvPolynomial σ R)) {d : ℕ} (hM : ∀ i j, (M i j).totalDegree ≤ d) (i j : ι) :
    (M.adjugate i j).totalDegree ≤ Fintype.card ι * d := by
  rw [Matrix.adjugate_apply]
  refine totalDegree_det_le _ fun k l ↦ ?_
  rcases eq_or_ne k j with rfl | hk
  · rw [Matrix.updateRow_self, Pi.single_apply]
    split_ifs
    · simp
    · simp
  · rw [Matrix.updateRow_ne hk]; exact hM k l

end MvPolynomial

end POLY
