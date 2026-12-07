/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import Mathlib.FieldTheory.IsRealClosed.Basic
public import POLY.Positivity.Basic

import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.Algebra.MvPolynomial.Funext
import Mathlib.Algebra.QuadraticDiscriminant
import POLY.Positivity.OneVariable

/-!
# Psd polynomials of degree two and in one variable are sums of squares

Over a real closed field `R`, every psd polynomial of total degree at most two in finitely many
variables is a sum of squares, and every psd polynomial in a single variable is a sum of
squares. These are the base cases `d = 2` and `n ≤ 2` of Hilbert's theorem on psd forms.

For degree two the proof is by induction on the number of variables: writing
`f = a x₀² + b(x) x₀ + c(x)`, the discriminant of the quadratic in `x₀` is nonpositive, so
`a ≥ 0`; if `a = 0` then `b = 0`, and if `a > 0` then `4a f = (2a x₀ + b)² + (4ac - b²)` with
`4ac - b²` psd of degree at most two in fewer variables (completing the square). The
one-variable case is the two-squares theorem `POLY.Polynomial.tfae_nonneg`.

## Main results

* `POLY.MvPolynomial.isSumSq_of_posSemidef_of_totalDegree_le_two`: psd of degree `≤ 2`
  implies sos.
* `POLY.MvPolynomial.isSumSq_of_posSemidef_of_unique`: psd in one variable implies sos.
* `POLY.MvPolynomial.totalDegree_aeval_le`: substituting polynomials of degree at most one does
  not raise the total degree.

## References

* M. Marshall, *Positive Polynomials and Sums of Squares*, Proposition 1.2.1, p. 4, and
  Theorem 1.2.6, pp. 7–8.
* J. Bochnak, M. Coste, M.-F. Roy, *Real Algebraic Geometry*, Theorem 6.3.7, p. 114.
-/

public section

open MvPolynomial

namespace POLY

namespace MvPolynomial

/-- Substituting polynomials of total degree at most one for the variables does not raise the
total degree. -/
theorem totalDegree_aeval_le {σ τ R : Type*} [CommSemiring R] {g : τ → MvPolynomial σ R}
    (hg : ∀ i, (g i).totalDegree ≤ 1) (F : MvPolynomial τ R) :
    (aeval g F).totalDegree ≤ F.totalDegree := by
  conv_lhs => rw [F.as_sum, map_sum]
  refine totalDegree_finsetSum_le fun m hm => ?_
  rw [aeval_monomial, algebraMap_eq]
  refine (totalDegree_mul _ _).trans ?_
  rw [totalDegree_C, zero_add, Finsupp.prod]
  refine (totalDegree_finsetProd _ _).trans <|
    (Finset.sum_le_sum fun i _ => ?_).trans (le_totalDegree hm)
  exact (totalDegree_pow _ _).trans (by simpa using Nat.mul_le_mul_left (m i) (hg i))

section CommRing

variable {R : Type*} [CommRing R]

/-- Evaluating a polynomial-valued evaluation of a multivariate polynomial at `s`. -/
theorem _root_.Polynomial.eval_aeval_mvPolynomial {τ : Type*}
    (g : τ → Polynomial R) (s : R) (H : MvPolynomial τ R) :
    (aeval g H).eval s = eval (fun o => (g o).eval s) H := by
  induction H using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp [hp, hq]
  | mul_X p o hp => simp [hp]

/-- A polynomial of total degree at most two, evaluated at `(y, s)`, is the quadratic
`a(s) y² + b(s) y + c(s)` given by its coefficients in the first variable. -/
theorem eval_cons_eq_of_totalDegree_le_two {m : ℕ} {f : MvPolynomial (Fin (m + 1)) R}
    (hdeg : f.totalDegree ≤ 2) (s : Fin m → R) (y : R) :
    eval (Fin.cons y s : Fin (m + 1) → R) f =
      eval s ((finSuccEquiv R m f).coeff 2) * (y * y) +
        eval s ((finSuccEquiv R m f).coeff 1) * y + eval s ((finSuccEquiv R m f).coeff 0) := by
  have hnat : (Polynomial.map (eval s) (finSuccEquiv R m f)).natDegree < 3 :=
    (Polynomial.natDegree_map_le).trans_lt <| by
      rw [natDegree_finSuccEquiv]; have := degreeOf_le_totalDegree f 0; omega
  rw [eval_eq_eval_mv_eval', Polynomial.eval_eq_sum_range' hnat]
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, Polynomial.coeff_map]
  ring

/-- The coefficient of `x₀ⁱ` in a polynomial of total degree at most `d` has total degree at
most `d - i`. -/
theorem totalDegree_coeff_finSuccEquiv_le {m : ℕ} {f : MvPolynomial (Fin (m + 1)) R} {d : ℕ}
    (hdeg : f.totalDegree ≤ d) (i : ℕ) :
    ((finSuccEquiv R m f).coeff i).totalDegree ≤ d - i := by
  by_cases h : (finSuccEquiv R m f).coeff i = 0
  · rw [h, totalDegree_zero]; exact Nat.zero_le _
  · have := totalDegree_coeff_finSuccEquiv_add_le f i h
    omega

/-- Evaluating `p(x₁, …, xₘ)`, viewed as a polynomial in `x₀, …, xₘ`, at `(y, s)`. -/
theorem eval_rename_succ {m : ℕ} (p : MvPolynomial (Fin m) R) (y : R) (s : Fin m → R) :
    eval (Fin.cons y s : Fin (m + 1) → R) (rename Fin.succ p) = eval s p := by
  rw [eval_rename]
  congr 1

end CommRing

variable {R : Type*} [Field R] [LinearOrder R] [IsStrictOrderedRing R] [IsRealClosed R]

/-- Over a real closed field, a nonnegative constant is a square. -/
theorem isSumSq_C_of_nonneg {σ : Type*} {c : R} (hc : 0 ≤ c) :
    IsSumSq (C c : MvPolynomial σ R) := by
  obtain ⟨r, hr⟩ := IsRealClosed.exists_eq_pow_of_nonneg hc two_ne_zero
  rw [hr, map_pow]
  exact isSumSq_sq _

/-- **Psd polynomials of degree two are sums of squares**, in the variables `x₀, …, xₘ₋₁`
(Marshall, Theorem 1.2.6, pp. 7–8, case `d = 2`). -/
theorem isSumSq_of_posSemidef_of_totalDegree_le_two_fin :
    ∀ {m : ℕ} {f : MvPolynomial (Fin m) R}, f.totalDegree ≤ 2 → PosSemidef f → IsSumSq f
  | 0, f, _, hf => by
    rw [eq_C_of_isEmpty f]
    refine isSumSq_C_of_nonneg ?_
    have := hf.nonneg 0
    rwa [eq_C_of_isEmpty f, eval_C] at this
  | m + 1, f, hdeg, hf => by
    have : Infinite R := Infinite.of_injective _ Nat.cast_injective
    set c : ℕ → MvPolynomial (Fin m) R := fun i => (finSuccEquiv R m f).coeff i with hc
    have hev : ∀ (s : Fin m → R) (y : R), eval (Fin.cons y s : Fin (m + 1) → R) f =
        eval s (c 2) * (y * y) + eval s (c 1) * y + eval s (c 0) :=
      eval_cons_eq_of_totalDegree_le_two hdeg
    have hc2 : c 2 = C ((c 2).coeff 0) := totalDegree_eq_zero_iff_eq_C.1 <| by
      have := totalDegree_coeff_finSuccEquiv_le hdeg 2; simp only [hc]; omega
    set a := (c 2).coeff 0 with ha_def
    have hea (s : Fin m → R) : eval s (c 2) = a := by rw [hc2, eval_C]
    have hdisc (s : Fin m → R) : discrim a (eval s (c 1)) (eval s (c 0)) ≤ 0 :=
      discrim_le_zero fun y => by rw [← hea s, ← hev]; exact hf.nonneg _
    have hpt (x : Fin (m + 1) → R) : x = Fin.cons (x 0) (Fin.tail x) := (Fin.cons_self_tail x).symm
    have hc0 : PosSemidef (c 0) := posSemidef_iff.2 fun s => by
      have := hf.nonneg (Fin.cons 0 s); rw [hev] at this; simpa using this
    have ha : 0 ≤ a := by
      by_contra! ha
      have h1 := hdisc 0
      have h2 := hc0.nonneg 0
      have h3 := hf.nonneg (Fin.cons 1 0); rw [hev, hea] at h3
      rw [discrim] at h1
      have h4 : a * eval 0 (c 0) ≤ 0 := mul_nonpos_of_nonpos_of_nonneg ha.le h2
      have hb : eval 0 (c 1) = 0 := by nlinarith [sq_nonneg (eval 0 (c 1))]
      have h5 : eval 0 (c 0) ≤ 0 := by nlinarith
      linarith
    have hd0 : (c 0).totalDegree ≤ 2 := totalDegree_coeff_finSuccEquiv_le hdeg 0
    have hd1 : (c 1).totalDegree ≤ 1 := totalDegree_coeff_finSuccEquiv_le hdeg 1
    rcases ha.eq_or_lt with ha0 | hapos
    · -- `a = 0`: the linear coefficient vanishes and `f` does not involve `x₀`
      have h1 (s : Fin m → R) : eval s (c 1) = 0 := by
        have := hdisc s; rw [discrim, ← ha0] at this; nlinarith [sq_nonneg (eval s (c 1))]
      have hfeq : f = rename Fin.succ (c 0) := MvPolynomial.funext fun x => by
        rw [hpt x, hev, eval_rename_succ, hea, h1, ← ha0]; ring
      rw [hfeq]
      exact POLY.IsSumSq.map (rename Fin.succ).toRingHom
        (isSumSq_of_posSemidef_of_totalDegree_le_two_fin hd0 hc0)
    · -- `a > 0`: complete the square
      set q := C (4 * a) * c 0 - c 1 ^ 2 with hq
      have hqd : q.totalDegree ≤ 2 := by
        refine (totalDegree_sub _ _).trans (max_le ?_ ?_)
        · exact (totalDegree_mul _ _).trans (by rw [totalDegree_C]; omega)
        · exact (totalDegree_pow _ _).trans (by omega)
      have hqp : PosSemidef q := posSemidef_iff.2 fun s => by
        have := hdisc s
        rw [discrim] at this
        simp only [hq, map_sub, map_mul, eval_C, map_pow]
        linarith
      obtain ⟨r, hr⟩ := IsRealClosed.exists_eq_pow_of_nonneg (inv_nonneg.2 (by positivity :
        (0 : R) ≤ 4 * a)) two_ne_zero
      have hfeq : f = C r ^ 2 * ((C (2 * a) * X 0 + rename Fin.succ (c 1)) ^ 2 +
          rename Fin.succ q) := MvPolynomial.funext fun x => by
        rw [hpt x, hev, hea]
        simp only [map_mul, map_pow, map_add, eval_C, eval_X, Fin.cons_zero, eval_rename_succ,
          hq, map_sub]
        rw [← hr]
        field_simp
        ring
      rw [hfeq]
      exact (isSumSq_sq _).mul ((isSumSq_sq _).add
        (POLY.IsSumSq.map (rename Fin.succ).toRingHom
          (isSumSq_of_posSemidef_of_totalDegree_le_two_fin hqd hqp)))

/-- **Psd polynomials of degree two are sums of squares.** Over a real closed field, a psd
polynomial of total degree at most two in finitely many variables is a sum of squares (Marshall,
Theorem 1.2.6, pp. 7–8, case `d = 2`). -/
theorem isSumSq_of_posSemidef_of_totalDegree_le_two {σ : Type*} [Finite σ]
    {f : MvPolynomial σ R} (hdeg : f.totalDegree ≤ 2) (hf : PosSemidef f) : IsSumSq f := by
  obtain ⟨m, ⟨e⟩⟩ := Finite.exists_equiv_fin σ
  have h := isSumSq_of_posSemidef_of_totalDegree_le_two_fin ((totalDegree_rename_le e f).trans hdeg)
    (posSemidef_iff.2 fun a => by rw [eval_rename]; exact hf.nonneg _)
  have hf' : f = rename e.symm (rename e f) := by
    rw [rename_rename, e.symm_comp_self, rename_id_apply]
  rw [hf']
  exact POLY.IsSumSq.map (rename e.symm).toRingHom h

/-- **Psd polynomials in one variable are sums of squares.** Over a real closed field, a psd
polynomial in a single variable is a sum of (two) squares (Marshall, Proposition 1.2.1, p. 4). -/
theorem isSumSq_of_posSemidef_of_unique {σ : Type*} [Unique σ] {f : MvPolynomial σ R}
    (hf : PosSemidef f) : IsSumSq f := by
  set p : Polynomial R := aeval (fun _ => Polynomial.X) f with hp
  have hpf : Polynomial.aeval (X default : MvPolynomial σ R) p = f := by
    have : (Polynomial.aeval (X default : MvPolynomial σ R)).comp
        (aeval fun _ => Polynomial.X) = AlgHom.id R _ :=
      MvPolynomial.algHom_ext fun i => by rw [Unique.eq_default i]; simp
    exact AlgHom.congr_fun this f
  obtain ⟨g, h, hgh⟩ := ((Polynomial.tfae_nonneg p).out 1 3).1 fun s => by
    rw [hp, Polynomial.eval_aeval_mvPolynomial]
    simpa using hf.nonneg _
  rw [← hpf, hgh, map_add, map_pow, map_pow]
  exact (isSumSq_sq _).add (isSumSq_sq _)

end MvPolynomial

end POLY
