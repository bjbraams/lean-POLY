/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import Mathlib.RingTheory.AlgebraicIndependent.Defs
public import POLY.Symmetric.PermSum
public import POLY.Symmetric.VarSeq
public import TauCeti.RingTheory.MvPolynomial.Symmetric.PowerSum.NewtonPolynomial

import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
import Mathlib.Data.Nat.Factorial.BigOperators
import Mathlib.RingTheory.MvPolynomial.Symmetric.NewtonIdentities
import Mathlib.RingTheory.MvPolynomial.Tower
import Mathlib.RingTheory.Polynomial.Vieta
import TauCeti.RingTheory.MvPolynomial.Symmetric.NewtonIdentities
import Mathlib.Tactic.LinearCombination
import Mathlib.Algebra.MvPolynomial.CommRing

/-!
# Power sums

This file states the results of synopsis item 6.4 on the power sums `pₖ = ∑ᵢ xᵢᵏ`:

* (a) if `n!` is invertible in the commutative ring `R`, the symmetric polynomials in `n`
  variables form the polynomial algebra `R[p₁, …, pₙ]`, with `p₁, …, pₙ` algebraically
  independent; over `ℤ` this fails, since `e₂ = ½ (p₁² - p₂)` is not in `ℤ[p₁, p₂]` for `n = 2`;
* (b) over a `ℚ`-algebra, `e_k = ∑_{|λ| = k} ε_λ z_λ⁻¹ p_λ` and `h_k = ∑_{|λ| = k} z_λ⁻¹ p_λ`,
  where `z_λ = ∏ᵢ i^{mᵢ} mᵢ!` with `mᵢ` the number of parts of `λ` equal to `i`, and
  `ε_λ = (-1)^{k - ℓ(λ)}`;
* (c) Waring's formula: over any `R`, for `k ≥ 1`,
  `p_k = ∑ (-1)^{k - |r|} k (|r| - 1)! / (r₁! ⋯ rₙ!) e₁^{r₁} ⋯ eₙ^{rₙ}`, summed over
  `r ∈ ℕⁿ` with `r₁ + 2r₂ + ⋯ + n rₙ = k`, where `|r| = r₁ + ⋯ + rₙ`; the coefficients are
  integers;
* (d) over an integral domain in which `n! ≠ 0`, two `n`-tuples with the same power sums
  `p₁, …, pₙ` are permutations of each other.

Waring's formula is stated as the coefficient formula for TauCeti's Newton polynomial
`TauCeti.newtonMvPolynomial R n k`, the unique polynomial `sₖ` with `sₖ(e₁, …, eₙ) = pₖ`
(`TauCeti.aeval_esymm_newtonMvPolynomial`); the variable `j : Fin n` of `sₖ` stands for
`e_{j+1}`, and `r : Fin n →₀ ℕ` is the exponent vector `(r₁, …, rₙ)`. Generation by
`p₁, …, pₙ` over `ℚ`-algebras is TauCeti's `TauCeti.adjoin_psum_Icc_eq_symmetricSubalgebra`.

## Main definitions

* `POLY.MvPolynomial.psumAlgHom σ R n`: the homomorphism `R[y₁, …, yₙ] → R[x]^{S_N}`,
  `y_{i+1} ↦ p_{i+1}`.
* `POLY.Nat.Partition.zFactor μ`: Macdonald's `z_λ = ∏ᵢ i^{mᵢ} mᵢ!`.
* `POLY.MvPolynomial.waringCoeff k r`: the integer coefficient of Waring's formula.
* `POLY.MvPolynomial.esymmOfPsum n R k`: `e_k` written through `p₁, …, pₙ` by Newton's
  identities, when `k!` is invertible; item (a) follows by comparing with `esymmAlgHom`.

## Main results

* `POLY.MvPolynomial.psumAlgHom_injective`, `POLY.MvPolynomial.psumAlgHom_surjective`,
  `POLY.MvPolynomial.algebraicIndependent_psum`: item (a).
* `POLY.MvPolynomial.esymm_two_notMem_adjoin_psum`: the counterexample over `ℤ`.
* `POLY.MvPolynomial.esymm_eq_sum_psumPart`, `POLY.MvPolynomial.hsymm_eq_sum_psumPart`:
  item (b).
* `POLY.MvPolynomial.coeff_newtonMvPolynomial`, `POLY.MvPolynomial.prod_factorial_dvd`: item (c),
  from `POLY.MvPolynomial.newtonMvPolynomial_succ` (Newton's identities written for the Newton
  polynomials) and the recursion `POLY.MvPolynomial.waringCoeff_succ`, first over `ℤ`
  (`POLY.MvPolynomial.coeff_newtonMvPolynomial_int`) and then along `ℤ → R` by
  `TauCeti.map_newtonMvPolynomial`.
* `POLY.exists_perm_of_sum_pow_eq`: item (d).

The proofs use TauCeti's `Multiset.mul_esymm_eq_sum` (Newton's identities for a multiset), used
in item (d), and TauCeti's `TauCeti.eq_newtonMvPolynomial_iff` and
`TauCeti.map_newtonMvPolynomial`, used in item (c). Item (b) is obtained in
`POLY.Symmetric.PermSum` by averaging the power-sum products over the symmetric group, from
TauCeti's `TauCeti.sum_card_smul_psumPart_partition`,
`TauCeti.psumPart_partition_eq_sum_prod_X` and the class sizes
`TauCeti.card_partition_parts_div_zPart_fin`.

## References

* I. G. Macdonald, *Symmetric Functions and Hall Polynomials*, 2nd ed., Oxford (1995), Ch. I,
  (2.12), p. 24, (2.14) and (2.14′), pp. 24–25, and (2.10′), p. 23.
* N. Bourbaki, *Algebra II, Chapters 4–7*, Springer (1990), Ch. IV, §6, no. 4, Proposition 3(a),
  p. A.IV.71, and the Corollary, p. A.IV.72.
* D. A. Cox, J. Little, D. O'Shea, *Ideals, Varieties, and Algorithms*, 4th ed., Springer
  (2015), §7.1, Theorem 8, p. 352.
-/

public section

namespace POLY

namespace Nat.Partition

/-- Macdonald's **`z_λ`** of a partition `λ`: the product `∏ᵢ i^{mᵢ} mᵢ!` over the distinct
parts `i` of `λ`, where `mᵢ` is the number of parts equal to `i`. It is the order of the
centralizer of a permutation of cycle type `λ`. -/
def zFactor {k : ℕ} (μ : _root_.Nat.Partition k) : ℕ :=
  ∏ i ∈ μ.parts.toFinset, i ^ μ.parts.count i * (μ.parts.count i).factorial

/-- `z_λ = ∏ᵢ i^{mᵢ} mᵢ!` over the distinct parts `i` of `λ`. -/
theorem zFactor_def {k : ℕ} (μ : _root_.Nat.Partition k) :
    zFactor μ = ∏ i ∈ μ.parts.toFinset, i ^ μ.parts.count i * (μ.parts.count i).factorial :=
  (rfl)

/-- `z_λ` is positive. -/
theorem zFactor_pos {k : ℕ} (μ : _root_.Nat.Partition k) : 0 < zFactor μ := by
  refine Finset.prod_pos fun i hi ↦ ?_
  have := μ.parts_pos (Multiset.mem_toFinset.mp hi)
  positivity

/-- `z_λ` is TauCeti's `TauCeti.zPart`. -/
theorem zFactor_eq_zPart {k : ℕ} (μ : _root_.Nat.Partition k) : zFactor μ = TauCeti.zPart μ := by
  simp [zFactor_def, TauCeti.zPart_def]

end Nat.Partition

namespace MvPolynomial

open _root_.MvPolynomial

section PsumAlgHom

variable (σ R : Type*) [Fintype σ] [CommSemiring R] (n : ℕ)

/-- The `R`-algebra homomorphism from `R[y₁, …, yₙ]` (variables indexed by `Fin n`) to the
symmetric polynomials in the variables `σ`, sending the variable `i` to the power sum
`p_{i+1}`. -/
noncomputable def psumAlgHom : MvPolynomial (Fin n) R →ₐ[R] symmetricSubalgebra σ R :=
  aeval fun i ↦ ⟨psum σ R (i + 1), psum_isSymmetric σ R _⟩

variable {σ R n}

/-- The underlying polynomial of `psumAlgHom σ R n q` is `q(p₁, …, pₙ)`. -/
theorem psumAlgHom_apply (q : MvPolynomial (Fin n) R) :
    (psumAlgHom σ R n q : MvPolynomial σ R) = aeval (fun i : Fin n ↦ psum σ R (i + 1)) q :=
  (Subalgebra.mvPolynomial_aeval_coe _ _ _).symm

/-- `psumAlgHom σ R n` sends the variable `i` to `p_{i+1}`. -/
@[simp]
theorem psumAlgHom_X (i : Fin n) :
    (psumAlgHom σ R n (X i) : MvPolynomial σ R) = psum σ R (i + 1) := by
  simp [psumAlgHom_apply]

end PsumAlgHom

variable {σ R : Type*} [Fintype σ]

section Newton

/-- A sum over the pairs `(i, j)` with `i + j = m` and `i < m` is the sum over `i < m` of the
term at `(i, m - i)`. -/
theorem sum_antidiagonal_filter_fst_lt {M : Type*} [AddCommMonoid M] (m : ℕ)
    (g : ℕ × ℕ → M) :
    ∑ a ∈ Finset.antidiagonal m with a.1 < m, g a = ∑ i ∈ Finset.range m, g (i, m - i) := by
  rw [Finset.sum_filter, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk, Finset.sum_range_succ]
  simp only [lt_irrefl, ite_false, add_zero]
  exact Finset.sum_congr rfl fun i hi ↦ by simp [Finset.mem_range.mp hi]

/-- If `(m : R)` is a unit, then `m (m⁻¹ • q) = q` in every `R`-algebra. -/
theorem natCast_mul_inverse_smul {A : Type*} [CommRing R] [Ring A] [Algebra R A] {m : ℕ}
    (hm : IsUnit (m : R)) (q : A) : (m : A) * (Ring.inverse (m : R) • q) = q := by
  rw [← map_natCast (algebraMap R A) m, ← Algebra.smul_def, smul_smul, Ring.mul_inverse_cancel _ hm,
    one_smul]

/-- **Uniqueness for Newton's recursion**: two sequences with the same initial term that satisfy
`(k + 1) x_{k+1} = (-1)^k ∑_{i=0}^{k} (-1)^i xᵢ u_{k+1-i}` for `k < N`, where each `k + 1` is
left regular, agree up to `N`. -/
theorem eq_of_newton_recursion {A : Type*} [CommRing A] {N : ℕ} {u x x' : ℕ → A}
    (hreg : ∀ k < N, IsLeftRegular ((k + 1 : ℕ) : A)) (h0 : x 0 = x' 0)
    (hx : ∀ k < N, ((k + 1 : ℕ) : A) * x (k + 1) =
      (-1) ^ k * ∑ i ∈ Finset.range (k + 1), (-1) ^ i * x i * u (k + 1 - i))
    (hx' : ∀ k < N, ((k + 1 : ℕ) : A) * x' (k + 1) =
      (-1) ^ k * ∑ i ∈ Finset.range (k + 1), (-1) ^ i * x' i * u (k + 1 - i))
    {k : ℕ} (hk : k ≤ N) : x k = x' k := by
  induction k using Nat.strong_induction_on with
  | _ k ih =>
  rcases k with _ | k
  · exact h0
  refine (hreg k hk).eq_iff.mp ?_
  rw [hx k hk, hx' k hk]
  refine congrArg _ (Finset.sum_congr rfl fun i hi ↦ ?_)
  rw [Finset.mem_range] at hi
  rw [ih i (by omega) (by omega)]

/-- **Newton's identities** in the form
`(k + 1) e_{k+1} = (-1)^k ∑_{i=0}^{k} (-1)^i eᵢ p_{k+1-i}`. -/
theorem natCast_mul_esymm_succ [CommRing R] (k : ℕ) :
    ((k + 1 : ℕ) : MvPolynomial σ R) * esymm σ R (k + 1) =
      (-1) ^ k * ∑ i ∈ Finset.range (k + 1), (-1) ^ i * esymm σ R i * psum σ R (k + 1 - i) := by
  rw [mul_esymm_eq_sum, sum_antidiagonal_filter_fst_lt]
  ring

/-- The elementary symmetric polynomials written through the power sums, as elements of
`R[y₁, …, yₙ]` with `yᵣ` standing for `pᵣ`: `E₀ = 1` and
`E_{k+1} = (k + 1)⁻¹ (-1)^k ∑_{i=0}^{k} (-1)^i Eᵢ y_{k+1-i}` (Newton's identities solved for
`e_{k+1}`), with `yᵣ = 0` for `r > n`. The inverse is `Ring.inverse`, so the recursion is
meaningful when `k + 1` is invertible in `R`. -/
noncomputable def esymmOfPsum (n : ℕ) (R : Type*) [CommRing R] : ℕ → MvPolynomial (Fin n) R
  | 0 => 1
  | k + 1 => Ring.inverse ((k + 1 : ℕ) : R) • ((-1) ^ k *
      ∑ i : Fin (k + 1), (-1) ^ (i : ℕ) * esymmOfPsum n R i * varSeq n R (k + 1 - i))
decreasing_by exact i.isLt

variable {n : ℕ}

/-- `E₀ = 1`. -/
@[simp]
theorem esymmOfPsum_zero [CommRing R] : esymmOfPsum n R 0 = 1 := by
  rw [esymmOfPsum]

/-- The recursion defining `POLY.MvPolynomial.esymmOfPsum`, multiplied by `k + 1`. -/
theorem natCast_mul_esymmOfPsum_succ [CommRing R] {k : ℕ} (hk : IsUnit ((k + 1 : ℕ) : R)) :
    ((k + 1 : ℕ) : MvPolynomial (Fin n) R) * esymmOfPsum n R (k + 1) =
      (-1) ^ k * ∑ i ∈ Finset.range (k + 1), (-1) ^ i * esymmOfPsum n R i *
        varSeq n R (k + 1 - i) := by
  rw [esymmOfPsum, natCast_mul_inverse_smul hk,
    Fin.sum_univ_eq_sum_range (fun i ↦ (-1) ^ i * esymmOfPsum n R i * varSeq n R (k + 1 - i))]

/-- If `n!` is a unit, so is every `k` with `1 ≤ k ≤ n`. -/
theorem isUnit_natCast_of_isUnit_factorial [CommRing R] (hR : IsUnit (n.factorial : R)) {k : ℕ}
    (hk : k < n) : IsUnit ((k + 1 : ℕ) : R) :=
  isUnit_of_dvd_unit (Nat.cast_dvd_cast (Nat.dvd_factorial k.succ_pos hk)) hR

/-- The image of `Eₖ` under `yᵣ ↦ pᵣ` is `eₖ`, for `k ≤ n`, if `n!` is a unit. -/
theorem psumAlgHom_esymmOfPsum [CommRing R] (hR : IsUnit (n.factorial : R)) {k : ℕ}
    (hk : k ≤ n) : (psumAlgHom σ R n (esymmOfPsum n R k) : MvPolynomial σ R) = esymm σ R k := by
  set F := (symmetricSubalgebra σ R).val.comp (psumAlgHom σ R n)
  have hF (r : ℕ) (hr : r < n) : F (varSeq n R (r + 1)) = psum σ R (r + 1) := by
    rw [varSeq_succ_of_lt hr]
    exact psumAlgHom_X (σ := σ) ⟨r, hr⟩
  refine eq_of_newton_recursion (u := fun r ↦ F (varSeq n R r))
    (x := fun k ↦ F (esymmOfPsum n R k)) (fun k hk ↦ ?_) (by simp [F]) (fun k hk ↦ ?_)
    (fun k hk ↦ ?_) hk
  · have := (isUnit_natCast_of_isUnit_factorial hR hk).map (algebraMap R (MvPolynomial σ R))
    rw [map_natCast] at this
    exact this.isRegular.left
  · rw [← map_natCast F, ← map_mul, natCast_mul_esymmOfPsum_succ
      (isUnit_natCast_of_isUnit_factorial hR hk)]
    simp [map_sum]
  · rw [natCast_mul_esymm_succ]
    refine congrArg _ (Finset.sum_congr rfl fun i hi ↦ ?_)
    rw [Finset.mem_range] at hi
    obtain ⟨j, hj⟩ : ∃ j, k + 1 - i = j + 1 := ⟨k - i, by omega⟩
    rw [hj, hF j (by omega)]

/-- Following the substitution `yᵣ ↦ Eᵣ` of `R[y₁, …, yₙ]` by `yᵣ ↦ pᵣ` gives `yᵣ ↦ eᵣ`, if `n!`
is a unit. -/
theorem psumAlgHom_comp_aeval_esymmOfPsum [CommRing R] (hR : IsUnit (n.factorial : R)) :
    (psumAlgHom σ R n).comp (aeval (R := R) fun i : Fin n ↦ esymmOfPsum n R (i + 1)) =
      esymmAlgHom σ R n := by
  refine MvPolynomial.algHom_ext fun i ↦ Subtype.ext ?_
  rw [AlgHom.comp_apply, aeval_X, psumAlgHom_esymmOfPsum hR (by omega), esymmAlgHom_apply,
    aeval_X]

/-- If `n!` is a unit, the substitution `yᵣ ↦ Eᵣ` of `R[y₁, …, yₙ]` is surjective: each `y_{k+1}`
is recovered from `E_{k+1}` and the lower terms. -/
theorem aeval_esymmOfPsum_surjective [CommRing R] (hR : IsUnit (n.factorial : R)) :
    Function.Surjective (aeval (R := R) fun i : Fin n ↦ esymmOfPsum n R (i + 1)) := by
  set φ := aeval (R := R) fun i : Fin n ↦ esymmOfPsum n R (i + 1)
  have hE (j : ℕ) (hj : j ≤ n) : esymmOfPsum n R j ∈ φ.range := by
    rcases j with _ | j
    · simp
    · exact ⟨X ⟨j, hj⟩, by simp [φ]⟩
  have hm1 : (-1 : MvPolynomial (Fin n) R) ∈ φ.range := neg_mem φ.range.one_mem
  have hY (k : ℕ) (hk : k ≤ n) : varSeq n R k ∈ φ.range := by
    induction k using Nat.strong_induction_on with
    | _ k ih =>
    rcases k with _ | k
    · simp
    have h := natCast_mul_esymmOfPsum_succ (n := n) (isUnit_natCast_of_isUnit_factorial hR hk)
    rw [Finset.sum_range_succ'] at h
    simp only [Nat.add_sub_add_right, pow_zero, esymmOfPsum_zero, one_mul, Nat.sub_zero] at h
    have hs : ((-1 : MvPolynomial (Fin n) R) ^ k) * (-1) ^ k = 1 := by
      rw [← mul_pow, neg_one_mul, neg_neg, one_pow]
    set T := ∑ i ∈ Finset.range k, (-1) ^ (i + 1) * esymmOfPsum n R (i + 1) * varSeq n R (k - i)
    have hk' : varSeq n R (k + 1) =
        (-1) ^ k * ((k + 1 : ℕ) : MvPolynomial (Fin n) R) * esymmOfPsum n R (k + 1) - T := by
      linear_combination (-(-1 : MvPolynomial (Fin n) R) ^ k) * h - (T + varSeq n R (k + 1)) * hs
    rw [hk']
    refine sub_mem (mul_mem (mul_mem (pow_mem hm1 _) (natCast_mem _ _)) (hE _ hk))
      (sum_mem fun i hi ↦ ?_)
    rw [Finset.mem_range] at hi
    exact mul_mem (mul_mem (pow_mem hm1 _) (hE _ (by omega))) (ih _ (by omega) (by omega))
  rw [← AlgHom.range_eq_top, eq_top_iff, ← adjoin_range_X, Algebra.adjoin_le_iff]
  rintro _ ⟨i, rfl⟩
  simpa [varSeq_val_add_one] using hY (i + 1) i.2

end Newton

/-- **Algebraic independence of the power sums**: over a commutative ring `R` in which `n!` is
invertible, if `n` is at most the number of variables, the homomorphism `y_{i+1} ↦ p_{i+1}` is
injective. Over `𝔽₂` it is not (`p₂ = p₁²`). Macdonald, I, (2.12), p. 24; Bourbaki, IV, §6,
no. 4, Proposition 3(a), p. A.IV.71. -/
theorem psumAlgHom_injective [CommRing R] {n : ℕ} (hn : n ≤ Fintype.card σ)
    (hR : IsUnit (n.factorial : R)) :
    Function.Injective (psumAlgHom σ R n) := by
  refine Function.Injective.of_comp_right ?_ (aeval_esymmOfPsum_surjective hR)
  rw [← AlgHom.coe_comp, psumAlgHom_comp_aeval_esymmOfPsum hR]
  exact esymmAlgHom_injective R hn

/-- **The power sums generate the symmetric polynomials**: over a commutative ring `R` in which
`N!` is invertible, `N` the number of variables, every symmetric polynomial is a polynomial in
`p₁, …, pₙ` for every `n ≥ N`. Macdonald, I, (2.12), p. 24; Bourbaki, IV, §6, no. 4,
Proposition 3(a), p. A.IV.71. -/
theorem psumAlgHom_surjective [CommRing R] {n : ℕ} (hn : Fintype.card σ ≤ n)
    (hR : IsUnit ((Fintype.card σ).factorial : R)) :
    Function.Surjective (psumAlgHom σ R n) := by
  have hN : Function.Surjective (psumAlgHom σ R (Fintype.card σ)) := by
    refine Function.Surjective.of_comp
      (g := aeval (R := R) fun i : Fin (Fintype.card σ) ↦ esymmOfPsum _ R (i + 1)) ?_
    rw [← AlgHom.coe_comp, psumAlgHom_comp_aeval_esymmOfPsum hR]
    exact esymmAlgHom_surjective R le_rfl
  have hc : (psumAlgHom σ R n).comp (rename (Fin.castLE hn)) =
      psumAlgHom σ R (Fintype.card σ) :=
    MvPolynomial.algHom_ext fun i ↦ Subtype.ext (by simp)
  refine Function.Surjective.of_comp (g := rename (R := R) (Fin.castLE hn)) ?_
  rw [← AlgHom.coe_comp, hc]
  exact hN

/-- **Algebraic independence of the power sums**: over a commutative ring in which `n!` is
invertible, `p₁, …, pₙ` are algebraically independent whenever `n` is at most the number of
variables. -/
theorem algebraicIndependent_psum [CommRing R] {n : ℕ} (hn : n ≤ Fintype.card σ)
    (hR : IsUnit (n.factorial : R)) :
    AlgebraicIndependent R fun i : Fin n ↦ psum σ R (i + 1) := by
  intro p q hpq
  apply psumAlgHom_injective hn hR
  apply Subtype.ext
  simpa [psumAlgHom_apply] using hpq

/-- **The power sums do not generate over `ℤ`**: in two variables, `e₂ = ½ (p₁² - p₂)` does not
lie in the subring `ℤ[p₁, p₂]`. Macdonald, I, (2.12), p. 24. -/
theorem esymm_two_notMem_adjoin_psum :
    esymm (Fin 2) ℤ 2 ∉ Algebra.adjoin ℤ {psum (Fin 2) ℤ 1, psum (Fin 2) ℤ 2} := by
  -- The values at `(1, 1)` and `(0, 0)` agree modulo `2` on `p₁` and `p₂`, but not on `e₂`.
  set φ₁ : MvPolynomial (Fin 2) ℤ →ₐ[ℤ] ZMod 2 := aeval fun _ ↦ 1
  set φ₀ : MvPolynomial (Fin 2) ℤ →ₐ[ℤ] ZMod 2 := aeval fun _ ↦ 0
  have hle : Algebra.adjoin ℤ {psum (Fin 2) ℤ 1, psum (Fin 2) ℤ 2} ≤ AlgHom.equalizer φ₁ φ₀ := by
    rw [Algebra.adjoin_le_iff]
    rintro _ (rfl | rfl) <;> simp [φ₁, φ₀, psum, Fin.sum_univ_two] <;> decide
  intro h
  have h2 : Finset.powersetCard 2 (Finset.univ : Finset (Fin 2)) = {Finset.univ} := by decide
  have := hle h
  simp [φ₁, φ₀, esymm, h2] at this
  exact absurd this (by decide)

/-- **The elementary symmetric polynomials in the power sums**: over a `ℚ`-algebra,
`e_k = ∑_{|λ| = k} (-1)^{k - ℓ(λ)} z_λ⁻¹ p_λ`, summed over the partitions `λ` of `k`, with
`p_λ = p_{λ₁} p_{λ₂} ⋯` and `ℓ(λ)` the number of parts. For `k = 0` both sides are `1`.
Macdonald, I, (2.14′), p. 25. -/
theorem esymm_eq_sum_psumPart [CommRing R] [Algebra ℚ R] (k : ℕ) :
    esymm σ R k = ∑ μ : _root_.Nat.Partition k,
      ((-1) ^ (k - μ.parts.card) * ((Nat.Partition.zFactor μ : ℚ))⁻¹) • psumPart σ R μ := by
  have hk : ((k.factorial : ℕ) : ℚ) ≠ 0 := by positivity
  rw [← inv_smul_smul₀ hk (esymm σ R k), smul_esymm_eq_sum_psumPart, Finset.smul_sum]
  refine Finset.sum_congr rfl fun μ _ ↦ ?_
  rw [smul_smul, ← mul_assoc, inv_mul_cancel₀ hk, one_mul, Nat.Partition.zFactor_eq_zPart]

/-- **The complete homogeneous symmetric polynomials in the power sums**: over a `ℚ`-algebra,
`h_k = ∑_{|λ| = k} z_λ⁻¹ p_λ`, summed over the partitions `λ` of `k`. For `k = 0` both sides
are `1`. Macdonald, I, (2.14), p. 24. -/
theorem hsymm_eq_sum_psumPart [DecidableEq σ] [CommRing R] [Algebra ℚ R] (k : ℕ) :
    hsymm σ R k = ∑ μ : _root_.Nat.Partition k,
      ((Nat.Partition.zFactor μ : ℚ))⁻¹ • psumPart σ R μ := by
  have hk : ((k.factorial : ℕ) : ℚ) ≠ 0 := by positivity
  rw [← inv_smul_smul₀ hk (hsymm σ R k), smul_hsymm_eq_sum_psumPart, Finset.smul_sum]
  refine Finset.sum_congr rfl fun μ _ ↦ ?_
  rw [smul_smul, ← mul_assoc, inv_mul_cancel₀ hk, one_mul, Nat.Partition.zFactor_eq_zPart]

/-- The integer coefficient of Waring's formula: for `k ≥ 1` and an exponent vector
`r = (r₁, …, rₙ)` with `|r| = r₁ + ⋯ + rₙ`, it is
`(-1)^{k - |r|} k (|r| - 1)! / (r₁! ⋯ rₙ!)`. The division is exact whenever
`r₁ + 2r₂ + ⋯ + n rₙ = k` (`POLY.MvPolynomial.prod_factorial_dvd`). -/
def waringCoeff {n : ℕ} (k : ℕ) (r : Fin n →₀ ℕ) : ℤ :=
  (-1) ^ (k - r.degree) * ((k * (r.degree - 1).factorial / ∏ j, (r j).factorial : ℕ) : ℤ)

/-- The defining formula of `POLY.MvPolynomial.waringCoeff`. -/
theorem waringCoeff_def {n : ℕ} (k : ℕ) (r : Fin n →₀ ℕ) :
    waringCoeff k r =
      (-1) ^ (k - r.degree) * ((k * (r.degree - 1).factorial / ∏ j, (r j).factorial : ℕ) : ℤ) :=
  (rfl)

/-- **Integrality of Waring's coefficients**: if `r₁ + 2r₂ + ⋯ + n rₙ = k`, then
`r₁! ⋯ rₙ!` divides `k (|r| - 1)!`. For `k = 0` only `r = 0` qualifies, and `1 ∣ 0`. -/
theorem prod_factorial_dvd {n k : ℕ} {r : Fin n →₀ ℕ}
    (hr : Finsupp.weight (fun j : Fin n ↦ (j : ℕ) + 1) r = k) :
    ∏ j, (r j).factorial ∣ k * (r.degree - 1).factorial := by
  classical
  have hk' : k = ∑ j : Fin n, ((j : ℕ) + 1) * r j := by
    rw [← hr, Finsupp.weight_apply, Finsupp.sum_fintype _ _ (by simp)]
    simp [mul_comm]
  rw [hk', Finset.sum_mul]
  refine Finset.dvd_sum fun j _ ↦ ?_
  rw [mul_assoc]
  refine Dvd.dvd.mul_left ?_ _
  rcases Nat.eq_zero_or_pos (r j) with h0 | hpos
  · simp [h0]
  -- Lowering the exponent of `j` by one gives a multinomial coefficient of `|r| - 1`.
  set r' := Function.update (⇑r) j (r j - 1)
  have hsum : ∑ i, r' i = r.degree - 1 := by
    rw [Finsupp.degree_eq_sum, Finset.sum_update_of_mem (Finset.mem_univ j),
      ← Finset.add_sum_erase _ _ (Finset.mem_univ j), Finset.sdiff_singleton_eq_erase]
    omega
  have hprod : ∏ i, (r i).factorial = r j * ∏ i, (r' i).factorial := by
    simp only [r', Function.apply_update (fun _ (m : ℕ) ↦ m.factorial)]
    rw [Finset.prod_update_of_mem (Finset.mem_univ j),
      ← Finset.mul_prod_erase _ _ (Finset.mem_univ j), Finset.sdiff_singleton_eq_erase,
      ← mul_assoc, Nat.mul_factorial_pred hpos.ne']
  rw [hprod, ← hsum]
  exact Nat.mul_dvd_mul_left _ (Nat.prod_factorial_dvd_factorial_sum _ _)

section Waring
/-- A sum over `i < k` of terms vanishing for `i ≥ n` is the sum over the `j : Fin n` with
`j < k`. -/
theorem sum_range_eq_sum_fin {M : Type*} [AddCommMonoid M] {n k : ℕ} (g : ℕ → M)
    (hg : ∀ i, n ≤ i → g i = 0) :
    ∑ i ∈ Finset.range k, g i = ∑ j ∈ Finset.univ.filter (fun j : Fin n ↦ (j : ℕ) < k), g j := by
  rw [Finset.sum_filter, Fin.sum_univ_eq_sum_range (fun i ↦ if i < k then g i else 0),
    ← Finset.sum_filter]
  have h1 : ∑ i ∈ Finset.range k, g i = ∑ i ∈ Finset.range k with i < n, g i :=
    (Finset.sum_filter_of_ne fun i _ h ↦ by by_contra h'; exact h (hg i (by omega))).symm
  rw [h1]
  congr 1
  ext i
  simp only [Finset.mem_filter, Finset.mem_range]
  omega

variable [CommRing R] {n : ℕ}

/-- `eₖ` vanishes in fewer than `k` variables. -/
theorem esymm_eq_zero_of_card_lt {k : ℕ} (hk : Fintype.card σ < k) :
    esymm σ R k = 0 := by
  rw [esymm, Finset.powersetCard_eq_empty.mpr (by rwa [Finset.card_univ]), Finset.sum_empty]


/-- Substituting `eⱼ` for `yⱼ` sends `varSeq n R k` to `eₖ` (both vanish for `k > n`). -/
theorem aeval_esymm_varSeq (k : ℕ) :
    aeval (fun j : Fin n ↦ esymm (Fin n) R (j + 1)) (varSeq n R k) = esymm (Fin n) R k := by
  rcases k with _ | k
  · simp [esymm_zero]
  · by_cases hk : k < n
    · rw [varSeq_succ_of_lt hk, aeval_X]
    · rw [varSeq_succ_of_le (by omega), map_zero,
        esymm_eq_zero_of_card_lt (by rw [Fintype.card_fin]; omega)]

/-- **Newton's identities for the Newton polynomials**: with `yⱼ` standing for `eⱼ`,
`s_{k+1} = (-1)^k (k + 1) y_{k+1} - ∑_{j < k} (-1)^{j+1} y_{j+1} s_{k-j}`. -/
theorem newtonMvPolynomial_succ (k : ℕ) :
    TauCeti.newtonMvPolynomial R n (k + 1) =
      C ((-1 : R) ^ k * ((k + 1 : ℕ) : R)) * varSeq n R (k + 1) -
        ∑ j ∈ Finset.univ.filter (fun j : Fin n ↦ (j : ℕ) < k),
          C ((-1 : R) ^ ((j : ℕ) + 1)) * (X j * TauCeti.newtonMvPolynomial R n (k - j)) := by
  symm
  refine TauCeti.eq_newtonMvPolynomial_iff.mpr ?_
  simp only [map_sub, map_mul, map_sum, algHom_C, algebraMap_eq, aeval_esymm_varSeq, aeval_X,
    TauCeti.aeval_esymm_newtonMvPolynomial]
  have h := natCast_mul_esymm_succ (σ := Fin n) (R := R) k
  rw [Finset.sum_range_succ'] at h
  simp only [Nat.add_sub_add_right, pow_zero, esymm_zero, one_mul, Nat.sub_zero] at h
  rw [sum_range_eq_sum_fin (n := n) (fun i ↦ (-1) ^ (i + 1) * esymm (Fin n) R (i + 1) *
    psum (Fin n) R (k - i)) fun i hi ↦ ?_] at h
  · have hs : ((-1 : MvPolynomial (Fin n) R) ^ k) * (-1) ^ k = 1 := by
      rw [← mul_pow, neg_one_mul, neg_neg, one_pow]
    simp only [map_pow, map_neg, map_one, map_natCast]
    set T := ∑ j ∈ Finset.univ.filter (fun j : Fin n ↦ (j : ℕ) < k),
      (-1) ^ ((j : ℕ) + 1) * (esymm (Fin n) R (j + 1) * psum (Fin n) R (k - j))
    rw [Finset.sum_congr rfl fun j _ ↦ mul_assoc _ _ _] at h
    linear_combination (-1 : MvPolynomial (Fin n) R) ^ k * h + (T + psum (Fin n) R (k + 1)) * hs
  · rw [esymm_eq_zero_of_card_lt (by rw [Fintype.card_fin]; omega), mul_zero, zero_mul]


/-- The coefficient of `x^r` in `xⱼ q` is the coefficient of `x^{r - eⱼ}` in `q` if `rⱼ ≥ 1`, and
`0` otherwise. -/
theorem coeff_X_mul_eq {τ : Type*} (j : τ) (r : τ →₀ ℕ) (q : MvPolynomial τ R) :
    (X j * q).coeff r = if 1 ≤ r j then q.coeff (r - Finsupp.single j 1) else 0 := by
  classical
  rw [coeff_X_mul']
  simp only [Finsupp.mem_support_iff, ne_eq, Nat.one_le_iff_ne_zero]

/-- Removing one from the exponent `rⱼ ≥ 1` lowers the weight `∑ (i + 1) rᵢ` by `j + 1`. -/
theorem weight_sub_single {r : Fin n →₀ ℕ} {j : Fin n} (hj : 1 ≤ r j) :
    Finsupp.weight (fun i : Fin n ↦ (i : ℕ) + 1) (r - Finsupp.single j 1) + ((j : ℕ) + 1) =
      Finsupp.weight (fun i : Fin n ↦ (i : ℕ) + 1) r := by
  conv_rhs => rw [← tsub_add_cancel_of_le (Finsupp.single_le_iff.mpr hj)]
  rw [map_add, Finsupp.weight_single, smul_eq_mul, one_mul]

/-- Removing one from the exponent `rⱼ ≥ 1` lowers the degree `∑ rᵢ` by one. -/
theorem degree_sub_single {r : Fin n →₀ ℕ} {j : Fin n} (hj : 1 ≤ r j) :
    (r - Finsupp.single j 1).degree + 1 = r.degree := by
  conv_rhs => rw [← tsub_add_cancel_of_le (Finsupp.single_le_iff.mpr hj)]
  rw [map_add, Finsupp.degree_single]

/-- Removing one from the exponent `rⱼ ≥ 1` divides `∏ rᵢ!` by `rⱼ`. -/
theorem prod_factorial_sub_single {r : Fin n →₀ ℕ} {j : Fin n} (hj : 1 ≤ r j) :
    ∏ i, (r i).factorial = r j * ∏ i, ((r - Finsupp.single j 1 : Fin n →₀ ℕ) i).factorial := by
  classical
  rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ j),
    ← Finset.mul_prod_erase _ _ (Finset.mem_univ j), ← mul_assoc]
  congr 1
  · simp only [Finsupp.coe_tsub, Pi.sub_apply, Finsupp.single_eq_same]
    exact (Nat.mul_factorial_pred (by omega)).symm
  · refine Finset.prod_congr rfl fun i hi ↦ ?_
    simp [Finsupp.single_eq_of_ne (Finset.ne_of_mem_erase hi)]

/-- Waring's coefficient times `∏ rᵢ!` is `(-1)^{k - |r|} k (|r| - 1)!` when the weight of `r`
is `k`. -/
theorem waringCoeff_mul_prod {k : ℕ} {r : Fin n →₀ ℕ}
    (hr : Finsupp.weight (fun j : Fin n ↦ (j : ℕ) + 1) r = k) :
    waringCoeff k r * ∏ j, ((r j).factorial : ℤ) =
      (-1) ^ (k - r.degree) * ((k * (r.degree - 1).factorial : ℕ) : ℤ) := by
  rw [waringCoeff, mul_assoc, ← Nat.cast_prod, ← Nat.cast_mul,
    Nat.div_mul_cancel (prod_factorial_dvd hr)]

/-- The weight of an exponent vector is at least its degree. -/
theorem degree_le_weight (r : Fin n →₀ ℕ) :
    r.degree ≤ Finsupp.weight (fun j : Fin n ↦ (j : ℕ) + 1) r := by
  rw [Finsupp.degree_eq_sum, Finsupp.weight_apply, Finsupp.sum_fintype _ _ (by simp)]
  exact Finset.sum_le_sum fun j _ ↦ by
    rw [smul_eq_mul]
    exact Nat.le_mul_of_pos_right _ (by omega)

/-- The coefficient of `x^r` in `y_{k+1}`. -/
theorem coeff_varSeq_succ (k : ℕ) (r : Fin n →₀ ℕ) :
    (varSeq n R (k + 1)).coeff r = if h : k < n then (if Finsupp.single ⟨k, h⟩ 1 = r then 1 else 0)
      else 0 := by
  split_ifs with h h'
  · rw [varSeq_succ_of_lt h, coeff_X, ite_eq_left h']
  · rw [varSeq_succ_of_lt h, coeff_X, ite_eq_right h']
  · rw [varSeq_succ_of_le (by omega)]
    simp

/-- An exponent vector of degree one is a unit vector. -/
theorem eq_single_of_degree_eq_one {r : Fin n →₀ ℕ} (hr : r.degree = 1) :
    ∃ j, r = Finsupp.single j 1 := by
  obtain ⟨j, hj⟩ : ∃ j, 1 ≤ r j := by
    by_contra! h
    rw [Finsupp.degree_eq_sum, Finset.sum_eq_zero fun j _ ↦ by have := h j; omega] at hr
    exact zero_ne_one hr
  have h0 := degree_sub_single hj
  rw [hr, Nat.add_eq_right, Finsupp.degree_eq_zero_iff, tsub_eq_zero_iff_le] at h0
  exact ⟨j, le_antisymm h0 (Finsupp.single_le_iff.mpr hj)⟩

/-- `∑ⱼ rⱼ (k - j) = (k + 1)(|r| - 1)` for an exponent vector `r` of weight `k + 1`. -/
theorem sum_mul_sub_eq {k : ℕ} {r : Fin n →₀ ℕ}
    (hw : Finsupp.weight (fun j : Fin n ↦ (j : ℕ) + 1) r = k + 1) :
    ∑ j, r j * (k - j) = (k + 1) * (r.degree - 1) := by
  have hle (j : Fin n) (hj : 1 ≤ r j) : (j : ℕ) ≤ k := by
    have := weight_sub_single hj
    omega
  have hterm (j : Fin n) : r j * (k - j) + r j * ((j : ℕ) + 1) = (k + 1) * r j := by
    rcases Nat.eq_zero_or_pos (r j) with h | h
    · simp [h]
    · have e : k - j + ((j : ℕ) + 1) = k + 1 := by have := hle j h; omega
      rw [← mul_add, e, mul_comm]
  have hwt : ∑ j, r j * ((j : ℕ) + 1) = k + 1 := by
    rw [← hw, Finsupp.weight_apply, Finsupp.sum_fintype _ _ (by simp)]
    simp only [smul_eq_mul]
  have hsum : ∑ j, r j * (k - j) + ∑ j, r j * ((j : ℕ) + 1) = (k + 1) * r.degree := by
    rw [← Finset.sum_add_distrib, Finsupp.degree_eq_sum, Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ ↦ hterm j
  rw [hwt] at hsum
  rw [Nat.mul_sub_one]
  omega

/-- The term of the recursion for Waring's coefficients at `j`, multiplied by `∏ rᵢ!`. -/
theorem waringCoeff_term_mul_prod {k : ℕ} {r : Fin n →₀ ℕ}
    (hw : Finsupp.weight (fun j : Fin n ↦ (j : ℕ) + 1) r = k + 1) {j : Fin n} (hj : (j : ℕ) < k) :
    (-1) ^ ((j : ℕ) + 1) * (if 1 ≤ r j then waringCoeff (k - j) (r - Finsupp.single j 1)
      else 0) * ∏ i, ((r i).factorial : ℤ) =
      -((-1) ^ (k + 1 - r.degree) * ((r.degree - 2).factorial : ℤ) *
        ((r j * (k - j) : ℕ) : ℤ)) := by
  split_ifs with h
  · have hw' := weight_sub_single h
    have hd' := degree_sub_single h
    have hle := degree_le_weight (r - Finsupp.single j 1)
    rw [hw] at hw'
    have hP : ∏ i, ((r i).factorial : ℤ) =
        r j * ∏ i, (((r - Finsupp.single j 1 : Fin n →₀ ℕ) i).factorial : ℤ) := by
      rw [← Nat.cast_prod, prod_factorial_sub_single h, Nat.cast_mul, Nat.cast_prod]
    rw [hP, mul_left_comm _ (r j : ℤ), mul_assoc, waringCoeff_mul_prod (by omega)]
    have he : (j : ℕ) + 1 + (k - j - (r - Finsupp.single j 1).degree) = k + 1 - r.degree + 1 := by
      omega
    have hd2 : (r - Finsupp.single j 1).degree - 1 = r.degree - 2 := by omega
    rw [hd2]
    have hsign : (-1 : ℤ) ^ ((j : ℕ) + 1) * (-1) ^ (k - j - (r - Finsupp.single j 1).degree) =
        -(-1) ^ (k + 1 - r.degree) := by
      rw [← pow_add, he, pow_succ]
      ring
    simp only [Nat.cast_mul]
    linear_combination ((r j : ℤ) * ((k - j : ℕ) : ℤ) * ((r.degree - 2).factorial : ℤ)) * hsign
  · push Not at h
    have h0 : r j = 0 := by omega
    simp [h0]

/-- **The recursion for Waring's coefficients**, from Newton's identities: for `r` of weight
`k + 1`, the coefficient of `r` is `(-1)^k (k + 1)` if `r` is the unit vector at `k`, minus
`∑_{j < k} (-1)^{j+1}` times the coefficient for `k - j` of `r - eⱼ` (`rⱼ ≥ 1`). -/
theorem waringCoeff_succ {k : ℕ} {r : Fin n →₀ ℕ}
    (hw : Finsupp.weight (fun j : Fin n ↦ (j : ℕ) + 1) r = k + 1) :
    (waringCoeff (k + 1) r : ℤ) =
      (-1) ^ k * ((k + 1 : ℕ) : ℤ) *
          (if h : k < n then (if Finsupp.single ⟨k, h⟩ 1 = r then 1 else 0) else 0) -
        ∑ j ∈ Finset.univ.filter (fun j : Fin n ↦ (j : ℕ) < k), (-1) ^ ((j : ℕ) + 1) *
          (if 1 ≤ r j then waringCoeff (k - j) (r - Finsupp.single j 1) else 0) := by
  have hP : ∏ i, ((r i).factorial : ℤ) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun i _ ↦ by exact_mod_cast (r i).factorial_ne_zero
  have hDk := degree_le_weight r
  rw [hw] at hDk
  refine mul_right_cancel₀ hP ?_
  rw [waringCoeff_mul_prod hw, sub_mul, Finset.sum_mul,
    Finset.sum_congr rfl fun j hj ↦ waringCoeff_term_mul_prod hw (Finset.mem_filter.mp hj).2,
    Finset.sum_neg_distrib, ← Finset.mul_sum, ← Nat.cast_sum]
  have hsum : ∑ j ∈ Finset.univ.filter (fun j : Fin n ↦ (j : ℕ) < k), r j * (k - j) =
      (k + 1) * (r.degree - 1) := by
    rw [← sum_mul_sub_eq hw, Finset.sum_filter]
    exact Finset.sum_congr rfl fun j _ ↦ by split_ifs with h <;> simp; omega
  rw [hsum]
  rcases Nat.lt_or_ge r.degree 2 with hD | hD
  · -- `|r| = 1`: `r` is the unit vector at `k`.
    obtain ⟨j₀, rfl⟩ := eq_single_of_degree_eq_one (r := r) (by
      have : r.degree ≠ 0 := fun h0 ↦ by
        rw [Finsupp.degree_eq_zero_iff] at h0
        simp [h0] at hw
      omega)
    rw [Finsupp.weight_single, smul_eq_mul, one_mul, add_left_inj] at hw
    have hk : k < n := hw ▸ j₀.2
    have hj₀ : (⟨k, hk⟩ : Fin n) = j₀ := Fin.ext hw.symm
    have h1 (x : Fin n) : ((if j₀ = x then 1 else 0 : ℕ).factorial : ℤ) = 1 := by
      split_ifs <;> rfl
    simp [hk, hj₀, Finsupp.degree_single, Finsupp.single_apply, h1]
  · have hne : ∀ h : k < n, Finsupp.single ⟨k, h⟩ 1 ≠ r := fun h he ↦ by
      rw [← he, Finsupp.degree_single] at hD
      omega
    simp only [hne, dite_eq_ite, ite_self, ite_false, mul_zero, zero_mul, zero_sub, neg_neg]
    have hfac : (r.degree - 1).factorial = (r.degree - 1) * (r.degree - 2).factorial := by
      rw [← Nat.mul_factorial_pred (by omega : r.degree - 1 ≠ 0)]
      rfl
    rw [hfac]
    push_cast
    ring

/-- **Waring's coefficients over `ℤ`.** -/
theorem coeff_newtonMvPolynomial_int (k : ℕ) (r : Fin n →₀ ℕ) :
    (TauCeti.newtonMvPolynomial ℤ n (k + 1)).coeff r =
      if Finsupp.weight (fun j : Fin n ↦ (j : ℕ) + 1) r = k + 1 then waringCoeff (k + 1) r
      else 0 := by
  induction k using Nat.strong_induction_on generalizing r with
  | _ k ih =>
  rw [newtonMvPolynomial_succ, coeff_sub, coeff_C_mul, coeff_sum]
  simp only [coeff_C_mul, coeff_X_mul_eq]
  have hsum : ∑ j ∈ Finset.univ.filter (fun j : Fin n ↦ (j : ℕ) < k), (-1) ^ ((j : ℕ) + 1) *
      (if 1 ≤ r j then (TauCeti.newtonMvPolynomial ℤ n (k - j)).coeff (r - Finsupp.single j 1)
        else 0) =
      ∑ j ∈ Finset.univ.filter (fun j : Fin n ↦ (j : ℕ) < k), (-1) ^ ((j : ℕ) + 1) *
        (if 1 ≤ r j then (if Finsupp.weight (fun j : Fin n ↦ (j : ℕ) + 1)
          (r - Finsupp.single j 1) = k - j then waringCoeff (k - j) (r - Finsupp.single j 1)
          else 0) else 0) := by
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    rw [Finset.mem_filter] at hj
    obtain ⟨m, hm⟩ : ∃ m, k - (j : ℕ) = m + 1 := ⟨k - j - 1, by omega⟩
    rw [hm, ih m (by omega)]
  rw [hsum, coeff_varSeq_succ]
  by_cases hw : Finsupp.weight (fun j : Fin n ↦ (j : ℕ) + 1) r = k + 1
  · rw [ite_eq_left hw, waringCoeff_succ hw]
    congr 1
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    by_cases h : 1 ≤ r j
    · have := weight_sub_single h
      rw [ite_eq_left h, ite_eq_left h, ite_eq_left (by omega)]
    · rw [ite_eq_right h, ite_eq_right h]
  · have hv : (if h : k < n then (if Finsupp.single ⟨k, h⟩ 1 = r then (1 : ℤ) else 0) else 0) =
        0 := by
      split_ifs with h1 h2
      · rw [← h2, Finsupp.weight_single, smul_eq_mul, one_mul] at hw
        exact absurd rfl hw
      all_goals rfl
    rw [ite_eq_right hw, hv, mul_zero, zero_sub, neg_eq_zero]
    refine Finset.sum_eq_zero fun j hj ↦ ?_
    rw [Finset.mem_filter] at hj
    split_ifs with h h'
    · have := weight_sub_single h
      omega
    · rw [mul_zero]
    · rw [mul_zero]

end Waring

/-- **Waring's formula**: over any commutative ring, for `k ≥ 1` the coefficient of
`e₁^{r₁} ⋯ eₙ^{rₙ}` in the expression of `p_k` through `e₁, …, eₙ` (TauCeti's Newton polynomial,
whose variable `j` stands for `e_{j+1}`) is `(-1)^{k - |r|} k (|r| - 1)! / (r₁! ⋯ rₙ!)` when
`r₁ + 2r₂ + ⋯ + n rₙ = k`, and `0` otherwise. With `TauCeti.aeval_esymm_newtonMvPolynomial`
this is `p_k = ∑ (-1)^{k - |r|} k (|r| - 1)! / (r₁! ⋯ rₙ!) e₁^{r₁} ⋯ eₙ^{rₙ}`. For `k = 0`
the formula fails, since `p₀ = n`. Derived from Macdonald, I, (2.10′), p. 23. -/
theorem coeff_newtonMvPolynomial [CommRing R] {n k : ℕ} (hk : 1 ≤ k) (r : Fin n →₀ ℕ) :
    (TauCeti.newtonMvPolynomial R n k).coeff r =
      if Finsupp.weight (fun j : Fin n ↦ (j : ℕ) + 1) r = k then (waringCoeff k r : R)
      else 0 := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hk
  rw [← TauCeti.map_newtonMvPolynomial ℤ n (k + 1) (Int.castRingHom R), coeff_map,
    coeff_newtonMvPolynomial_int]
  split_ifs <;> simp

end MvPolynomial

/-- Over an integral domain `D` in which `n! ≠ 0`, two `n`-tuples with the same power sums
`∑ᵢ aᵢᵏ = ∑ᵢ bᵢᵏ` for `1 ≤ k ≤ n` have the same elementary symmetric functions, hence the same
polynomial `∏ᵢ (x - aᵢ)`, hence the same multiset of entries. -/
theorem multiset_map_eq_of_sum_pow_eq {D : Type*} [CommRing D] [IsDomain D] {n : ℕ}
    (hn : (n.factorial : D) ≠ 0) {a b : Fin n → D}
    (h : ∀ k ∈ Finset.Icc 1 n, ∑ i, a i ^ k = ∑ i, b i ^ k) :
    Finset.univ.val.map a = Finset.univ.val.map b := by
  set s := Finset.univ.val.map a
  set t := Finset.univ.val.map b
  have hs : Multiset.card s = n := by simp [s]
  have ht : Multiset.card t = n := by simp [t]
  have hpow (j : ℕ) (hj : 0 < j) (hjn : j ≤ n) : (s.map (· ^ j)).sum = (t.map (· ^ j)).sum := by
    simp only [s, t, Multiset.map_map, Finset.sum_map_val, Function.comp_apply]
    exact h j (Finset.mem_Icc.mpr ⟨hj, hjn⟩)
  have hnewton (r : Multiset D) (k : ℕ) : ((k + 1 : ℕ) : D) * r.esymm (k + 1) =
      (-1) ^ k * ∑ i ∈ Finset.range (k + 1),
        (-1) ^ i * r.esymm i * (r.map (· ^ (k + 1 - i))).sum := by
    rw [r.mul_esymm_eq_sum, MvPolynomial.sum_antidiagonal_filter_fst_lt]
    ring
  have he (k : ℕ) (hk : k ≤ n) : s.esymm k = t.esymm k := by
    refine MvPolynomial.eq_of_newton_recursion (N := n) (u := fun j ↦ (s.map (· ^ j)).sum)
      (x := s.esymm) (fun k hk ↦ ?_) (by simp) (fun k _ ↦ hnewton s k) (fun k hk ↦ ?_) hk
    · refine IsLeftCancelMulZero.mul_left_cancel_of_ne_zero fun h0 ↦ hn ?_
      obtain ⟨m, hm⟩ := Nat.dvd_factorial k.succ_pos hk
      rw [hm, Nat.cast_mul, h0, zero_mul]
    · rw [hnewton t k]
      refine congrArg _ (Finset.sum_congr rfl fun i hi ↦ ?_)
      rw [Finset.mem_range] at hi
      rw [hpow _ (by omega) (by omega)]
  have hp : (s.map fun x ↦ Polynomial.X - Polynomial.C x).prod =
      (t.map fun x ↦ Polynomial.X - Polynomial.C x).prod := by
    rw [Multiset.prod_X_sub_X_eq_sum_esymm, Multiset.prod_X_sub_X_eq_sum_esymm, hs, ht]
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    rw [he j (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj))]
  rw [← Polynomial.roots_multiset_prod_X_sub_C s, hp, Polynomial.roots_multiset_prod_X_sub_C]

/-- **Power sums determine a tuple up to order**: over an integral domain `D` in which `n! ≠ 0`,
two `n`-tuples `a, b` with `∑ᵢ aᵢᵏ = ∑ᵢ bᵢᵏ` for `1 ≤ k ≤ n` are permutations of each other.
In characteristic `2` this fails for `(0, 0)` and `(1, 1)`. Bourbaki, IV, §6, no. 4, Corollary to
Proposition 3, p. A.IV.72. -/
theorem exists_perm_of_sum_pow_eq {D : Type*} [CommRing D] [IsDomain D] {n : ℕ}
    (hn : (n.factorial : D) ≠ 0) {a b : Fin n → D}
    (h : ∀ k ∈ Finset.Icc 1 n, ∑ i, a i ^ k = ∑ i, b i ^ k) :
    ∃ τ : Equiv.Perm (Fin n), b = a ∘ τ := by
  classical
  have hst : Finset.univ.val.map a = Finset.univ.val.map b :=
    multiset_map_eq_of_sum_pow_eq hn h
  have hc (v : D) : Fintype.card {i // b i = v} = Fintype.card {i // a i = v} := by
    have := congrArg (Multiset.count v) hst
    rw [Multiset.count_map, Multiset.count_map] at this
    simp_rw [eq_comm (a := v)] at this
    rw [Fintype.card_subtype, Fintype.card_subtype, Finset.card_def, Finset.card_def,
      Finset.filter_val, Finset.filter_val]
    exact this.symm
  let τ := Equiv.ofFiberEquiv fun v ↦ Fintype.equivOfCardEq (hc v)
  exact ⟨τ, funext fun i ↦ (Equiv.ofFiberEquiv_map _ i).symm⟩

end POLY
