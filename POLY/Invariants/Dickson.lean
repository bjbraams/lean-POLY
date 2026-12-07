/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import Mathlib.Algebra.Polynomial.Monic
public import Mathlib.FieldTheory.Finite.Basic
public import Mathlib.RingTheory.GradedAlgebra.Basic
import Mathlib.Algebra.CharP.Lemmas
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Algebra.CharP.Algebra

/-!
# Dickson polynomials over a finite field

Let `K` be a finite field with `q` elements and `S` a `K`-algebra which is a domain. For a sequence
`w₀, w₁, …` in `S` the polynomials

`F₀(T) = T`, `F_{k+1}(T) = F_k(T) ^ q - F_k(w_k) ^ (q - 1) F_k(T)`

are `q`-polynomials `F_k(T) = ∑_{i ≤ k} a_{k,i} T ^ (q ^ i)` with `a_{k,k} = 1`; they are
`K`-linear in `T` and vanish at `w₀, …, w_{k-1}`, hence on their `K`-span. When the `wⱼ` are
`K`-linearly independent, `F_k(T) = ∏_{v} (T - v)`, the product over the span. If the `wⱼ` have
degree `1` in a grading of `S`, then `a_{k,i}` is homogeneous of degree `q ^ k - q ^ i`
(`POLY.Dickson.coeff_mem`). A ring endomorphism which permutes a set of `q ^ k` zeros of `F_k`
fixes every coefficient `a_{k,i}` (`POLY.Dickson.map_coeff_eq`): these are the Dickson invariants.

## Main results

* `POLY.Dickson.eval_poly_eq_zero_of_mem_span`: `F_k` vanishes on the span of `w₀, …, w_{k-1}`.
* `POLY.Dickson.poly_monic`, `POLY.Dickson.natDegree_poly`: `F_k` is monic of degree `q ^ k`.
* `POLY.Dickson.coeff_mem`: the coefficients are homogeneous.
* `POLY.Dickson.map_coeff_eq`: invariance of the coefficients.

## References

* D. J. Benson, *Polynomial Invariants of Finite Groups*, §8.1, p. 93.
* L. E. Dickson, *A fundamental system of invariants of the general modular linear group with a
  solution of the form problem*, Trans. Amer. Math. Soc. **12** (1911), 75–98.
-/

public section

open Polynomial Finset

namespace POLY

namespace Dickson

variable {S : Type*} [CommRing S] (q : ℕ) (w : ℕ → S)

/-- The coefficients `a_{k,i}` of the Dickson polynomial
`F_k(T) = ∑_{i ≤ k} a_{k,i} T ^ (q ^ i)` attached to `w₀, w₁, …`, defined by
`F₀(T) = T` and `F_{k+1}(T) = F_k(T) ^ q - F_k(w_k) ^ (q - 1) F_k(T)`. -/
noncomputable def coeff : ℕ → ℕ → S
  | 0 => fun i ↦ if i = 0 then 1 else 0
  | k + 1 => fun i ↦
    let b := (∑ j ∈ range (k + 1), coeff k j * w k ^ q ^ j) ^ (q - 1)
    match i with
    | 0 => -(b * coeff k 0)
    | i + 1 => coeff k i ^ q - b * coeff k (i + 1)

/-- The Dickson polynomial `F_k(T) = ∑_{i ≤ k} a_{k,i} T ^ (q ^ i)`. -/
@[expose] noncomputable def poly (k : ℕ) : S[X] :=
  ∑ i ∈ range (k + 1), C (coeff q w k i) * X ^ q ^ i

/-- The value `F_k(x) = ∑_{i ≤ k} a_{k,i} x ^ (q ^ i)`. -/
theorem eval_poly (k : ℕ) (x : S) :
    (poly q w k).eval x = ∑ i ∈ range (k + 1), coeff q w k i * x ^ q ^ i := by
  simp [poly, eval_finsetSum]

variable {q}

/-- The coefficients `a_{k,i}` vanish for `i > k`. -/
theorem coeff_of_lt (hq : q ≠ 0) {k i : ℕ} (h : k < i) : coeff q w k i = 0 := by
  induction k generalizing i with
  | zero => simp [coeff, h.ne']
  | succ k ih =>
    obtain ⟨i, rfl⟩ := Nat.exists_eq_add_of_lt (Nat.zero_lt_of_lt h)
    simp only [coeff, zero_add]
    rw [ih (by omega), ih (by omega), zero_pow hq, mul_zero, sub_zero]

/-- The leading coefficient `a_{k,k}` is `1`. -/
theorem coeff_self (hq : q ≠ 0) (k : ℕ) : coeff q w k k = 1 := by
  induction k with
  | zero => simp [coeff]
  | succ k ih =>
    simp only [coeff]
    rw [ih, one_pow, coeff_of_lt w hq (Nat.lt_succ_self k), mul_zero, sub_zero]

/-- The recursion `F_{k+1}(x) = F_k(x) ^ q - F_k(w_k) ^ (q - 1) F_k(x)`, given a ring
endomorphism `f` with `f x = x ^ q`. -/
theorem eval_poly_succ (hq : q ≠ 0) (f : S →+* S) (hf : ∀ x, f x = x ^ q) (k : ℕ) (x : S) :
    (poly q w (k + 1)).eval x = (poly q w k).eval x ^ q -
      (poly q w k).eval (w k) ^ (q - 1) * (poly q w k).eval x := by
  have h1 : (poly q w k).eval x ^ q =
      ∑ i ∈ range (k + 1), coeff q w k i ^ q * x ^ q ^ (i + 1) := by
    rw [eval_poly, ← hf, map_sum]
    refine sum_congr rfl fun i _ ↦ ?_
    rw [map_mul, hf, hf, ← pow_mul, pow_succ]
  have h2 : (poly q w k).eval x =
      ∑ i ∈ range (k + 1), coeff q w k (i + 1) * x ^ q ^ (i + 1) + coeff q w k 0 * x := by
    rw [eval_poly, ← add_zero (∑ i ∈ range (k + 1), _),
      ← zero_mul (x ^ q ^ (k + 1)), ← coeff_of_lt w hq (Nat.lt_succ_self k),
      ← sum_range_succ (fun i ↦ coeff q w k i * x ^ q ^ i), sum_range_succ', pow_zero, pow_one]
  rw [eval_poly, sum_range_succ', h1]
  conv_rhs => rw [h2]
  simp only [coeff, pow_zero, pow_one]
  rw [eval_poly q w k (w k)]
  simp only [mul_add, mul_sum, sub_mul, sum_sub_distrib, neg_mul, ← mul_assoc]
  ring

/-- `F_k` vanishes at `w₀, …, w_{k-1}`. -/
theorem eval_poly_eq_zero (hq : q ≠ 0) (f : S →+* S) (hf : ∀ x, f x = x ^ q) {j k : ℕ}
    (h : j < k) : (poly q w k).eval (w j) = 0 := by
  induction k with
  | zero => omega
  | succ k ih =>
    rw [eval_poly_succ w hq f hf]
    rcases Nat.lt_succ_iff_lt_or_eq.1 h with h | rfl
    · rw [ih h, zero_pow hq, mul_zero, sub_zero]
    · rw [pow_sub_one_mul hq, sub_self]

/-- `F_k(T) = T ^ (q ^ k) + ∑_{i < k} a_{k,i} T ^ (q ^ i)`. -/
theorem poly_eq (hq : q ≠ 0) (k : ℕ) :
    poly q w k = X ^ q ^ k + ∑ i ∈ range k, C (coeff q w k i) * X ^ q ^ i := by
  rw [poly, sum_range_succ, coeff_self w hq, map_one, one_mul, add_comm]

/-- The terms of `F_k` below the leading term have degree less than `q ^ k`. -/
theorem degree_sum_lt [Nontrivial S] (hq : 1 < q) (k : ℕ) :
    (∑ i ∈ range k, C (coeff q w k i) * X ^ q ^ i).degree < ((X : S[X]) ^ q ^ k).degree := by
  rw [degree_X_pow]
  refine (degree_sum_le _ _).trans_lt ((Finset.sup_lt_iff (WithBot.bot_lt_coe _)).2 fun i hi ↦ ?_)
  refine (degree_C_mul_X_pow_le _ _).trans_lt ?_
  exact_mod_cast Nat.pow_lt_pow_right hq (mem_range.1 hi)

/-- The Dickson polynomial `F_k` is monic. -/
theorem poly_monic [Nontrivial S] (hq : 1 < q) (k : ℕ) : (poly q w k).Monic := by
  rw [poly_eq w (by omega)]
  exact (monic_X_pow _).add_of_left (degree_sum_lt w hq k)

/-- The Dickson polynomial `F_k` has degree `q ^ k`. -/
theorem natDegree_poly [Nontrivial S] (hq : 1 < q) (k : ℕ) : (poly q w k).natDegree = q ^ k := by
  rw [poly_eq w (by omega), natDegree_add_eq_left_of_degree_lt (degree_sum_lt w hq k),
    natDegree_X_pow]

/-- The coefficient of `T ^ (q ^ i)` in `F_k` is `a_{k,i}`. -/
theorem coeff_poly (hq : 1 < q) {k i : ℕ} (hi : i ≤ k) :
    (poly q w k).coeff (q ^ i) = coeff q w k i := by
  rw [poly, finsetSum_coeff, sum_eq_single i]
  · rw [coeff_C_mul_X_pow, ite_eq_left rfl]
  · intro j _ hj
    rw [coeff_C_mul_X_pow, ite_eq_right fun h ↦ hj (Nat.pow_right_injective hq h).symm]
  · intro h
    exact absurd (mem_range.2 (Nat.lt_succ_of_le hi)) h

/-- **Invariance of the Dickson coefficients.** A ring endomorphism `σ` of a domain which maps a
set of `q ^ k` zeros of `F_k` onto itself fixes all coefficients of `F_k`. -/
theorem map_coeff_eq [IsDomain S] (hq : 1 < q) (σ : S →+* S) {k : ℕ} (s : Finset S)
    (hs : s.card = q ^ k) (hzero : ∀ v ∈ s, (poly q w k).eval v = 0)
    (hσ : ∀ v ∈ s, ∃ v' ∈ s, σ v' = v) (i : ℕ) : σ (coeff q w k i) = coeff q w k i := by
  rcases lt_or_ge k i with hi | hi
  · rw [coeff_of_lt w (by omega) hi, map_zero]
  set Q := (poly q w k).map σ - poly q w k
  have hQ : Q = ∑ j ∈ range k, C (σ (coeff q w k j) - coeff q w k j) * X ^ q ^ j := by
    simp only [Q, poly, Polynomial.map_sum, Polynomial.map_mul, map_C, Polynomial.map_pow, map_X,
      ← sum_sub_distrib, ← sub_mul, ← C_sub]
    rw [sum_range_succ, coeff_self w (by omega), map_one, sub_self, map_zero, zero_mul,
      add_zero]
  have hQ0 : Q = 0 := by
    refine eq_zero_of_natDegree_lt_card_of_eval_eq_zero' Q s (fun v hv ↦ ?_) ?_
    · obtain ⟨v', hv', rfl⟩ := hσ v hv
      rw [eval_sub, eval_map, eval₂_at_apply, hzero v' hv', hzero _ hv, map_zero, sub_zero]
    · rw [hs, hQ]
      have hpos : 0 < q ^ k := pow_pos (by omega) k
      refine (natDegree_sum_le_of_forall_le _ _ (n := q ^ k - 1) fun j hj ↦ ?_).trans_lt
        (Nat.sub_one_lt hpos.ne')
      exact (natDegree_C_mul_X_pow_le _ _).trans
        (Nat.le_sub_one_of_lt (Nat.pow_lt_pow_right hq (mem_range.1 hj)))
  have h := congrArg (fun P : S[X] ↦ P.coeff (q ^ i)) hQ0
  simp only [Q, coeff_sub, coeff_map, coeff_poly w hq hi, coeff_zero] at h
  exact sub_eq_zero.1 h

/-- **Degrees of the Dickson coefficients.** If every `wⱼ` has degree `1`, then `a_{k,i}` is
homogeneous of degree `q ^ k - q ^ i` for `i ≤ k`. -/
theorem coeff_mem {σ : Type*} [SetLike σ S] [AddSubgroupClass σ S] (𝒜 : ℕ → σ)
    [SetLike.GradedMonoid 𝒜] (hq : 1 ≤ q) (hw : ∀ j, w j ∈ 𝒜 1) {k i : ℕ} (hi : i ≤ k) :
    coeff q w k i ∈ 𝒜 (q ^ k - q ^ i) := by
  have hle {a b : ℕ} (h : a ≤ b) : q ^ a ≤ q ^ b := Nat.pow_le_pow_right hq h
  induction k generalizing i with
  | zero =>
    obtain rfl := Nat.le_zero.1 hi
    simpa [coeff] using SetLike.GradedOne.one_mem (A := 𝒜)
  | succ k ih =>
    -- `F_k(w_k)` has degree `q ^ k`, so `b = F_k(w_k) ^ (q - 1)` has degree `(q - 1) q ^ k`.
    have hE : ∑ j ∈ range (k + 1), coeff q w k j * w k ^ q ^ j ∈ 𝒜 (q ^ k) := by
      refine sum_mem fun j hj ↦ ?_
      have hj : j ≤ k := Nat.lt_succ_iff.1 (mem_range.1 hj)
      have h := SetLike.mul_mem_graded (ih hj) (SetLike.pow_mem_graded (q ^ j) (hw k))
      rwa [smul_eq_mul, mul_one, Nat.sub_add_cancel (hle hj)] at h
    have hb := SetLike.pow_mem_graded (q - 1) hE
    rw [smul_eq_mul] at hb
    -- The term `b a_{k,i}` has degree `q ^ (k + 1) - q ^ i` when `i ≤ k`.
    have hbmul {i : ℕ} (hi : i ≤ k + 1) :
        (∑ j ∈ range (k + 1), coeff q w k j * w k ^ q ^ j) ^ (q - 1) * coeff q w k i ∈
          𝒜 (q ^ (k + 1) - q ^ i) := by
      rcases Nat.lt_or_eq_of_le hi with hi | rfl
      · have h := SetLike.mul_mem_graded hb (ih (Nat.lt_succ_iff.1 hi))
        have hd : (q - 1) * q ^ k + (q ^ k - q ^ i) = q ^ (k + 1) - q ^ i := by
          have := hle (Nat.lt_succ_iff.1 hi)
          zify [this, hle (Nat.le_succ_of_le (Nat.lt_succ_iff.1 hi)), hq]
          ring
        rwa [hd] at h
      · rw [coeff_of_lt w (by omega) (Nat.lt_succ_self k), mul_zero]
        exact zero_mem _
    cases i with
    | zero => exact neg_mem (hbmul (Nat.zero_le _))
    | succ i =>
      refine sub_mem ?_ (hbmul hi)
      have h := SetLike.pow_mem_graded q (ih (Nat.succ_le_succ_iff.1 hi))
      have hd : q * (q ^ k - q ^ i) = q ^ (k + 1) - q ^ (i + 1) := by
        rw [Nat.mul_sub, pow_succ', pow_succ']
      rwa [smul_eq_mul, hd] at h

variable {K : Type*} [Field K] [Fintype K] [Algebra K S]

/-- Raising to the power `q ^ i`, for `q = |K|`, is additive on a `K`-algebra which is a domain.
-/
theorem add_pow_card_pow [IsDomain S] (x y : S) (i : ℕ) :
    (x + y) ^ Fintype.card K ^ i = x ^ Fintype.card K ^ i + y ^ Fintype.card K ^ i := by
  obtain ⟨p, hchar⟩ := CharP.exists K
  obtain ⟨r, hp, hq⟩ := FiniteField.card K p
  have : Fact p.Prime := ⟨hp⟩
  have : CharP S p := charP_of_injective_algebraMap (algebraMap K S).injective p
  rw [hq, ← pow_mul]
  exact add_pow_char_pow ..

/-- A ring endomorphism `x ↦ x ^ q` of a `K`-algebra which is a domain, for `q = |K|`. -/
theorem exists_ringHom_pow_card [IsDomain S] :
    ∃ f : S →+* S, ∀ x, f x = x ^ Fintype.card K := by
  obtain ⟨p, hchar⟩ := CharP.exists K
  obtain ⟨r, hp, hq⟩ := FiniteField.card K p
  have : Fact p.Prime := ⟨hp⟩
  have : CharP S p := charP_of_injective_algebraMap (algebraMap K S).injective p
  exact ⟨iterateFrobenius S p r, fun x ↦ by rw [iterateFrobenius_def, hq]⟩

/-- `F_k` is additive. -/
theorem eval_poly_add [IsDomain S] (k : ℕ) (x y : S) :
    (poly (Fintype.card K) w k).eval (x + y) =
      (poly (Fintype.card K) w k).eval x + (poly (Fintype.card K) w k).eval y := by
  simp only [eval_poly, add_pow_card_pow (K := K), mul_add, sum_add_distrib]

/-- `F_k` is `K`-homogeneous: `F_k(c x) = c F_k(x)` for `c ∈ K`. -/
theorem eval_poly_smul (k : ℕ) (c : K) (x : S) :
    (poly (Fintype.card K) w k).eval (c • x) = c • (poly (Fintype.card K) w k).eval x := by
  simp only [eval_poly, Algebra.smul_def, mul_pow, ← map_pow, FiniteField.pow_card_pow, mul_sum]
  exact sum_congr rfl fun i _ ↦ mul_left_comm _ _ _

/-- The Dickson polynomial `F_k` vanishes on the `K`-span of `w₀, …, w_{k-1}`. -/
theorem eval_poly_eq_zero_of_mem_span [IsDomain S] {k : ℕ} {v : S}
    (hv : v ∈ Submodule.span K (Set.range fun j : Fin k ↦ w j)) :
    (poly (Fintype.card K) w k).eval v = 0 := by
  obtain ⟨f, hf⟩ := exists_ringHom_pow_card (K := K) (S := S)
  induction hv using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨j, rfl⟩ := hx
    exact eval_poly_eq_zero w Fintype.card_ne_zero f hf j.2
  | zero => simp [eval_poly, zero_pow (pow_ne_zero _ Fintype.card_ne_zero)]
  | add x y _ _ hx hy => rw [eval_poly_add, hx, hy, add_zero]
  | smul c x _ hx => rw [eval_poly_smul, hx, smul_zero]

end Dickson

end POLY
