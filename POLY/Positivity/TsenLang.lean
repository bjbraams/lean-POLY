/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import Mathlib.FieldTheory.IsAlgClosed.Basic
public import Mathlib.RingTheory.Localization.FractionRing
public import Mathlib.RingTheory.MvPolynomial.Basic
public import Mathlib.RingTheory.Ideal.Height
public import Mathlib.RingTheory.Nullstellensatz

import Mathlib.Algebra.MvPolynomial.Degrees
import Mathlib.RingTheory.Ideal.KrullsHeightTheorem
import Mathlib.RingTheory.Localization.Integer
import Mathlib.RingTheory.Polynomial.Basic

/-!
# The Tsen–Lang theorem for diagonal quadratic forms

Let `C` be an algebraically closed field. Every diagonal quadratic form in more than `2ⁿ`
variables over the field of rational functions `C(x₁, …, xₙ)` is isotropic. This is the case of
quadratic forms over a purely transcendental extension in the Tsen–Lang theorem.

The proof is the counting argument of Tsen and Lang. Clear denominators, so that the
coefficients `p₁, …, p_m` are polynomials of degree at most `c` in each variable, and look for a
zero `y₁, …, y_m` whose entries have degree at most `s` in each variable. The `m (s + 1)ⁿ`
coefficients of the `yⱼ` are unknowns, and `∑ pⱼ yⱼ²` has at most `(2s + c + 1)ⁿ` coefficients,
each a quadratic polynomial in the unknowns vanishing at the origin. For `m > 2ⁿ` and large `s`
there are more unknowns than equations, and Krull's height theorem gives a nonzero common zero:
if the origin were the only common zero of `r` polynomials in `N` variables over `C`, the
Nullstellensatz would make the ideal of the origin, of height `N`, a minimal prime over an ideal
with `r` generators, so `N ≤ r`.

## Main results

* `POLY.exists_ne_zero_forall_eval_eq_zero_of_card_lt`: over an algebraically closed field,
  polynomials vanishing at the origin, fewer than the variables, have another common zero.
* `POLY.exists_ne_zero_sum_mul_sq_eq_zero`: the polynomial form of Tsen–Lang.
* `POLY.exists_ne_zero_sum_mul_sq_eq_zero_of_isFractionRing`: Tsen–Lang over a fraction field
  of `C[x₁, …, xₙ]`.

Mathlib supplies Krull's height theorem (`Ideal.height_le_card_of_mem_minimalPrimes_span_finset`)
and Hilbert's Nullstellensatz (`MvPolynomial.vanishingIdeal_zeroLocus_eq_radical`).

## References

* J. Bochnak, M. Coste, M.-F. Roy, *Real Algebraic Geometry*, Theorem 6.4.16, p. 120.
* A. Prestel, C. N. Delzell, *Positive Polynomials*, Theorem 3.4.1 and Corollary 3.4.2, p. 68.
* S. Lang, *On quasi algebraic closure*, Ann. of Math. 55 (1952), 373–390.
-/

public section

open MvPolynomial

namespace POLY

variable {K : Type*} [Field K]

/-- The substitution killing the first `k` variables. -/
private noncomputable def killFirst (m k : ℕ) :
    MvPolynomial (Fin m) K →ₐ[K] MvPolynomial (Fin m) K :=
  aeval fun i => if (i : ℕ) < k then 0 else X i

private theorem killFirst_comp (m k : ℕ) :
    (killFirst (K := K) m (k + 1)).comp (killFirst m k) = killFirst m (k + 1) := by
  refine MvPolynomial.algHom_ext fun i => ?_
  simp only [killFirst, AlgHom.comp_apply, aeval_X]
  split_ifs with h1 h2 <;> simp_all
  omega

private theorem le_height_ker_killFirst (m : ℕ) :
    ∀ k ≤ m, (k : ℕ∞) ≤ (RingHom.ker (killFirst (K := K) m k)).height := by
  intro k
  induction k with
  | zero => intro _; simp
  | succ k ih =>
    intro hk
    have hlt : RingHom.ker (killFirst (K := K) m k) < RingHom.ker (killFirst m (k + 1)) := by
      refine lt_of_le_of_ne (fun f hf => ?_) fun h => ?_
      · rw [RingHom.mem_ker] at hf ⊢
        rw [← killFirst_comp, AlgHom.comp_apply]
        simp [hf]
      · have hX : (X ⟨k, by omega⟩ : MvPolynomial (Fin m) K) ∈
            RingHom.ker (killFirst (K := K) m (k + 1)) := by
          simp [killFirst]
        rw [← h] at hX
        simp [killFirst, X_ne_zero] at hX
    have := RingHom.ker_isPrime (killFirst (K := K) m k)
    have := RingHom.ker_isPrime (killFirst (K := K) m (k + 1))
    have := Ideal.height_add_one_le_of_lt_of_isPrime hlt
    calc ((k + 1 : ℕ) : ℕ∞) = (k : ℕ∞) + 1 := by push_cast; rfl
      _ ≤ _ := (add_le_add_left (ih (by omega)) 1).trans this

/-- The ideal of polynomials vanishing at the origin has height at least `m`. -/
theorem le_height_vanishingIdeal_zero (m : ℕ) :
    (m : ℕ∞) ≤ (vanishingIdeal K {(0 : Fin m → K)}).height := by
  refine (le_height_ker_killFirst m m le_rfl).trans (Ideal.height_mono fun f hf => ?_)
  rw [RingHom.mem_ker] at hf
  rw [mem_vanishingIdeal_singleton_iff (k := K) (K := K)]
  have : (aeval (R := K) (0 : Fin m → K)).comp (killFirst m m) = aeval 0 := by
    refine MvPolynomial.algHom_ext fun i => ?_
    simp [killFirst]
  rw [← this, AlgHom.comp_apply]
  simp [hf]

/-- **Krull's height theorem, affine form.** Over an algebraically closed field, `r`
polynomials in `m > r` variables that vanish at the origin have a common zero other than
the origin. -/
theorem exists_ne_zero_forall_eval_eq_zero [IsAlgClosed K] {m r : ℕ} (hrm : r < m)
    (f : Fin r → MvPolynomial (Fin m) K) (hf : ∀ i, eval 0 (f i) = 0) :
    ∃ x : Fin m → K, x ≠ 0 ∧ ∀ i, eval x (f i) = 0 := by
  classical
  by_contra! h
  set s : Finset (MvPolynomial (Fin m) K) := Finset.univ.image f
  set I := Ideal.span (s : Set (MvPolynomial (Fin m) K))
  have hZ : zeroLocus K I = {0} := by
    ext x
    simp only [I, zeroLocus_span, s, Finset.coe_image, Finset.coe_univ, Set.image_univ,
      Set.mem_range, forall_exists_index, forall_apply_eq_imp_iff, Set.mem_ofPred_eq,
      Set.mem_singleton_iff]
    refine ⟨fun hx => ?_, fun hx i => ?_⟩
    · by_contra hx0
      obtain ⟨i, hi⟩ := h x hx0
      exact hi (by simpa [aeval_eq_eval] using hx i)
    · subst hx; simpa [aeval_eq_eval] using hf i
  have hrad : I.radical = vanishingIdeal K {(0 : Fin m → K)} := by
    rw [← vanishingIdeal_zeroLocus_eq_radical (K := K), hZ]
  have hmin : vanishingIdeal K {(0 : Fin m → K)} ∈ I.minimalPrimes := by
    refine ⟨⟨inferInstance, hrad ▸ Ideal.le_radical⟩, fun P hP _ => ?_⟩
    rw [← hrad]
    exact hP.1.radical_le_iff.2 hP.2
  have h1 := Ideal.height_le_card_of_mem_minimalPrimes_span_finset hmin
  have h2 := le_height_vanishingIdeal_zero (K := K) m
  have h3 : s.card ≤ r := Finset.card_image_le.trans (by simp)
  have : (m : ℕ∞) ≤ r := h2.trans (h1.trans (by exact_mod_cast h3))
  exact absurd (by exact_mod_cast this) (not_le.2 hrm)

/-- **Krull's height theorem, affine form**, for finite index types: over an algebraically closed
field, polynomials in the variables `σ` that vanish at the origin, indexed by `ι` with
`card ι < card σ`, have a common zero other than the origin. -/
theorem exists_ne_zero_forall_eval_eq_zero_of_card_lt [IsAlgClosed K] {σ ι : Type*}
    [Fintype σ] [Fintype ι] (h : Fintype.card ι < Fintype.card σ) (f : ι → MvPolynomial σ K)
    (hf : ∀ i, eval 0 (f i) = 0) : ∃ x : σ → K, x ≠ 0 ∧ ∀ i, eval x (f i) = 0 := by
  set e := Fintype.equivFin σ
  set e' := Fintype.equivFin ι
  obtain ⟨x, hx0, hx⟩ := exists_ne_zero_forall_eval_eq_zero h
    (fun i => rename e (f (e'.symm i))) fun i => by
      rw [eval_rename]
      simpa using hf (e'.symm i)
  refine ⟨x ∘ e, fun h0 => hx0 (funext fun i => ?_), fun i => ?_⟩
  · simpa using congrFun h0 (e.symm i)
  · simpa [eval_rename] using hx (e' i)

/-- An elementary estimate: for `2ⁿ < m` there is `t > 0` with `(2t + c)ⁿ < m tⁿ`. -/
private theorem exists_two_mul_add_pow_lt (n c m : ℕ) (hm : 2 ^ n < m) :
    ∃ t : ℕ, 0 < t ∧ (2 * t + c) ^ n < m * t ^ n := by
  set t := n * c * 3 ^ n + c + 1
  have hct : c ≤ t := by omega
  have aux : ∀ k : ℕ, (2 * t + c) ^ k * t ≤ 2 ^ k * t ^ (k + 1) + k * c * 3 ^ k * t ^ k := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      have h23 : 2 ^ k ≤ 3 ^ (k + 1) :=
        (Nat.pow_le_pow_left (by norm_num) k).trans (Nat.pow_le_pow_right (by norm_num) (by omega))
      calc (2 * t + c) ^ (k + 1) * t = (2 * t + c) * ((2 * t + c) ^ k * t) := by ring
        _ ≤ (2 * t + c) * (2 ^ k * t ^ (k + 1) + k * c * 3 ^ k * t ^ k) := by gcongr
        _ = 2 ^ (k + 1) * t ^ (k + 2) + c * 2 ^ k * t ^ (k + 1) +
            k * c * 3 ^ k * t ^ k * (2 * t + c) := by ring
        _ ≤ 2 ^ (k + 1) * t ^ (k + 2) + c * 3 ^ (k + 1) * t ^ (k + 1) +
            k * c * 3 ^ k * t ^ k * (3 * t) := by gcongr; omega
        _ = 2 ^ (k + 1) * t ^ (k + 1 + 1) + (k + 1) * c * 3 ^ (k + 1) * t ^ (k + 1) := by ring
  refine ⟨t, by omega, ?_⟩
  have htn : 0 < t ^ n := pow_pos (by omega) n
  have h1 : n * c * 3 ^ n * t ^ n < t * t ^ n := Nat.mul_lt_mul_of_pos_right (by omega) htn
  have h2 : (2 * t + c) ^ n * t < m * t ^ n * t := by
    calc (2 * t + c) ^ n * t ≤ 2 ^ n * t ^ (n + 1) + n * c * 3 ^ n * t ^ n := aux n
      _ < 2 ^ n * t ^ (n + 1) + t * t ^ n := by omega
      _ = (2 ^ n + 1) * t ^ n * t := by ring
      _ ≤ m * t ^ n * t := by gcongr; omega
  exact Nat.lt_of_mul_lt_mul_right h2


/-- The exponent vector of a point of the box `{0, …, s - 1}ⁿ`. -/
private noncomputable def boxExponent {n s : ℕ} (e : Fin n → Fin s) : Fin n →₀ ℕ :=
  Finsupp.equivFunOnFinite.symm fun k => (e k : ℕ)

private theorem boxExponent_apply {n s : ℕ} (e : Fin n → Fin s) (k : Fin n) :
    boxExponent e k = e k := rfl

private theorem boxExponent_injective {n s : ℕ} :
    Function.Injective (boxExponent (n := n) (s := s)) :=
  fun e e' h => funext fun k => Fin.ext <| by
    simpa [boxExponent_apply] using DFunLike.congr_fun h k

private theorem map_eval_map_C {σ τ : Type*} (y : τ → K) (q : MvPolynomial σ K) :
    map (eval y) (map (C : K →+* MvPolynomial τ K) q) = q := by
  rw [map_map]
  have : (eval y).comp (C : K →+* MvPolynomial τ K) = RingHom.id K := by ext; simp
  rw [this, map_id]

private theorem degreeOf_sum_monomial_le {n s : ℕ} {R : Type*} [CommSemiring R]
    (v : (Fin n → Fin s) → R) (k : Fin n) :
    degreeOf k (∑ e, monomial (boxExponent e) (v e)) ≤ s - 1 := by
  classical
  refine degreeOf_le_iff.2 fun D hD => ?_
  obtain ⟨e, -, he⟩ := Finset.mem_biUnion.1 (support_sum hD)
  rw [Finset.mem_singleton.1 (support_monomial_subset he), boxExponent_apply]
  have := (e k).isLt
  omega

private theorem coeff_sum_monomial {n s : ℕ} {R : Type*} [CommSemiring R]
    (v : (Fin n → Fin s) → R) (e : Fin n → Fin s) :
    (∑ e', monomial (boxExponent e') (v e')).coeff (boxExponent e) = v e := by
  classical
  rw [coeff_sum, Finset.sum_eq_single e]
  · simp
  · intro e' _ he'
    rw [coeff_monomial, ite_eq_right_iff.2 fun h => absurd (boxExponent_injective h) he']
  · simp

/-- **Tsen–Lang for diagonal quadratic forms, polynomial form.** Over an algebraically closed
field `C`, for polynomials `p₁, …, p_m ∈ C[x₁, …, xₙ]` with `m > 2ⁿ`, there are polynomials
`y₁, …, y_m`, not all zero, with `∑ pⱼ yⱼ² = 0`. -/
theorem exists_ne_zero_sum_mul_sq_eq_zero [IsAlgClosed K] {n m : ℕ} (hm : 2 ^ n < m)
    (p : Fin m → MvPolynomial (Fin n) K) :
    ∃ y : Fin m → MvPolynomial (Fin n) K, y ≠ 0 ∧ ∑ j, p j * y j ^ 2 = 0 := by
  classical
  set c := Finset.univ.sup fun jk : Fin m × Fin n => degreeOf jk.2 (p jk.1)
  have hc (j : Fin m) (k : Fin n) : degreeOf k (p j) ≤ c :=
    Finset.le_sup (f := fun jk : Fin m × Fin n => degreeOf jk.2 (p jk.1)) (Finset.mem_univ (j, k))
  obtain ⟨t, ht, hlt⟩ := exists_two_mul_add_pow_lt n c m hm
  obtain ⟨s, rfl⟩ : ∃ s, t = s + 1 := ⟨t - 1, by omega⟩
  let T := Fin m × (Fin n → Fin (s + 1))
  let Y : Fin m → MvPolynomial (Fin n) (MvPolynomial T K) := fun j =>
    ∑ e, monomial (boxExponent e) (X (j, e))
  let Φ : MvPolynomial (Fin n) (MvPolynomial T K) := ∑ j, map C (p j) * Y j ^ 2
  let f : (Fin n → Fin (2 * s + c + 1)) → MvPolynomial T K := fun E => Φ.coeff (boxExponent E)
  have hΦ (y : T → K) : map (eval y) Φ =
      ∑ j, p j * (∑ e, monomial (boxExponent e) (y (j, e))) ^ 2 := by
    simp [Φ, Y, map_sum, map_monomial, map_eval_map_C]
  have hcard : Fintype.card (Fin n → Fin (2 * s + c + 1)) < Fintype.card T := by
    simp only [T, Fintype.card_prod, Fintype.card_fun, Fintype.card_fin]
    calc (2 * s + c + 1) ^ n ≤ (2 * (s + 1) + c) ^ n := Nat.pow_le_pow_left (by omega) n
      _ < m * (s + 1) ^ n := hlt
  obtain ⟨y, hy0, hy⟩ := exists_ne_zero_forall_eval_eq_zero_of_card_lt hcard f fun E => by
    rw [← coeff_map, hΦ]
    simp
  refine ⟨fun j => ∑ e, monomial (boxExponent e) (y (j, e)), fun h0 => hy0 ?_, ?_⟩
  · funext ⟨j, e⟩
    have := congrArg (fun q => q.coeff (boxExponent e)) (congrFun h0 j)
    rw [coeff_sum_monomial (fun e' => y (j, e'))] at this
    simpa using this
  · rw [← hΦ]
    ext D
    rw [AddMonoidAlgebra.coeff_zero, Finsupp.zero_apply]
    by_cases hD : ∀ k, D k ≤ 2 * s + c
    · have hE : D = boxExponent fun k => (⟨D k, by have := hD k; omega⟩ :
          Fin (2 * s + c + 1)) := by
        ext k; rfl
      rw [hE, coeff_map]
      exact hy _
    · push Not at hD
      obtain ⟨k, hk⟩ := hD
      refine notMem_support_iff.1 (notMem_support_of_degreeOf_lt k (lt_of_le_of_lt ?_ hk))
      rw [hΦ]
      refine (degreeOf_sum_le _ _ _).trans (Finset.sup_le fun j _ => ?_)
      refine (degreeOf_mul_le _ _ _).trans ?_
      have h1 := (degreeOf_pow_le k (∑ e, monomial (boxExponent e) (y (j, e))) 2).trans
        (Nat.mul_le_mul_left 2 (degreeOf_sum_monomial_le (fun e => y (j, e)) k))
      have h2 := hc j k
      omega


/-- **Tsen–Lang for diagonal quadratic forms.** Let `C` be algebraically closed and `L` a fraction
field of `C[x₁, …, xₙ]`. Every diagonal quadratic form over `L` in more than `2ⁿ` variables is
isotropic. -/
theorem exists_ne_zero_sum_mul_sq_eq_zero_of_isFractionRing [IsAlgClosed K] {n m : ℕ}
    (hm : 2 ^ n < m) {L : Type*} [Field L] [Algebra (MvPolynomial (Fin n) K) L]
    [IsFractionRing (MvPolynomial (Fin n) K) L] (a : Fin m → L) :
    ∃ z : Fin m → L, z ≠ 0 ∧ ∑ j, a j * z j ^ 2 = 0 := by
  set A := MvPolynomial (Fin n) K
  obtain ⟨b, hb⟩ := IsLocalization.exist_integer_multiples_of_finite (nonZeroDivisors A) a
  choose p hp using hb
  obtain ⟨y, hy0, hy⟩ := exists_ne_zero_sum_mul_sq_eq_zero hm p
  have hinj := IsFractionRing.injective A L
  refine ⟨fun j => algebraMap A L (y j), fun h => hy0 (funext fun j => hinj ?_), ?_⟩
  · simpa using congrFun h j
  · have hb0 : algebraMap A L b ≠ 0 :=
      IsFractionRing.to_map_ne_zero_of_mem_nonZeroDivisors b.2
    refine (mul_eq_zero.1 ?_).resolve_left hb0
    have := congrArg (algebraMap A L) hy
    rw [map_zero, map_sum] at this
    rw [Finset.mul_sum, ← this]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [map_mul, map_pow, hp j, Algebra.smul_def]
    ring

end POLY
