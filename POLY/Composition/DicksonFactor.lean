/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import Mathlib.Algebra.MvPolynomial.Equiv
public import Mathlib.Algebra.Polynomial.Degree.IsMonicOfDegree
public import Mathlib.FieldTheory.RatFunc.IntermediateField
public import Mathlib.RingTheory.AlgebraicIndependent.Transcendental
public import Mathlib.RingTheory.Polynomial.Dickson
public import Mathlib.RingTheory.RootsOfUnity.PrimitiveRoots
public import POLY.Composition.Dickson

/-!
# Factorization of `Dₙ(x, a) - Dₙ(y, a)` for odd `n`

For a field `K` containing a primitive `n`-th root of unity `ζ`, `n = 2m + 1`, the difference
of Dickson polynomials factors as
`Dₙ(x, a) - Dₙ(y, a) = (x - y) ∏_{k=1}^{m} (x² - (ζᵏ + ζ⁻ᵏ) x y + y² + (ζᵏ - ζ⁻ᵏ)² a)`.
The proof substitutes `y = v + a/v` with `v` transcendental over `K`: the roots of the
difference as a polynomial in `x` are then the `n` distinct elements `ζᵏ v + ζ⁻ᵏ a / v`,
by the functional equation `Dₙ(u + a/u, a) = uⁿ + (a/u)ⁿ`.

## Main definitions

* `POLY.Polynomial.dicksonQuadratic a c`: the quadratic `x² - (c + c⁻¹) x y + y² + (c - c⁻¹)² a`.

## Main results

* `POLY.Polynomial.dickson_one_eval_add_of_mul_eq`: `Dₙ(u + w, a) = uⁿ + wⁿ` when `u w = a`.
* `POLY.Polynomial.isMonicOfDegree_dickson_one`: `Dₙ(x, a)` is monic of degree `n ≥ 1`.
* `POLY.Polynomial.coeff_dickson_one_comp_X_add_C_sub_one`,
  `POLY.Polynomial.coeff_dickson_one_comp_X_add_C_sub_two`: the coefficients of `xⁿ⁻¹` and
  `xⁿ⁻²` in `Dₙ(x + b, a)`.
* `POLY.Polynomial.dickson_one_sub_dickson_one_eq_prod`: the factorization above.
* `POLY.Polynomial.exists_dickson_of_map_eq`: descent of the form `α Dₙ(x + b, a) + c` along
  field homomorphisms.

## References

* A. Schinzel, *Polynomials with Special Regard to Reducibility*, Cambridge University Press
  (2000), Theorem 10 (Fried), p. 52, and the factorization of `Dₙ(x, a) - Dₙ(y, a)` used there.
* R. Lidl and H. Niederreiter, *Finite Fields*, 2nd ed., Cambridge University Press (1996),
  (7.8), p. 355.
-/

public section

open Polynomial

namespace POLY

namespace Polynomial

/-- The functional equation of Dickson polynomials: if `u w = a`, then
`Dₙ(u + w, a) = uⁿ + wⁿ` (Lidl–Niederreiter, (7.8), p. 355). -/
theorem dickson_one_eval_add_of_mul_eq {R : Type*} [CommRing R] {a u w : R} (h : u * w = a)
    (n : ℕ) : (dickson 1 a n).eval (u + w) = u ^ n + w ^ n := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    match n with
    | 0 => norm_num [dickson_zero]
    | 1 => simp
    | n + 2 =>
      rw [dickson_add_two]
      simp only [eval_sub, eval_mul, eval_X, eval_C, ih (n + 1) (by omega), ih n (by omega)]
      rw [← h]
      ring

/-- The Dickson polynomial `Dₙ(x, a)` is monic of degree `n` for `n ≥ 1`. -/
theorem isMonicOfDegree_dickson_one {R : Type*} [CommRing R] [Nontrivial R] (a : R) {n : ℕ}
    (hn : n ≠ 0) :
    IsMonicOfDegree (dickson 1 a n) n := by
  rw [← sub_add_cancel (dickson 1 a n) (X ^ n)]
  exact IsMonicOfDegree.add_left ((natDegree_dickson_one_sub_X_pow_le a hn).trans_lt (by omega))
    (isMonicOfDegree_X_pow R n)

/-- The coefficients of a translate: `p(x + b) = ∑ⱼ (∑ₖ pₖ bᵏ⁻ʲ C(k, j)) xʲ`, summed over any
range containing the support of `p`. -/
theorem coeff_comp_X_add_C {R : Type*} [CommRing R] {p : R[X]} {N : ℕ} (hN : p.natDegree < N)
    (b : R) (j : ℕ) :
    (p.comp (X + C b)).coeff j = ∑ k ∈ Finset.range N, p.coeff k * (b ^ (k - j) * k.choose j) := by
  rw [comp_eq_sum_left, Polynomial.sum_over_range' _ (fun _ ↦ by rw [C_0, zero_mul]) N hN,
    finsetSum_coeff]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [coeff_C_mul, coeff_X_add_C_pow]

/-- The coefficient of `x^{n-2}` in `Dₙ(x, a)` is `-n a`, here for `n = q + 3`. -/
theorem coeff_dickson_one_sub_two {R : Type*} [CommRing R] (a : R) (q : ℕ) :
    (dickson 1 a (q + 3)).coeff (q + 1) = -((q + 3 : ℕ) * a) := by
  rw [dickson_one_eq_sum_range a (by omega), finsetSum_coeff,
    Finset.sum_eq_single 1 (fun i _ hi ↦ ?_) (fun h ↦ absurd (Finset.mem_range.2 (by omega)) h)]
  · have h := sub_mul_dicksonCoeff (n := q + 3) (i := 1) (by omega)
    rw [show q + 3 - 1 = q + 2 by omega, Nat.choose_one_right] at h
    have h' : dicksonCoeff (q + 3) 1 = q + 3 :=
      Nat.eq_of_mul_eq_mul_left (by omega : 0 < q + 2) (h.trans (Nat.mul_comm _ _))
    simp only [coeff_C_mul_X_pow, show q + 3 - 2 * 1 = q + 1 by omega, ↓reduceIte, pow_one,
      mul_neg, h']
  · rw [coeff_C_mul_X_pow, ite_eq_right_iff]
    exact fun h ↦ absurd h (by omega)

/-- The coefficient of `x^{n-1}` in `Dₙ(x + b, a)` is `n b`, here for `n = q + 3`. -/
theorem coeff_dickson_one_comp_X_add_C_sub_one {R : Type*} [CommRing R] [Nontrivial R]
    (a b : R) (q : ℕ) :
    ((dickson 1 a (q + 3)).comp (X + C b)).coeff (q + 2) = (q + 3 : ℕ) * b := by
  have hD := isMonicOfDegree_dickson_one a (n := q + 3) (by omega)
  have h1 : (dickson 1 a (q + 3)).coeff (q + 3) = 1 := by
    have := hD.leadingCoeff_eq
    rwa [leadingCoeff, hD.natDegree_eq] at this
  rw [coeff_comp_X_add_C (N := q + 4) (by rw [hD.natDegree_eq]; omega), Finset.sum_range_succ,
    Finset.sum_range_succ, Finset.sum_eq_zero fun k hk ↦ ?_]
  · rw [coeff_dickson_one_eq_zero_of_odd a ⟨q + 2, by ring⟩, h1,
      show q + 3 - (q + 2) = 1 by omega, Nat.choose_succ_self_right]
    push_cast
    ring
  · rw [Nat.choose_eq_zero_of_lt (by simpa using hk)]
    simp

/-- The coefficient of `x^{n-2}` in `Dₙ(x + b, a)` is `C(n, 2) b² - n a`, here for `n = q + 3`.
-/
theorem coeff_dickson_one_comp_X_add_C_sub_two {R : Type*} [CommRing R] [Nontrivial R]
    (a b : R) (q : ℕ) :
    ((dickson 1 a (q + 3)).comp (X + C b)).coeff (q + 1) =
      ((q + 3).choose 2 : ℕ) * b ^ 2 - (q + 3 : ℕ) * a := by
  have hD := isMonicOfDegree_dickson_one a (n := q + 3) (by omega)
  have h1 : (dickson 1 a (q + 3)).coeff (q + 3) = 1 := by
    have := hD.leadingCoeff_eq
    rwa [leadingCoeff, hD.natDegree_eq] at this
  rw [coeff_comp_X_add_C (N := q + 4) (by rw [hD.natDegree_eq]; omega), Finset.sum_range_succ,
    Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_eq_zero fun k hk ↦ ?_]
  · rw [coeff_dickson_one_sub_two, coeff_dickson_one_eq_zero_of_odd a ⟨q + 2, by ring⟩,
      h1, show q + 3 - (q + 1) = 2 by omega,
      Nat.choose_symm_of_eq_add (show q + 3 = q + 1 + 2 by omega), Nat.sub_self, Nat.choose_self]
    push_cast
    ring
  · rw [Nat.choose_eq_zero_of_lt (by simpa using hk)]
    simp

variable {K : Type*} [Field K]

/-- **Descent of the Dickson form.** Let `φ : K → L` be a homomorphism of fields, `n = q + 3`
with `n ≠ 0` in `K`, and `f ∈ K[x]`. If `f^φ = α Dₙ(x + b, a) + c` over `L`
with `α ≠ 0`, then `f = α' Dₙ(x + b', a') + c'` over `K` with `φ` mapping `α', a', b', c'` to
`α, a, b, c`: the
coefficients of `xⁿ`, `xⁿ⁻¹` and `xⁿ⁻²` determine `α`, `b` and `a` rationally. -/
theorem exists_dickson_of_map_eq {L : Type*} [Field L] (φ : K →+* L) {f : K[X]} {q : ℕ}
    (hq : ((q + 3 : ℕ) : K) ≠ 0) {α a b c : L} (hα : α ≠ 0)
    (h : f.map φ = C α * (dickson 1 a (q + 3)).comp (X + C b) + C c) :
    ∃ α' a' b' c' : K, α' ≠ 0 ∧ φ α' = α ∧ φ a' = a ∧ φ b' = b ∧ φ c' = c ∧
      f = C α' * (dickson 1 a' (q + 3)).comp (X + C b') + C c' := by
  have hcoeff : ∀ j, j ≠ 0 →
      φ (f.coeff j) = α * ((dickson 1 a (q + 3)).comp (X + C b)).coeff j := by
    intro j hj
    rw [← coeff_map, h, coeff_add, coeff_C_mul, coeff_C_of_ne_zero hj, add_zero]
  have hD := ((isMonicOfDegree_dickson_one a (n := q + 3) (by omega)).comp one_ne_zero
    (isMonicOfDegree_X_add_one b))
  rw [mul_one] at hD
  have h0 : φ (f.coeff (q + 3)) = α := by
    have := hD.leadingCoeff_eq
    rw [leadingCoeff, hD.natDegree_eq] at this
    rw [hcoeff _ (by omega), this, mul_one]
  have h1 := hcoeff (q + 2) (by omega)
  have h2 := hcoeff (q + 1) (by omega)
  rw [coeff_dickson_one_comp_X_add_C_sub_one] at h1
  rw [coeff_dickson_one_comp_X_add_C_sub_two] at h2
  have hqL : ((q + 3 : ℕ) : L) ≠ 0 := by rwa [← map_natCast φ, _root_.map_ne_zero]
  set α' := f.coeff (q + 3)
  have hα' : α' ≠ 0 := fun h' ↦ hα (by rw [← h0, h', map_zero])
  set b' := f.coeff (q + 2) / ((q + 3 : ℕ) * α')
  set a' := (((q + 3).choose 2 : ℕ) * b' ^ 2 - f.coeff (q + 1) / α') / (q + 3 : ℕ)
  have hb : φ b' = b := by
    simp only [b', map_div₀, map_mul, map_natCast, h0, h1]
    field_simp
  have ha : φ a' = a := by
    simp only [a', map_div₀, map_sub, map_mul, map_pow, map_natCast, hb, h0, h2]
    field_simp
    ring
  have hmap : (C α' * (dickson 1 a' (q + 3)).comp (X + C b')).map φ =
      C α * (dickson 1 a (q + 3)).comp (X + C b) := by
    rw [Polynomial.map_mul, map_C, h0, Polynomial.map_comp, map_dickson, ha, Polynomial.map_add,
      map_X, map_C, hb]
  have hc : φ ((f - C α' * (dickson 1 a' (q + 3)).comp (X + C b')).coeff 0) = c := by
    rw [← coeff_map, Polynomial.map_sub, hmap, h, add_sub_cancel_left, coeff_C_zero]
  refine ⟨α', a', b', (f - C α' * (dickson 1 a' (q + 3)).comp (X + C b')).coeff 0, hα', h0, ha,
    hb, hc, map_injective φ φ.injective ?_⟩
  rw [Polynomial.map_add, hmap, map_C, hc, h]

/-- The quadratic `x² - (c + c⁻¹) x y + y² + (c - c⁻¹)² a` in `K[x, y]`. For a primitive
`n`-th root of unity `ζ`, `n = 2m + 1`, the products of these quadratics for `c = ζᵏ`,
`1 ≤ k ≤ m`, form the separated difference of the Dickson polynomial `Dₙ(x, a)`. -/
noncomputable def dicksonQuadratic (a c : K) : MvPolynomial (Fin 2) K :=
  MvPolynomial.X 0 ^ 2 - MvPolynomial.C (c + c⁻¹) * MvPolynomial.X 0 * MvPolynomial.X 1 +
    MvPolynomial.X 1 ^ 2 + MvPolynomial.C ((c - c⁻¹) ^ 2 * a)

/-- The defining formula of `dicksonQuadratic`. -/
theorem dicksonQuadratic_def (a c : K) :
    dicksonQuadratic a c =
      MvPolynomial.X 0 ^ 2 - MvPolynomial.C (c + c⁻¹) * MvPolynomial.X 0 * MvPolynomial.X 1 +
        MvPolynomial.X 1 ^ 2 + MvPolynomial.C ((c - c⁻¹) ^ 2 * a) := by
  rw [dicksonQuadratic]

/-- The element `v + a / v` of `K(v)` is transcendental over `K`. -/
theorem transcendental_X_add_C_mul_X_inv (a : K) :
    Transcendental K (RatFunc.X + RatFunc.C a * RatFunc.X⁻¹ : RatFunc K) := by
  refine RatFunc.transcendental_of_ne_C _ fun ⟨c, hc⟩ ↦ ?_
  have h : (RatFunc.X : RatFunc K) ^ 2 + RatFunc.C a = RatFunc.C c * RatFunc.X := by
    rw [← hc]
    field_simp [RatFunc.X_ne_zero]
  rw [← RatFunc.algebraMap_X, ← RatFunc.algebraMap_C, ← RatFunc.algebraMap_C, ← map_pow,
    ← map_add, ← map_mul, (RatFunc.algebraMap_injective K).eq_iff] at h
  have := congrArg (fun p : K[X] ↦ p.coeff 2) h
  simp at this

/-- Evaluation `x ↦ X`, `y ↦ w` from `K[x, y]` to `E[X]` is injective when `w` is
transcendental over `K`. -/
theorem injective_aeval_X_C {E : Type*} [CommRing E] [Algebra K E] {w : E}
    (hw : Transcendental K w) :
    Function.Injective (MvPolynomial.aeval (R := K) ![(X : E[X]), C w]) := by
  have hinj : Function.Injective (MvPolynomial.aeval (R := K) fun _ : Fin 1 ↦ w) :=
    algebraicIndependent_iff_injective_aeval.1 (algebraicIndependent_unique_type_iff.2 hw)
  have key : MvPolynomial.aeval (R := K) ![(X : E[X]), C w] =
      (Polynomial.mapAlgHom (MvPolynomial.aeval (R := K) fun _ : Fin 1 ↦ w)).comp
        (MvPolynomial.finSuccEquiv K 1).toAlgHom := by
    refine MvPolynomial.algHom_ext fun i ↦ Fin.cases ?_ (fun j ↦ ?_) i
    · simp [MvPolynomial.finSuccEquiv_X_zero]
    · simp [MvPolynomial.finSuccEquiv_X_succ]
  rw [key]
  exact (Polynomial.map_injective _ hinj).comp (MvPolynomial.finSuccEquiv K 1).injective

section Roots

variable {E : Type*} [Field E] [Algebra K E]

/-- For `v ≠ 0` and `c ≠ 0`, substituting `y = v + a/v` factors the quadratic
`x² - (c + c⁻¹) x y + y² + (c - c⁻¹)² a` into linear factors in `x`, with roots
`c v + c⁻¹ a / v` and `c⁻¹ v + c a / v`. -/
theorem aeval_dicksonQuadratic {v : E} (hv : v ≠ 0) (a : K) {c : K} (hc : c ≠ 0) :
    MvPolynomial.aeval (R := K) ![(X : E[X]), C (v + algebraMap K E a * v⁻¹)]
        (dicksonQuadratic a c) =
      (X - C (algebraMap K E c * v + algebraMap K E (c⁻¹ * a) * v⁻¹)) *
        (X - C (algebraMap K E c⁻¹ * v + algebraMap K E (c * a) * v⁻¹)) := by
  have hc' : algebraMap K E c ≠ 0 := (_root_.map_ne_zero _).2 hc
  have e1 : algebraMap K E c * v + algebraMap K E (c⁻¹ * a) * v⁻¹ +
      (algebraMap K E c⁻¹ * v + algebraMap K E (c * a) * v⁻¹) =
      algebraMap K E (c + c⁻¹) * (v + algebraMap K E a * v⁻¹) := by
    simp only [map_add, map_mul, map_inv₀]
    ring
  have e2 : (algebraMap K E c * v + algebraMap K E (c⁻¹ * a) * v⁻¹) *
      (algebraMap K E c⁻¹ * v + algebraMap K E (c * a) * v⁻¹) =
      (v + algebraMap K E a * v⁻¹) ^ 2 + algebraMap K E ((c - c⁻¹) ^ 2 * a) := by
    simp only [map_mul, map_inv₀, map_sub, map_pow]
    field_simp
    ring
  have hC : ∀ k : K, (algebraMap K E[X] k) = C (algebraMap K E k) := fun _ ↦ rfl
  calc _ = X ^ 2 - C (algebraMap K E (c + c⁻¹) * (v + algebraMap K E a * v⁻¹)) * X +
        C ((v + algebraMap K E a * v⁻¹) ^ 2 + algebraMap K E ((c - c⁻¹) ^ 2 * a)) := by
        simp only [dicksonQuadratic, map_add, map_sub, map_mul, map_pow, MvPolynomial.aeval_X,
          MvPolynomial.aeval_C, hC, Matrix.cons_val_zero, Matrix.cons_val_one]
        ring
    _ = _ := by
        rw [← e1, ← e2]
        simp only [map_add, map_mul]
        ring

/-- In `K(v)`, the element `v²` is not a constant. -/
theorem X_sq_ne_algebraMap (e : K) : (RatFunc.X : RatFunc K) ^ 2 ≠ algebraMap K _ e := by
  rw [RatFunc.algebraMap_eq_C, ← RatFunc.algebraMap_X, ← RatFunc.algebraMap_C, ← map_pow, Ne,
    (RatFunc.algebraMap_injective K).eq_iff]
  intro h
  have := congrArg (fun p : K[X] ↦ p.coeff 2) h
  simp at this

/-- The elements `c v + c⁻¹ a / v` of `K(v)` are pairwise distinct for distinct `c ≠ 0`. -/
theorem eq_of_mul_X_add_mul_X_inv_eq (a : K) {c d : K}
    (h : algebraMap K _ c * RatFunc.X + algebraMap K _ (c⁻¹ * a) * RatFunc.X⁻¹ =
      algebraMap K (RatFunc K) d * RatFunc.X + algebraMap K _ (d⁻¹ * a) * RatFunc.X⁻¹) :
    c = d := by
  by_contra hcd
  have hX : (RatFunc.X : RatFunc K) * RatFunc.X⁻¹ = 1 := mul_inv_cancel₀ RatFunc.X_ne_zero
  have h2 : (algebraMap K (RatFunc K) c - algebraMap K _ d) * RatFunc.X ^ 2 =
      algebraMap K _ (d⁻¹ * a) - algebraMap K _ (c⁻¹ * a) := by
    linear_combination RatFunc.X * h -
      (algebraMap K (RatFunc K) (c⁻¹ * a) - algebraMap K _ (d⁻¹ * a)) * hX
  have hne : algebraMap K (RatFunc K) c - algebraMap K _ d ≠ 0 := by
    rwa [← map_sub, Ne, map_eq_zero_iff _ (algebraMap K (RatFunc K)).injective, sub_eq_zero]
  refine X_sq_ne_algebraMap ((d⁻¹ * a - c⁻¹ * a) / (c - d)) ?_
  rw [map_div₀, map_sub, map_sub, eq_div_iff hne]
  linear_combination h2

/-- A product of monic polynomials of degree `d` over a finite set `s` is monic of degree
`d · #s`. -/
theorem isMonicOfDegree_prod {R ι : Type*} [CommRing R] (s : Finset ι) (f : ι → R[X]) {d : ℕ}
    (h : ∀ i ∈ s, IsMonicOfDegree (f i) d) : IsMonicOfDegree (∏ i ∈ s, f i) (d * s.card) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    rw [Finset.prod_insert hi, Finset.card_insert_of_notMem hi, mul_add_one, add_comm]
    exact (h i (Finset.mem_insert_self i s)).mul
      (ih fun j hj ↦ h j (Finset.mem_insert_of_mem hj))

/-- **Factorization of `Dₙ(x, a) - Dₙ(y, a)`.** If `ζ` is a primitive `n`-th root of unity in
the field `K`, `n = 2m + 1`, then
`Dₙ(x, a) - Dₙ(y, a) = (x - y) ∏_{k=1}^{m} (x² - (ζᵏ + ζ⁻ᵏ) x y + y² + (ζᵏ - ζ⁻ᵏ)² a)`. -/
theorem dickson_one_sub_dickson_one_eq_prod (a : K) {ζ : K} {m : ℕ}
    (hζ : IsPrimitiveRoot ζ (2 * m + 1)) :
    (dickson 1 a (2 * m + 1)).eval₂ MvPolynomial.C (MvPolynomial.X 0) -
        (dickson 1 a (2 * m + 1)).eval₂ MvPolynomial.C (MvPolynomial.X 1) =
      (MvPolynomial.X 0 - MvPolynomial.X 1) *
        ∏ k ∈ Finset.Icc 1 m, dicksonQuadratic a (ζ ^ k) := by
  have hζ0 : ζ ≠ 0 := hζ.ne_zero (by omega)
  obtain ⟨n, hn⟩ : ∃ n, n = 2 * m + 1 := ⟨_, rfl⟩
  rw [← hn] at hζ ⊢
  have hv : (RatFunc.X : RatFunc K) ≠ 0 := RatFunc.X_ne_zero
  obtain ⟨w, hw⟩ : ∃ w : RatFunc K, w = RatFunc.X + algebraMap K _ a * RatFunc.X⁻¹ := ⟨_, rfl⟩
  obtain ⟨r, hr⟩ : ∃ r : K → RatFunc K,
      ∀ c, r c = algebraMap K _ c * RatFunc.X + algebraMap K _ (c⁻¹ * a) * RatFunc.X⁻¹ :=
    ⟨_, fun _ ↦ rfl⟩
  have hwt : Transcendental K w := by
    rw [hw, RatFunc.algebraMap_eq_C]
    exact transcendental_X_add_C_mul_X_inv a
  set D := dickson 1 (algebraMap K (RatFunc K) a) n with hD
  refine injective_aeval_X_C hwt ?_
  have hL : MvPolynomial.aeval (R := K) ![(X : (RatFunc K)[X]), C w]
      ((dickson 1 a n).eval₂ MvPolynomial.C (MvPolynomial.X 0) -
        (dickson 1 a n).eval₂ MvPolynomial.C (MvPolynomial.X 1)) = D - C (D.eval w) := by
    have e : ∀ x : MvPolynomial (Fin 2) K,
        (dickson 1 a n).eval₂ MvPolynomial.C x = aeval x (dickson 1 a n) := fun _ ↦ rfl
    rw [map_sub, e, e, ← aeval_algHom_apply, ← aeval_algHom_apply, MvPolynomial.aeval_X,
      MvPolynomial.aeval_X, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_zero,
      aeval_X_left_eq_map, map_dickson, ← algebraMap_eq, aeval_algebraMap_apply, algebraMap_eq,
      aeval_def, ← eval_map, map_dickson, ← hD]
  have hR : MvPolynomial.aeval (R := K) ![(X : (RatFunc K)[X]), C w]
      ((MvPolynomial.X 0 - MvPolynomial.X 1) * ∏ k ∈ Finset.Icc 1 m, dicksonQuadratic a (ζ ^ k)) =
      (X - C w) * ∏ k ∈ Finset.Icc 1 m, (X - C (r (ζ ^ k))) * (X - C (r (ζ ^ k)⁻¹)) := by
    rw [map_mul, map_sub, MvPolynomial.aeval_X, MvPolynomial.aeval_X, map_prod,
      Matrix.cons_val_zero, Matrix.cons_val_one]
    refine congrArg _ (Finset.prod_congr rfl fun k _ ↦ ?_)
    rw [hw, aeval_dicksonQuadratic hv a (pow_ne_zero k hζ0), hr, hr, inv_inv]
  have hDr : ∀ c : K, c ≠ 0 → c ^ n = 1 → D.eval (r c) = D.eval w := by
    intro c hc hcn
    have h1 : algebraMap K (RatFunc K) c * RatFunc.X * (algebraMap K _ (c⁻¹ * a) * RatFunc.X⁻¹) =
        algebraMap K _ a := by
      have : algebraMap K (RatFunc K) c ≠ 0 := (_root_.map_ne_zero _).2 hc
      rw [map_mul, map_inv₀]
      field_simp
    have h2 : RatFunc.X * (algebraMap K (RatFunc K) a * RatFunc.X⁻¹) = algebraMap K _ a := by
      field_simp
    rw [hr, hw, hD, dickson_one_eval_add_of_mul_eq h1, dickson_one_eval_add_of_mul_eq h2]
    simp only [mul_pow, ← map_pow, inv_pow, hcn, inv_one, map_one, one_mul]
  have hRr : ∀ j < n, ((X - C w) *
      ∏ k ∈ Finset.Icc 1 m, (X - C (r (ζ ^ k))) * (X - C (r (ζ ^ k)⁻¹))).eval (r (ζ ^ j)) = 0 := by
    intro j hj
    rw [eval_mul, eval_prod]
    rcases Nat.eq_zero_or_pos j with rfl | hj0
    · refine mul_eq_zero_of_left ?_ _
      rw [eval_sub, eval_X, eval_C, hr, hw, pow_zero, inv_one, one_mul, map_one, one_mul,
        sub_self]
    refine mul_eq_zero_of_right _ ?_
    rcases le_or_gt j m with hjm | hjm
    · refine Finset.prod_eq_zero (i := j) (Finset.mem_Icc.2 ⟨hj0, hjm⟩) ?_
      rw [eval_mul, eval_sub, eval_X, eval_C, sub_self, zero_mul]
    · have h : ζ ^ j * ζ ^ (n - j) = 1 := by
        rw [← pow_add, Nat.add_sub_cancel' hj.le, hζ.pow_eq_one]
      rw [eq_inv_of_mul_eq_one_left h]
      refine Finset.prod_eq_zero (i := n - j) (Finset.mem_Icc.2 ⟨by omega, by omega⟩) ?_
      rw [eval_mul]
      refine mul_eq_zero_of_right _ ?_
      rw [eval_sub, eval_X, eval_C, sub_self]
  have hdeg : IsMonicOfDegree ((X - C w) *
      ∏ k ∈ Finset.Icc 1 m, (X - C (r (ζ ^ k))) * (X - C (r (ζ ^ k)⁻¹))) n := by
    have e : 1 + (1 + 1) * (Finset.Icc 1 m).card = n := by
      rw [Nat.card_Icc]
      omega
    exact e ▸ (isMonicOfDegree_X_sub_one w).mul (isMonicOfDegree_prod _ _ fun k _ ↦
      (isMonicOfDegree_X_sub_one _).mul (isMonicOfDegree_X_sub_one _))
  rw [hL, hR, ← sub_eq_zero]
  refine eq_zero_of_natDegree_lt_card_of_eval_eq_zero _ (f := fun j : Fin n ↦ r (ζ ^ (j : ℕ)))
    (fun i j hij ↦ Fin.ext (hζ.pow_inj i.2 j.2 (eq_of_mul_X_add_mul_X_inv_eq a ?_)))
    (fun j ↦ ?_) ?_
  · simpa only [hr] using hij
  · rw [eval_sub, hRr j j.2, eval_sub, eval_C, sub_zero, hDr _ (pow_ne_zero _ hζ0)
      (by rw [← pow_mul, mul_comm, pow_mul, hζ.pow_eq_one, one_pow]), sub_self]
  · rw [Fintype.card_fin]
    exact ((isMonicOfDegree_dickson_one _ (by omega)).sub
      ((natDegree_C _).trans_lt (by omega))).natDegree_sub_lt (by omega) hdeg

end Roots

end Polynomial

end POLY
