/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import Mathlib.Algebra.MvPolynomial.Equiv
public import Mathlib.LinearAlgebra.Matrix.Adjugate
import Mathlib.Algebra.EuclideanDomain.Field
import Mathlib.Tactic.LinearCombination
import POLY.Groebner.MonicDivision

/-!
# The reduction step of Hermann's method

Let `A` be an `r × k` matrix over `K[x₀, …, xₙ]` with entries of total degree at most `d`, and
suppose that the `r × r` minor `Δ` on the columns `c` is monic in `x₀` with respect to total
degree: the coefficient of `x₀ ^ e`, `e = deg Δ`, is nonzero. Let `A y = b` be solvable.

Divide `b` and the products `x₀ ^ s A_{ij}`, `s < e`, by `Δ`, with remainders `ρ_b` and `ρ_{ijs}`
of degree less than `e` in `x₀`. Every solution `y` can be reduced modulo `Δ`, and the uniqueness
of remainders turns `A y = b` into `ρ_b = ∑ v_{js} ρ_{js}` with `v_{js} ∈ K[x₁, …, xₙ]`. Comparing
coefficients of `x₀ ^ t`, `t < e`, this is a linear system over `K[x₁, …, xₙ]` with `r e` equations,
entries of degree at most `d + e`, and right-hand side of degree at most `deg b`. Conversely, a
solution `v` of that system gives the solution `y = ∑ₛ x₀ ˢ v_{·s} + adj(A_c) h` of `A y = b`,
where `b - A (∑ₛ x₀ ˢ v_{·s}) = Δ h`. This is the inductive step in the proof of Hermann's degree
bound (G. Hermann, 1926; A. Seidenberg, *Constructions in algebra*, 1974).

## Main results

* `POLY.MvPolynomial.exists_solution_of_coeff_single_det_ne_zero`: the reduction step, with the
  solvability of the reduced system taken as a hypothesis on degree-bounded solutions.
-/

public section

namespace POLY

open _root_.MvPolynomial Finsupp Matrix

namespace MvPolynomial

variable {K : Type*} [Field K] {n : ℕ}

/-- Polynomials in `x₁, …, xₙ` are constants for `finSuccEquiv`. -/
theorem finSuccEquiv_rename_succ (v : MvPolynomial (Fin n) K) :
    finSuccEquiv K n (rename Fin.succ v) = Polynomial.C v := by
  induction v using MvPolynomial.induction_on with
  | C a => simp [finSuccEquiv_apply]
  | add p q hp hq => simp [hp, hq]
  | mul_X p i hp => simp [hp, finSuccEquiv_X_succ]

/-- Coefficients of `x₀ ^ t` of a `K[x₁, …, xₙ]`-linear combination. -/
theorem coeff_finSuccEquiv_sum_rename_mul {ι : Type*} [Fintype ι]
    (v : ι → MvPolynomial (Fin n) K) (q : ι → MvPolynomial (Fin (n + 1)) K) (t : ℕ) :
    (finSuccEquiv K n (∑ p, rename Fin.succ (v p) * q p)).coeff t =
      ∑ p, v p * (finSuccEquiv K n (q p)).coeff t := by
  simp [map_sum, finSuccEquiv_rename_succ]

/-- A polynomial of degree less than `e` in `x₀` is the sum of its first `e` terms in `x₀`. -/
theorem eq_sum_X_zero_pow_mul {p : MvPolynomial (Fin (n + 1)) K} {e : ℕ}
    (hp : ∀ t, e ≤ t → (finSuccEquiv K n p).coeff t = 0) :
    p = ∑ s : Fin e, X 0 ^ (s : ℕ) * rename Fin.succ ((finSuccEquiv K n p).coeff s) := by
  apply (finSuccEquiv K n).injective
  conv_lhs => rw [Polynomial.eq_sum_fin_of_coeff_eq_zero hp]
  rw [map_sum]
  refine Finset.sum_congr rfl fun s _ ↦ ?_
  rw [map_mul, map_pow, finSuccEquiv_X_zero, finSuccEquiv_rename_succ, mul_comm]

/-- For polynomials of degree less than `e` in `x₀`, a `K[x₁, …, xₙ]`-linear relation amounts to
the relations between the coefficients of `x₀ ^ t`, `t < e`. -/
theorem eq_sum_rename_mul_iff {ι : Type*} [Fintype ι] {e : ℕ} {p : MvPolynomial (Fin (n + 1)) K}
    {q : ι → MvPolynomial (Fin (n + 1)) K} (v : ι → MvPolynomial (Fin n) K)
    (hp : ∀ t, e ≤ t → (finSuccEquiv K n p).coeff t = 0)
    (hq : ∀ i t, e ≤ t → (finSuccEquiv K n (q i)).coeff t = 0) :
    p = ∑ i, rename Fin.succ (v i) * q i ↔
      ∀ t : Fin e, ∑ i, (finSuccEquiv K n (q i)).coeff t * v i = (finSuccEquiv K n p).coeff t := by
  constructor
  · intro h t
    rw [h, coeff_finSuccEquiv_sum_rename_mul]
    simp [mul_comm]
  · intro h
    refine (finSuccEquiv K n).injective ?_
    ext1
    ext1 t
    rw [coeff_finSuccEquiv_sum_rename_mul]
    rcases lt_or_ge t e with ht | ht
    · rw [← h ⟨t, ht⟩]; simp [mul_comm]
    · simp [hp t ht, hq _ t ht]

variable {κ : Type*} [Fintype κ]

/-- **Reduction modulo `Δ`.** With the remainders `ρ_{ijs}` of `x₀ ^ s A_{ij}` and `ρ_b` of `b`
modulo `Δ`, a solvable system `A y = b` yields a `K[x₁, …, xₙ]`-linear relation
`ρ_b = ∑ v_{js} ρ_{js}`. -/
theorem exists_eq_sum_rename_mul_of_mulVec_eq {ι : Type*} [Fintype ι]
    {Δ : MvPolynomial (Fin (n + 1)) K} (hΔ : Δ.coeff (single 0 Δ.totalDegree) ≠ 0)
    {A : Matrix ι κ (MvPolynomial (Fin (n + 1)) K)} {b : ι → MvPolynomial (Fin (n + 1)) K}
    {w ρ : ι → κ → Fin Δ.totalDegree → MvPolynomial (Fin (n + 1)) K}
    {g ρb : ι → MvPolynomial (Fin (n + 1)) K}
    (hρ : ∀ i j (s : Fin Δ.totalDegree), X 0 ^ (s : ℕ) * A i j = w i j s * Δ + ρ i j s)
    (hρlow : ∀ i j s t, Δ.totalDegree ≤ t → (finSuccEquiv K n (ρ i j s)).coeff t = 0)
    (hg : ∀ i, b i = g i * Δ + ρb i)
    (hglow : ∀ i t, Δ.totalDegree ≤ t → (finSuccEquiv K n (ρb i)).coeff t = 0)
    (hsolv : ∃ y, A *ᵥ y = b) :
    ∃ v : κ × Fin Δ.totalDegree → MvPolynomial (Fin n) K,
      ∀ i, ρb i = ∑ p, rename Fin.succ (v p) * ρ i p.1 p.2 := by
  obtain ⟨y, hy⟩ := hsolv
  choose u y' hdiv _ _ hlow using fun j ↦ exists_eq_mul_add_of_coeff_single_ne_zero hΔ (y j)
  have hlow' : ∀ j t, Δ.totalDegree ≤ t → (finSuccEquiv K n (y' j)).coeff t = 0 := fun j ↦
    (coeff_finSuccEquiv_eq_zero_iff _ _).mpr (hlow j)
  set v : κ × Fin Δ.totalDegree → MvPolynomial (Fin n) K :=
    fun p ↦ (finSuccEquiv K n (y' p.1)).coeff p.2
  refine ⟨v, fun i ↦ ?_⟩
  have hsum : ∑ p, rename Fin.succ (v p) * ρ i p.1 p.2 =
      b i - (∑ j, A i j * u j + ∑ p, rename Fin.succ (v p) * w i p.1 p.2) * Δ := by
    have h1 : ∀ j, A i j * y j = A i j * u j * Δ +
        ∑ s, rename Fin.succ (v (j, s)) * (w i j s * Δ + ρ i j s) := fun j ↦ by
      rw [hdiv j, eq_sum_X_zero_pow_mul (hlow' j), mul_add, Finset.mul_sum]
      congr 1
      · ring
      refine Finset.sum_congr rfl fun s _ ↦ ?_
      rw [← hρ i j s]
      ring
    have h2 : b i = ∑ j, A i j * y j := by rw [← hy]; rfl
    rw [h2, Finset.sum_congr rfl fun j _ ↦ h1 j]
    simp only [Fintype.sum_prod_type, Finset.sum_add_distrib, mul_add, add_mul, Finset.sum_mul,
      mul_assoc]
    ring
  set H := ∑ j, A i j * u j + ∑ p, rename Fin.succ (v p) * w i p.1 p.2 - g i
  have hH : H = 0 := by
    refine eq_zero_of_coeff_finSuccEquiv_mul hΔ fun t ht ↦ ?_
    have : H * Δ = ρb i - ∑ p, rename Fin.succ (v p) * ρ i p.1 p.2 := by
      rw [hsum, hg i]; ring
    rw [this, map_sub, Polynomial.coeff_sub, coeff_finSuccEquiv_sum_rename_mul, hglow i t ht]
    simp [hρlow _ _ _ t ht]
  have : ρb i - ∑ p, rename Fin.succ (v p) * ρ i p.1 p.2 = 0 := by
    rw [hsum, hg i]
    linear_combination Δ * hH
  exact (sub_eq_zero.mp this)

/-- The coefficients in `x₀` of a polynomial have at most its total degree. -/
theorem totalDegree_coeff_finSuccEquiv_le_totalDegree (p : MvPolynomial (Fin (n + 1)) K) (t : ℕ) :
    ((finSuccEquiv K n p).coeff t).totalDegree ≤ p.totalDegree := by
  rcases eq_or_ne ((finSuccEquiv K n p).coeff t) 0 with h | h
  · rw [h, totalDegree_zero]; exact Nat.zero_le _
  · have := totalDegree_coeff_finSuccEquiv_add_le p t h
    omega

/-- **Assembly.** If `x₀ ^ s A_{ij} = w_{ijs} Δ + ρ_{ijs}`, `b = g Δ + ρ_b` and
`ρ_b = ∑ v_{js} ρ_{js}`, then `b = A z + Δ h` with `z_j = ∑ₛ x₀ ˢ v_{js}` and
`h = g - ∑ v_{js} w_{js}`. -/
theorem mulVec_add_mul_eq {ι : Type*} [Fintype ι] {e : ℕ} {Δ : MvPolynomial (Fin (n + 1)) K}
    {A : Matrix ι κ (MvPolynomial (Fin (n + 1)) K)} {b : ι → MvPolynomial (Fin (n + 1)) K}
    {w ρ : ι → κ → Fin e → MvPolynomial (Fin (n + 1)) K}
    {g ρb : ι → MvPolynomial (Fin (n + 1)) K} {v : κ × Fin e → MvPolynomial (Fin n) K}
    (hρ : ∀ i j (s : Fin e), X 0 ^ (s : ℕ) * A i j = w i j s * Δ + ρ i j s)
    (hg : ∀ i, b i = g i * Δ + ρb i) (hv : ∀ i, ρb i = ∑ p, rename Fin.succ (v p) * ρ i p.1 p.2)
    (i : ι) :
    (A *ᵥ fun j ↦ ∑ s : Fin e, X 0 ^ (s : ℕ) * rename Fin.succ (v (j, s))) i +
      Δ * (g i - ∑ p, rename Fin.succ (v p) * w i p.1 p.2) = b i := by
  have h1 : ∀ p : κ × Fin e, rename Fin.succ (v p) * ρ i p.1 p.2 =
      A i p.1 * (X 0 ^ (p.2 : ℕ) * rename Fin.succ (v p)) -
        Δ * (rename Fin.succ (v p) * w i p.1 p.2) := fun p ↦ by
    linear_combination (-rename Fin.succ (v p)) * hρ i p.1 p.2
  rw [hg i, hv i, Finset.sum_congr rfl fun p _ ↦ h1 p, Finset.sum_sub_distrib]
  simp only [mulVec, dotProduct, mul_sub, Finset.mul_sum, Fintype.sum_prod_type]
  ring

/-- Solutions supported on columns: if `M` is the square submatrix of `A` on the columns `c`, then
`A` applied to `adj M h`, placed on the columns `c`, is `det M • h`. -/
theorem mulVec_sum_single_adjugate {R : Type*} [CommRing R] {r : ℕ} [DecidableEq κ]
    (A : Matrix (Fin r) κ R) (c : Fin r → κ) (h : Fin r → R) :
    A *ᵥ (∑ t, Pi.single (c t) (((A.submatrix id c).adjugate *ᵥ h) t)) =
      (A.submatrix id c).det • h := by
  have h1 : (A.submatrix id c).det • h = ((A.submatrix id c).det • (1 : Matrix (Fin r) (Fin r) R))
      *ᵥ h := by rw [smul_mulVec, one_mulVec]
  rw [mulVec_sum, h1, ← mul_adjugate, ← mulVec_mulVec]
  ext i
  simp [mulVec, dotProduct, Finset.sum_apply, mul_comm]

omit [Fintype κ] in
/-- Degree bound for a vector `adj M h` placed on the columns `c`. -/
theorem totalDegree_sum_single_adjugate_le {r : ℕ} [DecidableEq κ]
    (A : Matrix (Fin r) κ (MvPolynomial (Fin (n + 1)) K)) (c : Fin r → κ)
    (h : Fin r → MvPolynomial (Fin (n + 1)) K) {d E : ℕ} (hA : ∀ i j, (A i j).totalDegree ≤ d)
    (hh : ∀ i, (h i).totalDegree ≤ E) (j : κ) :
    ((∑ t, Pi.single (c t) (((A.submatrix id c).adjugate *ᵥ h) t) : κ → _) j).totalDegree ≤
      r * d + E := by
  rw [Finset.sum_apply]
  refine totalDegree_finsetSum_le fun t _ ↦ ?_
  rw [Pi.single_apply]
  split_ifs
  · refine totalDegree_finsetSum_le fun k _ ↦ (totalDegree_mul _ _).trans (add_le_add ?_ (hh k))
    simpa using totalDegree_adjugate_le (A.submatrix id c) (fun i j ↦ hA _ _) t k
  · simp

/-- **The reduction step of Hermann's method.** Let the `r × r` minor `Δ` of `A` on the columns
`c` be monic in `x₀` with respect to total degree, of degree `e`. Suppose that every solvable
system over `K[x₁, …, xₙ]` with `r e` equations, entries of degree at most `d + e` and right-hand
side of degree at most `D` has a solution of degree at most `D + B`. Then a solvable system
`A y = b` with entries of degree at most `d` and `deg b ≤ D` has a solution of degree at most
`D + B + (r + 1) d`. -/
theorem exists_solution_of_coeff_single_det_ne_zero {r : ℕ} [DecidableEq κ]
    (A : Matrix (Fin r) κ (MvPolynomial (Fin (n + 1)) K)) (c : Fin r → κ)
    (hΔ : (A.submatrix id c).det.coeff (single 0 (A.submatrix id c).det.totalDegree) ≠ 0)
    (b : Fin r → MvPolynomial (Fin (n + 1)) K) {d D B : ℕ}
    (hA : ∀ i j, (A i j).totalDegree ≤ d) (hb : ∀ i, (b i).totalDegree ≤ D)
    (hsolv : ∃ y, A *ᵥ y = b)
    (IH : ∀ (A' : Matrix (Fin r × Fin (A.submatrix id c).det.totalDegree)
        (κ × Fin (A.submatrix id c).det.totalDegree) (MvPolynomial (Fin n) K)) (b'),
        (∀ i j, (A' i j).totalDegree ≤ d + (A.submatrix id c).det.totalDegree) →
        (∀ i, (b' i).totalDegree ≤ D) → (∃ v, A' *ᵥ v = b') →
        ∃ v, A' *ᵥ v = b' ∧ ∀ j, (v j).totalDegree ≤ D + B) :
    ∃ y, A *ᵥ y = b ∧ ∀ j, (y j).totalDegree ≤ D + B + (r + 1) * d := by
  set Δ := (A.submatrix id c).det
  have he : Δ.totalDegree ≤ r * d := by
    simpa using totalDegree_det_le (A.submatrix id c) fun i j ↦ hA _ _
  choose w ρ hρ hw hρdeg hρlow using fun i j (s : Fin Δ.totalDegree) ↦
    exists_eq_mul_add_of_coeff_single_ne_zero hΔ (X 0 ^ (s : ℕ) * A i j)
  choose g ρb hg hgdeg hρbdeg hρblow using fun i ↦
    exists_eq_mul_add_of_coeff_single_ne_zero hΔ (b i)
  have hρlow' := fun i j s ↦ (coeff_finSuccEquiv_eq_zero_iff _ _).mpr (hρlow i j s)
  have hρblow' := fun i ↦ (coeff_finSuccEquiv_eq_zero_iff _ _).mpr (hρblow i)
  have hequiv : ∀ v, ((Matrix.of fun (it : Fin r × Fin Δ.totalDegree) (p : κ × _) ↦
      (finSuccEquiv K n (ρ it.1 p.1 p.2)).coeff it.2) *ᵥ v =
        fun it ↦ (finSuccEquiv K n (ρb it.1)).coeff it.2) ↔
      ∀ i, ρb i = ∑ p, rename Fin.succ (v p) * ρ i p.1 p.2 := fun v ↦ by
    rw [funext_iff, Prod.forall]
    exact forall_congr' fun i ↦
      (eq_sum_rename_mul_iff v (hρblow' i) fun p ↦ hρlow' i p.1 p.2).symm
  have hA' : ∀ (it : Fin r × Fin Δ.totalDegree) (p : κ × Fin Δ.totalDegree),
      ((finSuccEquiv K n (ρ it.1 p.1 p.2)).coeff it.2).totalDegree ≤ d + Δ.totalDegree :=
    fun it p ↦ by
      refine (totalDegree_coeff_finSuccEquiv_le_totalDegree _ _).trans ((hρdeg _ _ _).trans ?_)
      grw [totalDegree_mul, totalDegree_X_pow, hA]
      have := p.2.isLt
      omega
  have hb' : ∀ it : Fin r × Fin Δ.totalDegree,
      ((finSuccEquiv K n (ρb it.1)).coeff it.2).totalDegree ≤ D := fun it ↦
    (totalDegree_coeff_finSuccEquiv_le_totalDegree _ _).trans ((hρbdeg _).trans (hb _))
  obtain ⟨v, hv, hvdeg⟩ := IH _ _ hA' hb'
    ⟨_, (hequiv _).mpr (exists_eq_sum_rename_mul_of_mulVec_eq hΔ hρ hρlow' hg hρblow'
      hsolv).choose_spec⟩
  have hsum := mulVec_add_mul_eq hρ hg ((hequiv v).mp hv)
  refine ⟨(fun j ↦ ∑ s : Fin Δ.totalDegree, X 0 ^ (s : ℕ) * rename Fin.succ (v (j, s))) +
    ∑ t, Pi.single (c t) (((A.submatrix id c).adjugate *ᵥ
    fun i ↦ g i - ∑ p, rename Fin.succ (v p) * w i p.1 p.2) t), ?_, fun j ↦ ?_⟩
  · rw [mulVec_add, mulVec_sum_single_adjugate]
    funext i
    exact hsum i
  · refine (totalDegree_add _ _).trans (max_le ?_ ?_)
    · refine totalDegree_finsetSum_le fun s _ ↦ (totalDegree_mul _ _).trans ?_
      grw [totalDegree_X_pow, totalDegree_rename_le, hvdeg]
      nlinarith [s.isLt]
    · grw [totalDegree_sum_single_adjugate_le A c _ hA (E := D + B + d) (fun i ↦ ?_)]
      · nlinarith
      refine (totalDegree_sub _ _).trans (max_le ((hgdeg i).trans (by have := hb i; omega)) ?_)
      refine totalDegree_finsetSum_le fun p _ ↦ (totalDegree_mul _ _).trans ?_
      grw [totalDegree_rename_le, hvdeg, hw]
      grw [totalDegree_mul, totalDegree_X_pow, hA]
      have := p.2.isLt
      omega

end MvPolynomial

end POLY
