/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import Mathlib.GroupTheory.SpecificGroups.Alternating
public import TauCeti.RingTheory.MvPolynomial.Symmetric.Alternant

import TauCeti.GroupTheory.Perm.Inversion

/-!
# Alternating polynomials

A polynomial `f ∈ R[x_σ]` is **alternating** if `π f = sgn(π) f` for every permutation `π` of
the variables. Let `Δ = ∏_{i<j} (xᵢ - xⱼ) = det (xᵢ^{n-1-j})` be the Vandermonde polynomial in
the variables `x₀, …, x_{n-1}`. This file states the structure theorem for alternating
polynomials (synopsis item 6.7):

* over an integral domain `D` of characteristic `≠ 2`, every alternating `f ∈ D[x₀, …, x_{n-1}]`
  is `Δ g` for a unique symmetric `g`;
* if moreover `2` is invertible in `D`, every polynomial invariant under the alternating group
  `Aₙ` is `g + h Δ` with `g, h` symmetric, and for `n ≥ 2` the pair `(g, h)` is unique.

In characteristic `2` every alternating polynomial is symmetric
(`POLY.MvPolynomial.IsAlternating.isSymmetric_of_two_eq_zero`) and the first statement fails
(for `n = 2`, `x₀ + x₁` is alternating but not divisible by `Δ = x₀ - x₁`). For `n ≤ 1` the
decomposition `g + h Δ` is not unique, since `Δ = 1`.

The Vandermonde polynomial is TauCeti's alternant `TauCeti.alternant` for the exponents
`n - 1, n - 2, …, 0`; it is alternating by `TauCeti.rename_alternant` and nonzero by
`TauCeti.alternant_ne_zero_of_injective`. The proof of the
structure theorem divides an alternating polynomial successively by the factors `xᵢ - xⱼ`, each
monic in `xᵢ`, using that the quotient still vanishes on the remaining diagonals because
`D[x]` is a domain, and decomposes an `Aₙ`-invariant `f` as `½ (f + τf) + ½ (f - τf)` for a
transposition `τ`.

## Main definitions

* `POLY.MvPolynomial.IsAlternating`: alternating polynomials.
* `POLY.MvPolynomial.vandermonde n R`: the Vandermonde polynomial `Δ`.
* `POLY.MvPolynomial.diagSubst R i j`: the substitution `xᵢ ↦ xⱼ`; `xᵢ - xⱼ` divides
  `f - f(xᵢ ↦ xⱼ)`, and alternating polynomials vanish under it.

## Main results

* `POLY.MvPolynomial.isAlternating_vandermonde`, `POLY.MvPolynomial.isSymmetric_vandermonde_sq`
  and the closure properties of alternating polynomials (proved).
* `POLY.MvPolynomial.IsAlternating.exists_unique_eq_vandermonde_mul`: alternating polynomials
  are `Δ` times a unique symmetric polynomial.
* `POLY.MvPolynomial.exists_eq_add_mul_vandermonde`,
  `POLY.MvPolynomial.eq_and_eq_of_add_mul_vandermonde_eq`: the decomposition of
  `Aₙ`-invariant polynomials and its uniqueness.
* `POLY.MvPolynomial.vandermonde_two_sq`, `POLY.MvPolynomial.vandermonde_three_sq`: `Δ²` in
  terms of `e₁, e₂, e₃` for `n = 2, 3` (proved).

## References

* V. V. Prasolov, *Polynomials*, Springer (2004), Theorem 3.1.2, p. 81.
* B. Sturmfels, *Algorithms in Invariant Theory*, 2nd ed., Springer (2008), Proposition 1.1.3,
  p. 5.
* S. Lang, *Algebra*, revised 3rd ed., Springer (2002), p. 193, and Exercise IV.12, p. 215.
-/

public section

namespace POLY

namespace MvPolynomial

open _root_.MvPolynomial Equiv

section Alternating

variable {σ R : Type*} [Fintype σ] [DecidableEq σ] [CommRing R]

/-- A polynomial `f` is **alternating** if permuting the variables by `π` multiplies it by the
sign of `π`, for every permutation `π`. -/
def IsAlternating (f : MvPolynomial σ R) : Prop :=
  ∀ π : Perm σ, rename π f = Perm.sign π • f

/-- The defining property of alternating polynomials. -/
theorem isAlternating_iff {f : MvPolynomial σ R} :
    IsAlternating f ↔ ∀ π : Perm σ, rename π f = Perm.sign π • f :=
  Iff.rfl

/-- The zero polynomial is alternating. -/
@[simp]
theorem isAlternating_zero : IsAlternating (0 : MvPolynomial σ R) := by
  simp [IsAlternating]

/-- A sum of alternating polynomials is alternating. -/
theorem IsAlternating.add {f g : MvPolynomial σ R} (hf : IsAlternating f)
    (hg : IsAlternating g) : IsAlternating (f + g) := fun π ↦ by
  rw [map_add, hf π, hg π, smul_add]

/-- The negative of an alternating polynomial is alternating. -/
theorem IsAlternating.neg {f : MvPolynomial σ R} (hf : IsAlternating f) :
    IsAlternating (-f) := fun π ↦ by
  rw [map_neg, hf π, smul_neg]

/-- The product of an alternating and a symmetric polynomial is alternating. -/
theorem IsAlternating.mul_isSymmetric {f g : MvPolynomial σ R} (hf : IsAlternating f)
    (hg : g.IsSymmetric) : IsAlternating (f * g) := fun π ↦ by
  rw [map_mul, hf π, hg π, smul_mul_assoc]

/-- The product of two alternating polynomials is symmetric. -/
theorem IsAlternating.isSymmetric_mul {f g : MvPolynomial σ R} (hf : IsAlternating f)
    (hg : IsAlternating g) : (f * g).IsSymmetric := fun π ↦ by
  rw [map_mul, hf π, hg π, smul_mul_smul_comm, Int.units_mul_self, one_smul]

/-- In characteristic `2` every alternating polynomial is symmetric, because the sign
`-1` acts trivially. -/
theorem IsAlternating.isSymmetric_of_two_eq_zero (h2 : (2 : R) = 0) {f : MvPolynomial σ R}
    (hf : IsAlternating f) : f.IsSymmetric := fun π ↦ by
  rw [hf π]
  rcases Int.units_eq_one_or (Perm.sign π) with h | h
  · rw [h, one_smul]
  · have h2' : (2 : MvPolynomial σ R) = 0 := by
      rw [← map_ofNat C 2, h2, C_0]
    rw [h, Units.neg_smul, one_smul, neg_eq_iff_add_eq_zero, ← two_mul, h2', zero_mul]

end Alternating

variable (n : ℕ) (R : Type*) [CommRing R]

/-- The **Vandermonde polynomial** `Δ = det (xᵢ^{n-1-j}) = ∏_{i<j} (xᵢ - xⱼ)` in the variables
`x₀, …, x_{n-1}`, defined as TauCeti's alternant for the exponents `n - 1, n - 2, …, 0`. -/
noncomputable def vandermonde : MvPolynomial (Fin n) R :=
  TauCeti.alternant (Fin n) R fun j ↦ n - 1 - j

variable {n R}

/-- The Vandermonde polynomial is the alternant `det (xᵢ^{n-1-j})`. -/
theorem vandermonde_def :
    vandermonde n R = TauCeti.alternant (Fin n) R fun j ↦ n - 1 - j :=
  (rfl)

/-- The Vandermonde polynomial is the product `∏_{i<j} (xᵢ - xⱼ)`. -/
theorem vandermonde_eq_prod :
    vandermonde n R = ∏ i : Fin n, ∏ j ∈ Finset.Ioi i, (X i - X j) := by
  have hα : (fun j : Fin n ↦ n - 1 - (j : ℕ)) = (fun j : Fin n ↦ (j : ℕ)) ∘ Fin.revPerm := by
    ext j
    simp only [Function.comp_apply, Fin.revPerm_apply, Fin.val_rev]
    omega
  have hsum : ∑ i : Fin n, (Finset.Ioi i).card = n.choose 2 := by
    simp only [Fin.card_Ioi]
    rw [Fin.sum_univ_eq_sum_range (fun i ↦ n - 1 - i), Finset.sum_range_reflect (fun i ↦ i) n,
      Finset.sum_range_id, Nat.choose_two_right]
  have hprod : ∏ i : Fin n, ∏ j ∈ Finset.Ioi i, ((X i : MvPolynomial (Fin n) R) - X j) =
      (-1) ^ n.choose 2 * ∏ i : Fin n, ∏ j ∈ Finset.Ioi i, (X j - X i) := by
    simp_rw [← hsum, ← Finset.prod_pow_eq_pow_sum, ← Finset.prod_mul_distrib, ← Finset.prod_const,
      ← Finset.prod_mul_distrib, neg_one_mul, neg_sub]
  rw [vandermonde, hα, TauCeti.alternant_comp_perm, TauCeti.alternant_fin_val_eq_vandermonde,
    hprod, Fin.sign_revPerm, Units.smul_def, zsmul_eq_mul]
  simp

/-- The Vandermonde polynomial is alternating. -/
theorem isAlternating_vandermonde : IsAlternating (vandermonde n R) := fun π ↦
  TauCeti.rename_alternant π _

/-- The square of the Vandermonde polynomial is symmetric. -/
theorem isSymmetric_vandermonde_sq : (vandermonde n R ^ 2).IsSymmetric := by
  rw [sq]
  exact isAlternating_vandermonde.isSymmetric_mul isAlternating_vandermonde

/-- The Vandermonde polynomial is nonzero over a nontrivial ring. -/
theorem vandermonde_ne_zero [Nontrivial R] : vandermonde n R ≠ 0 :=
  TauCeti.alternant_ne_zero_of_injective fun i j h ↦ Fin.ext (by have := i.2; have := j.2; omega)

section Diagonal

variable {σ : Type*} [DecidableEq σ]

variable (R) in
/-- The **substitution `xᵢ ↦ xⱼ`**: the `R`-algebra endomorphism of `R[x_σ]` that replaces the
variable `i` by the variable `j` and keeps the other variables. Its kernel consists of the
polynomials vanishing on the diagonal `xᵢ = xⱼ`. -/
noncomputable def diagSubst (i j : σ) : MvPolynomial σ R →ₐ[R] MvPolynomial σ R :=
  aeval (Function.update X i (X j))

/-- The substitution `xᵢ ↦ xⱼ` is evaluation at `Function.update X i (X j)`. -/
theorem diagSubst_def (i j : σ) :
    diagSubst R i j = aeval (Function.update X i (X j)) :=
  (rfl)

/-- The substitution `xᵢ ↦ xⱼ` on a variable. -/
theorem diagSubst_X (i j k : σ) :
    diagSubst R i j (X k) = if k = i then X j else X k := by
  rw [diagSubst, aeval_X, Function.update_apply]

/-- `xᵢ - xⱼ` divides `f - f|_{xᵢ = xⱼ}`. -/
theorem X_sub_X_dvd_sub_diagSubst (i j : σ) (f : MvPolynomial σ R) :
    X i - X j ∣ f - diagSubst R i j f := by
  induction f using MvPolynomial.induction_on with
  | C a => simp [diagSubst]
  | add p q hp hq =>
    rw [map_add, add_sub_add_comm]
    exact dvd_add hp hq
  | mul_X p k hp =>
    have hk : X i - X j ∣ X k - diagSubst R i j (X k) := by
      rw [diagSubst_X]
      split_ifs with h
      · rw [h]
      · simp
    rw [map_mul, show p * X k - diagSubst R i j p * diagSubst R i j (X k) =
      (p - diagSubst R i j p) * X k + diagSubst R i j p * (X k - diagSubst R i j (X k)) by ring]
    exact dvd_add (dvd_mul_of_dvd_left hp _) (dvd_mul_of_dvd_right hk _)

/-- A polynomial vanishing on the diagonal `xᵢ = xⱼ` is divisible by `xᵢ - xⱼ`. -/
theorem X_sub_X_dvd_of_diagSubst_eq_zero {i j : σ} {f : MvPolynomial σ R}
    (hf : diagSubst R i j f = 0) : X i - X j ∣ f := by
  simpa [hf] using X_sub_X_dvd_sub_diagSubst i j f

/-- Swapping `xᵢ` and `xⱼ` before setting `xᵢ = xⱼ` changes nothing. -/
theorem diagSubst_rename_swap {i j : σ} (f : MvPolynomial σ R) :
    diagSubst R i j (rename (Equiv.swap i j) f) = diagSubst R i j f := by
  rw [← AlgHom.comp_apply (diagSubst R i j) (rename (Equiv.swap i j))]
  refine congrArg (· f) (MvPolynomial.algHom_ext (A := MvPolynomial σ R) fun k ↦ ?_)
  rw [AlgHom.comp_apply, rename_X, diagSubst_X, diagSubst_X, Equiv.swap_apply_def]
  split_ifs <;> simp_all

/-- Over a domain with `2 ≠ 0`, an alternating polynomial vanishes on every diagonal
`xᵢ = xⱼ`, `i ≠ j`. -/
theorem IsAlternating.diagSubst_eq_zero [Fintype σ] {D : Type*} [CommRing D] [IsDomain D]
    (h2 : (2 : D) ≠ 0) {f : MvPolynomial σ D} (hf : IsAlternating f) {i j : σ} (hij : i ≠ j) :
    diagSubst D i j f = 0 := by
  have h := congrArg (diagSubst D i j) (hf (Equiv.swap i j))
  rw [diagSubst_rename_swap, Perm.sign_swap hij, Units.neg_smul, one_smul, map_neg,
    eq_neg_iff_add_eq_zero, ← two_mul] at h
  have h2' : (2 : MvPolynomial σ D) ≠ 0 := by
    rw [← map_ofNat C 2]
    exact (map_ne_zero_iff _ (C_injective σ D)).mpr h2
  exact (mul_eq_zero.mp h).resolve_left h2'

/-- Over a domain with `2 ≠ 0`, a polynomial in at least two variables that is both
alternating and symmetric is zero. -/
theorem IsAlternating.eq_zero_of_isSymmetric [Fintype σ] {D : Type*} [CommRing D] [IsDomain D]
    {f : MvPolynomial σ D} (hf : IsAlternating f) (h2 : (2 : D) ≠ 0) {i j : σ} (hij : i ≠ j)
    (hs : f.IsSymmetric) : f = 0 := by
  have h := hf (Equiv.swap i j)
  rw [hs, Perm.sign_swap hij, Units.neg_smul, one_smul, eq_neg_iff_add_eq_zero, ← two_mul] at h
  have h2' : (2 : MvPolynomial σ D) ≠ 0 := by
    rw [← map_ofNat C 2]
    exact (map_ne_zero_iff _ (C_injective σ D)).mpr h2
  exact (mul_eq_zero.mp h).resolve_left h2'

/-- For pairs `i < j` and `k < l` with `(i, j) ≠ (k, l)`, setting `xₖ = xₗ` does not kill
`xᵢ - xⱼ`. -/
theorem diagSubst_X_sub_X_ne_zero [LinearOrder σ] [Nontrivial R] {i j k l : σ} (hij : i < j)
    (hkl : k < l) (hne : (i, j) ≠ (k, l)) : diagSubst R k l (X i - X j) ≠ 0 := by
  rw [map_sub, diagSubst_X, diagSubst_X, sub_ne_zero]
  intro h
  split_ifs at h with hi hj hj <;>
    simp only [X_injective.eq_iff] at h <;> grind

/-- If `f` vanishes on the diagonals `x_{a p} = x_{b p}` for distinct pairs `a p < b p`, then
`f` is divisible by `∏ₚ (x_{a p} - x_{b p})`. -/
theorem prod_X_sub_X_dvd [LinearOrder σ] {D : Type*} [CommRing D] [IsDomain D] {ι : Type*}
    (P : Finset ι) (a b : ι → σ) (hab : ∀ p ∈ P, a p < b p)
    (hinj : Set.InjOn (fun p ↦ (a p, b p)) P) {f : MvPolynomial σ D}
    (hf : ∀ p ∈ P, diagSubst D (a p) (b p) f = 0) :
    ∏ p ∈ P, (X (a p) - X (b p)) ∣ f := by
  classical
  induction P using Finset.induction_on generalizing f with
  | empty => simp
  | insert p P hp ih =>
    obtain ⟨g, rfl⟩ := X_sub_X_dvd_of_diagSubst_eq_zero (hf p (Finset.mem_insert_self p P))
    rw [Finset.prod_insert hp]
    refine mul_dvd_mul_left _ (ih (fun q hq ↦ hab q (Finset.mem_insert_of_mem hq))
      (hinj.mono (by simp)) fun q hqP ↦ ?_)
    have hq := hf q (Finset.mem_insert_of_mem hqP)
    rw [map_mul] at hq
    refine (mul_eq_zero.mp hq).resolve_left (diagSubst_X_sub_X_ne_zero
      (hab p (Finset.mem_insert_self p P)) (hab q (Finset.mem_insert_of_mem hqP)) fun h ↦ ?_)
    rw [hinj (Finset.mem_insert_self p P) (Finset.mem_insert_of_mem hqP) h] at hp
    exact hp hqP

end Diagonal

/-- **Alternating polynomials are divisible by the Vandermonde polynomial**: over an integral
domain `D` with `2 ≠ 0`, every alternating polynomial `f` in `x₀, …, x_{n-1}` is `Δ g` for a
unique symmetric polynomial `g`. Prasolov, Theorem 3.1.2, p. 81. -/
theorem IsAlternating.exists_unique_eq_vandermonde_mul {D : Type*} [CommRing D] [IsDomain D]
    (h2 : (2 : D) ≠ 0) {f : MvPolynomial (Fin n) D} (hf : IsAlternating f) :
    ∃! g : MvPolynomial (Fin n) D, g.IsSymmetric ∧ f = vandermonde n D * g := by
  have hdvd : vandermonde n D ∣ f := by
    have hP (p : Σ _ : Fin n, Fin n) (hp : p ∈ Finset.univ.sigma fun i ↦ Finset.Ioi i) :
        p.1 < p.2 := by
      simpa using (Finset.mem_sigma.mp hp).2
    have hinj : Set.InjOn (fun p : Σ _ : Fin n, Fin n ↦ (p.1, p.2))
        ↑(Finset.univ.sigma fun i : Fin n ↦ Finset.Ioi i) := fun p _ q _ h ↦
      Sigma.ext (congrArg Prod.fst h) (heq_of_eq (congrArg Prod.snd h))
    have := prod_X_sub_X_dvd (D := D) (Finset.univ.sigma fun i ↦ Finset.Ioi i) (fun p ↦ p.1)
      (fun p ↦ p.2) hP hinj fun p hp ↦ hf.diagSubst_eq_zero h2 (hP p hp).ne
    rwa [vandermonde_eq_prod, Finset.prod_sigma']
  obtain ⟨g, hg⟩ := hdvd
  refine ⟨g, ⟨fun π ↦ ?_, hg⟩, fun g' hg' ↦
    mul_left_cancel₀ vandermonde_ne_zero (hg'.2.symm.trans hg)⟩
  have h := hf π
  rw [hg, map_mul, isAlternating_vandermonde π, smul_mul_assoc] at h
  exact mul_left_cancel₀ vandermonde_ne_zero (MulAction.injective (Perm.sign π) h)

/-- **Invariants of the alternating group**: over an integral domain `D` in which `2` is
invertible, every polynomial in `x₀, …, x_{n-1}` invariant under the alternating group `Aₙ` is
`g + h Δ` with `g, h` symmetric. Sturmfels, Proposition 1.1.3, p. 5. -/
theorem exists_eq_add_mul_vandermonde {D : Type*} [CommRing D] [IsDomain D]
    (h2 : IsUnit (2 : D)) {f : MvPolynomial (Fin n) D}
    (hf : ∀ π ∈ alternatingGroup (Fin n), rename π f = f) :
    ∃ g h : MvPolynomial (Fin n) D, g.IsSymmetric ∧ h.IsSymmetric ∧
      f = g + h * vandermonde n D := by
  rcases lt_or_ge n 2 with hn | hn
  · -- For `n ≤ 1` every permutation is the identity, so `f` is symmetric.
    have : Subsingleton (Fin n) := Fin.subsingleton_iff_le_one.mpr (by omega)
    refine ⟨f, 0, fun π ↦ ?_, .zero, by simp⟩
    rw [show π = 1 from Equiv.ext fun i ↦ Subsingleton.elim _ _]
    exact hf 1 (one_mem _)
  set τ := Equiv.swap (⟨0, by omega⟩ : Fin n) ⟨1, by omega⟩
  have hτ : Perm.sign τ = -1 := Perm.sign_swap (by simp [Fin.ext_iff])
  -- Every permutation acts on `f` as the identity or as `τ`, according to its sign.
  have hgen (π : Perm (Fin n)) :
      rename π f = if Perm.sign π = 1 then f else rename τ f := by
    split_ifs with hπ
    · exact hf π (Perm.mem_alternatingGroup.mpr hπ)
    · have hπ' : Perm.sign π = -1 := (Int.units_eq_one_or _).resolve_left hπ
      have hmem : τ * π ∈ alternatingGroup (Fin n) := by
        rw [Perm.mem_alternatingGroup, Perm.sign_mul, hτ, hπ', neg_mul_neg, one_mul]
      have hττ : τ * τ = 1 := Equiv.swap_mul_self _ _
      calc rename π f = rename τ (rename (τ * π) f) := by
            rw [rename_rename, ← Perm.coe_mul, ← mul_assoc, hττ, one_mul]
        _ = rename τ f := by rw [hf _ hmem]
  have hτf (π : Perm (Fin n)) :
      rename π (rename τ f) = if Perm.sign π = 1 then rename τ f else f := by
    rw [rename_rename, ← Perm.coe_mul, hgen, Perm.sign_mul, hτ]
    rcases Int.units_eq_one_or (Perm.sign π) with h | h <;> simp [h]
  obtain ⟨u, hu⟩ := h2.exists_left_inv
  have h2' : (2 : D) ≠ 0 := fun h ↦ by simp [h] at hu
  set b := C u * (f - rename τ f)
  have hb : IsAlternating b := fun π ↦ by
    rw [map_mul, algHom_C, algebraMap_eq, map_sub, hgen, hτf]
    rcases Int.units_eq_one_or (Perm.sign π) with h | h
    · simp [h, b]
    · simp only [h, Units.neg_smul, one_smul, b, neg_units_ne_self, ↓reduceIte]
      ring
  obtain ⟨h, ⟨hh, hbh⟩, -⟩ := hb.exists_unique_eq_vandermonde_mul h2'
  refine ⟨C u * (f + rename τ f), h, fun π ↦ ?_, hh, ?_⟩
  · rw [map_mul, algHom_C, algebraMap_eq, map_add, hgen, hτf]
    split_ifs <;> ring
  · rw [mul_comm h, ← hbh]
    have hu' : C u * 2 = (1 : MvPolynomial (Fin n) D) := by
      rw [← map_ofNat C 2, ← C_mul, hu, C_1]
    linear_combination (-f) * hu'

/-- **Uniqueness of the decomposition of `Aₙ`-invariants**: over an integral domain `D` with
`2 ≠ 0` and for `n ≥ 2`, if `g + h Δ = g' + h' Δ` with `g, h, g', h'` symmetric, then `g = g'`
and `h = h'`. For `n ≤ 1` this fails, since `Δ = 1`. Sturmfels, Proposition 1.1.3, p. 5. -/
theorem eq_and_eq_of_add_mul_vandermonde_eq {D : Type*} [CommRing D] [IsDomain D]
    (h2 : (2 : D) ≠ 0) (hn : 2 ≤ n) {g h g' h' : MvPolynomial (Fin n) D} (hg : g.IsSymmetric)
    (hh : h.IsSymmetric) (hg' : g'.IsSymmetric) (hh' : h'.IsSymmetric)
    (heq : g + h * vandermonde n D = g' + h' * vandermonde n D) : g = g' ∧ h = h' := by
  have hx : vandermonde n D * (h - h') = g' - g := by linear_combination heq
  have h0 : vandermonde n D * (h - h') = 0 :=
    (isAlternating_vandermonde.mul_isSymmetric (hh.sub hh')).eq_zero_of_isSymmetric h2
      (i := ⟨0, by omega⟩) (j := ⟨1, by omega⟩) (by simp [Fin.ext_iff]) (hx ▸ hg'.sub hg)
  have hhh : h = h' := sub_eq_zero.mp ((mul_eq_zero.mp h0).resolve_left vandermonde_ne_zero)
  subst hhh
  exact ⟨add_right_cancel heq, rfl⟩

/-- For two variables, `Δ² = e₁² - 4 e₂`. Lang, Exercise IV.12, p. 215. -/
theorem vandermonde_two_sq :
    vandermonde 2 R ^ 2 = esymm (Fin 2) R 1 ^ 2 - 4 * esymm (Fin 2) R 2 := by
  have h2 : Finset.powersetCard 2 (Finset.univ : Finset (Fin 2)) = {Finset.univ} := by decide
  rw [vandermonde, TauCeti.alternant_def, Matrix.det_fin_two]
  simp [esymm, Finset.powersetCard_one, h2]
  ring

/-- For three variables, `Δ² = e₁² e₂² - 4 e₂³ - 4 e₁³ e₃ + 18 e₁ e₂ e₃ - 27 e₃²`.
Lang, p. 193, and Exercise IV.12, p. 215. -/
theorem vandermonde_three_sq :
    vandermonde 3 R ^ 2 =
      esymm (Fin 3) R 1 ^ 2 * esymm (Fin 3) R 2 ^ 2 - 4 * esymm (Fin 3) R 2 ^ 3 -
        4 * esymm (Fin 3) R 1 ^ 3 * esymm (Fin 3) R 3 +
        18 * esymm (Fin 3) R 1 * esymm (Fin 3) R 2 * esymm (Fin 3) R 3 -
        27 * esymm (Fin 3) R 3 ^ 2 := by
  have h2 : Finset.powersetCard 2 (Finset.univ : Finset (Fin 3)) = {{0, 1}, {0, 2}, {1, 2}} := by
    decide
  have h3 : Finset.powersetCard 3 (Finset.univ : Finset (Fin 3)) = {Finset.univ} := by decide
  have hs : ∑ t ∈ ({{0, 1}, {0, 2}, {1, 2}} : Finset (Finset (Fin 3))),
      ∏ i ∈ t, (X i : MvPolynomial (Fin 3) R) = X 0 * X 1 + X 0 * X 2 + X 1 * X 2 := by
    rw [Finset.sum_insert (by decide), Finset.sum_pair (by decide), Finset.prod_pair (by decide),
      Finset.prod_pair (by decide), Finset.prod_pair (by decide)]
    ring
  rw [vandermonde, TauCeti.alternant_def, Matrix.det_fin_three]
  simp [esymm, Finset.powersetCard_one, h2, h3, hs, Fin.sum_univ_three, Fin.prod_univ_three]
  ring

end MvPolynomial

end POLY
