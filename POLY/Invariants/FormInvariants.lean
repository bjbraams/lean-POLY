/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.LinearAlgebra.Matrix.SpecialLinearGroup
public import Mathlib.RingTheory.MvPolynomial.Homogeneous
public import Mathlib.Combinatorics.Enumerative.Partition.Basic
import Mathlib.Algebra.MvPolynomial.Funext
import Mathlib.Combinatorics.Enumerative.Partition.YoungDiagram

/-!
# Invariants of forms

Let `SL_n(K)` act on the forms of degree `d` in `n` variables by linear substitution, and hence
on polynomials in their coefficients. A form of degree `d` in `n` variables is recorded by its
coefficients, indexed by the exponents of degree `d` (`POLY.FormIndex n d`), and an invariant is a
polynomial `P` in these coefficients with `P(coefficients of φ(g x)) = P(coefficients of φ)` for
every form `φ` of degree `d` and every `g ∈ SL_n(K)`. The binary form of degree `d` is
`∑ᵢ aᵢ x^(d - i) yⁱ`, with `aᵢ` the coefficient variable `POLY.binaryCoeff K d i`.

The substitution by a matrix `g` acts on the coefficient polynomials through an algebra
endomorphism `POLY.formAction K n d g`, and over an infinite field a polynomial is an invariant
exactly when it is fixed by these endomorphisms (`POLY.mem_formInvariants_iff_formAction`).

## Main definitions

* `POLY.formInvariants K n d`: the invariants of forms of degree `d` in `n` variables.
* `POLY.formAction K n d g`: the action of the substitution `x ↦ g x` on the polynomials in the
  coefficients.
* `POLY.boxPartitionCount k d N`: the number of partitions of `N` into at most `k` parts each at
  most `d` (`0` for negative `N`).
* `POLY.binaryDiscriminantQuadratic`, `POLY.binaryDiscriminantCubic`, `POLY.binaryQuarticI`,
  `POLY.binaryQuarticJ`: the classical invariants of binary forms.

## References

* B. Sturmfels, *Algorithms in Invariant Theory*, Theorem 4.3.1, p. 155.
* P. J. Olver, *Classical Invariant Theory*, Definition 2.41, p. 39.
-/

public section

open MvPolynomial

namespace POLY

/-- The exponents of the monomials of degree `d` in `n` variables, which index the coefficients
of a form of degree `d`. -/
abbrev FormIndex (n d : ℕ) : Type := {e : Fin n →₀ ℕ // e.degree = d}

/-- There are finitely many monomials of a given degree. -/
instance (n d : ℕ) : Finite (FormIndex n d) := by
  refine Finite.of_injective (fun e : FormIndex n d ↦ fun i ↦ (⟨e.1 i, ?_⟩ : Fin (d + 1))) ?_
  · have := Finsupp.le_degree i e.1
    rw [e.2] at this
    omega
  · intro e e' h
    ext i
    exact congrArg Fin.val (congrFun h i)

/-- There are finitely many exponents of degree `d` in `n` variables. -/
noncomputable instance (n d : ℕ) : Fintype (FormIndex n d) := Fintype.ofFinite _

variable (K : Type*) [Field K] (n d : ℕ)

/-- The linear substitution `x ↦ g x` in `K[x₁, …, xₙ]`, for an `n × n` matrix `g`. -/
noncomputable def linearSubst (g : Matrix (Fin n) (Fin n) K) :
    MvPolynomial (Fin n) K →ₐ[K] MvPolynomial (Fin n) K :=
  aeval fun i ↦ ∑ j, C (g i j) * X j

/-- The substitution `x ↦ g x` sends `xᵢ` to `∑ⱼ gᵢⱼ xⱼ`. -/
theorem linearSubst_X (g : Matrix (Fin n) (Fin n) K) (i : Fin n) :
    linearSubst K n g (X i) = ∑ j, C (g i j) * X j := by
  rw [linearSubst, aeval_X]

/-- The coefficient vector of a polynomial at the monomials of degree `d`. -/
def formCoeffs (φ : MvPolynomial (Fin n) K) : FormIndex n d → K :=
  fun e ↦ φ.coeff e.1

/-- The coefficient vector of a polynomial at the monomials of degree `d`, at an exponent. -/
theorem formCoeffs_apply (φ : MvPolynomial (Fin n) K) (e : FormIndex n d) :
    formCoeffs K n d φ e = φ.coeff e.1 :=
  (rfl)

/-- The algebra of invariants of forms of degree `d` in `n` variables: the polynomials `P` in the
coefficients with `P(coefficients of φ(g x)) = P(coefficients of φ)` for every form `φ` of
degree `d` and every `g ∈ SL_n(K)`. Sturmfels, Theorem 4.3.1, p. 155. -/
noncomputable def formInvariants : Subalgebra K (MvPolynomial (FormIndex n d) K) where
  carrier := {P | ∀ φ ∈ homogeneousSubmodule (Fin n) K d, ∀ g : Matrix.SpecialLinearGroup (Fin n) K,
    eval (formCoeffs K n d (linearSubst K n g φ)) P = eval (formCoeffs K n d φ) P}
  mul_mem' hP hQ φ hφ g := by simp only [eval_mul, hP φ hφ g, hQ φ hφ g]
  add_mem' hP hQ φ hφ g := by simp only [eval_add, hP φ hφ g, hQ φ hφ g]
  algebraMap_mem' r φ _ g := by simp only [algebraMap_eq, eval_C]

variable {K n d} in
/-- Membership in the algebra of invariants of forms. -/
theorem mem_formInvariants {P : MvPolynomial (FormIndex n d) K} :
    P ∈ formInvariants K n d ↔ ∀ φ ∈ homogeneousSubmodule (Fin n) K d,
      ∀ g : Matrix.SpecialLinearGroup (Fin n) K,
        eval (formCoeffs K n d (linearSubst K n g φ)) P = eval (formCoeffs K n d φ) P := by
  rw [formInvariants, ← Subalgebra.mem_carrier]
  rfl

/-! ### The action on the coefficient polynomials -/

/-- The form `∑ₑ cₑ xᵉ` of degree `d` with coefficient vector `c`. -/
noncomputable def formOf (c : FormIndex n d → K) : MvPolynomial (Fin n) K :=
  ∑ e, monomial e.1 (c e)

variable {K n d}

/-- The defining formula of `POLY.formOf`. -/
theorem formOf_def (c : FormIndex n d → K) : formOf K n d c = ∑ e, monomial e.1 (c e) :=
  (rfl)

/-- The form with coefficient vector `c` is homogeneous of degree `d`. -/
theorem formOf_mem_homogeneousSubmodule (c : FormIndex n d → K) :
    formOf K n d c ∈ homogeneousSubmodule (Fin n) K d :=
  Submodule.sum_mem _ fun e _ ↦ (mem_homogeneousSubmodule _ _).2 (isHomogeneous_monomial _ e.2)

/-- The coefficient vector of the form with coefficient vector `c` is `c`. -/
@[simp]
theorem formCoeffs_formOf (c : FormIndex n d → K) : formCoeffs K n d (formOf K n d c) = c := by
  funext e
  simp only [formCoeffs, formOf, coeff_sum, coeff_monomial]
  rw [Finset.sum_eq_single e (fun e' _ he' ↦ by simp [Subtype.ext_iff.not.1 he'])
    (fun h ↦ absurd (Finset.mem_univ e) h)]
  simp

/-- A form of degree `d` is determined by its coefficient vector. -/
theorem formOf_formCoeffs {φ : MvPolynomial (Fin n) K}
    (hφ : φ ∈ homogeneousSubmodule (Fin n) K d) : formOf K n d (formCoeffs K n d φ) = φ := by
  ext s
  simp only [formOf, formCoeffs, coeff_sum, coeff_monomial]
  by_cases hs : s.degree = d
  · rw [Finset.sum_eq_single ⟨s, hs⟩ (fun e' _ he' ↦ by simp [Subtype.ext_iff.not.1 he'])
      (fun h ↦ absurd (Finset.mem_univ _) h)]
    simp
  · rw [Finset.sum_eq_zero fun e _ ↦ by
      simp only [ite_eq_right_iff]
      intro h
      exact absurd (h ▸ e.2) hs]
    exact (((mem_homogeneousSubmodule _ _).1 hφ).coeff_eq_zero hs).symm

/-- The linear substitution preserves the forms of degree `d`. -/
theorem linearSubst_mem_homogeneousSubmodule (g : Matrix (Fin n) (Fin n) K)
    {φ : MvPolynomial (Fin n) K} (hφ : φ ∈ homogeneousSubmodule (Fin n) K d) :
    linearSubst K n g φ ∈ homogeneousSubmodule (Fin n) K d := by
  rw [mem_homogeneousSubmodule] at hφ ⊢
  have := hφ.eval₂ C (fun i ↦ ∑ j, C (g i j) * X j) (fun r ↦ isHomogeneous_C _ r) fun i ↦
    IsHomogeneous.sum _ _ _ fun j _ ↦ by
      simpa using (isHomogeneous_C (Fin n) (g i j)).mul (isHomogeneous_X K j)
  rwa [one_mul] at this

/-- Substituting by `h` and then by `g` is substituting by `h * g`. -/
theorem linearSubst_linearSubst (g h : Matrix (Fin n) (Fin n) K) (φ : MvPolynomial (Fin n) K) :
    linearSubst K n g (linearSubst K n h φ) = linearSubst K n (h * g) φ := by
  rw [← AlgHom.comp_apply]
  congr 1
  ext i : 1
  simp only [AlgHom.comp_apply, map_sum, map_mul, linearSubst, aeval_C,
    algebraMap_eq, aeval_X, Finset.mul_sum, Matrix.mul_apply, ← mul_assoc, map_sum,
    Finset.sum_mul]
  exact Finset.sum_comm

variable (K n d) in
/-- The action of the substitution `x ↦ g x` on the polynomials in the coefficients of a form of
degree `d`: the coefficient `aₑ` goes to the coefficient of `xᵉ` in `φ(g x)`, for the generic
form `φ = ∑ₑ aₑ xᵉ`. -/
noncomputable def formAction (g : Matrix (Fin n) (Fin n) K) :
    MvPolynomial (FormIndex n d) K →ₐ[K] MvPolynomial (FormIndex n d) K :=
  aeval fun e' ↦ ∑ e, C ((linearSubst K n g (monomial e.1 1)).coeff e'.1) * X e

/-- The action of a substitution on a coefficient variable. -/
theorem formAction_X (g : Matrix (Fin n) (Fin n) K) (e' : FormIndex n d) :
    formAction K n d g (X e') =
      ∑ e, C ((linearSubst K n g (monomial e.1 1)).coeff e'.1) * X e := by
  rw [formAction, aeval_X]

/-- Evaluating `formAction g P` at a coefficient vector `c` evaluates `P` at the coefficients of
the substituted form. -/
theorem eval_formAction (g : Matrix (Fin n) (Fin n) K) (c : FormIndex n d → K)
    (P : MvPolynomial (FormIndex n d) K) :
    eval c (formAction K n d g P) = eval (formCoeffs K n d (linearSubst K n g (formOf K n d c))) P
    := by
  rw [← coe_aeval_eq_eval, formAction]
  refine (DFunLike.congr_fun (comp_aeval _ (aeval c)) P).trans ?_
  refine congrArg (fun v ↦ eval v P) (funext fun e' ↦ ?_)
  simp only [map_sum, map_mul, aeval_C, aeval_X, Algebra.algebraMap_self, RingHom.id_apply,
    formCoeffs, formOf]
  rw [coeff_sum]
  refine Finset.sum_congr rfl fun e _ ↦ ?_
  have hm : monomial e.1 (c e) = c e • monomial e.1 (1 : K) := by
    rw [smul_monomial, smul_eq_mul, mul_one]
  rw [hm, map_smul, coeff_smul, smul_eq_mul, mul_comm]

/-- The action of a product of matrices is the composition of the actions. -/
theorem formAction_mul [Infinite K] (g h : Matrix (Fin n) (Fin n) K)
    (P : MvPolynomial (FormIndex n d) K) :
    formAction K n d (g * h) P = formAction K n d g (formAction K n d h P) := by
  refine MvPolynomial.funext fun c ↦ ?_
  rw [eval_formAction, eval_formAction, eval_formAction, ← linearSubst_linearSubst,
    formOf_formCoeffs (linearSubst_mem_homogeneousSubmodule g (formOf_mem_homogeneousSubmodule c))]

/-- **Invariants as fixed points.** Over an infinite field, a polynomial in the coefficients is an
invariant exactly when it is fixed by the action of every matrix of determinant one. -/
theorem mem_formInvariants_iff_formAction [Infinite K] {P : MvPolynomial (FormIndex n d) K} :
    P ∈ formInvariants K n d ↔
      ∀ g : Matrix.SpecialLinearGroup (Fin n) K, formAction K n d g P = P := by
  rw [mem_formInvariants]
  refine ⟨fun h g ↦ MvPolynomial.funext fun c ↦ ?_, fun h φ hφ g ↦ ?_⟩
  · rw [eval_formAction, h _ (formOf_mem_homogeneousSubmodule c), formCoeffs_formOf]
  · rw [← formOf_formCoeffs hφ, ← eval_formAction, h, formOf_formCoeffs hφ]

/-! ### Partitions in a box -/

/-- The number of partitions of `N` into at most `k` parts, each at most `d`; it is `0` for
negative `N`. -/
def boxPartitionCount (k d : ℕ) (N : ℤ) : ℕ :=
  if N < 0 then 0 else
    (Finset.univ.filter fun μ : Nat.Partition N.toNat ↦
      μ.parts.card ≤ k ∧ ∀ i ∈ μ.parts, i ≤ d).card

/-- There are no partitions of a negative number. -/
theorem boxPartitionCount_of_neg {k d : ℕ} {N : ℤ} (hN : N < 0) :
    boxPartitionCount k d N = 0 := by
  simp [boxPartitionCount, hN]

/-- The number of partitions of a natural number `n` into at most `k` parts, each at most `d`. -/
theorem boxPartitionCount_natCast (k d n : ℕ) :
    boxPartitionCount k d n = (Finset.univ.filter fun μ : Nat.Partition n ↦
      μ.parts.card ≤ k ∧ ∀ i ∈ μ.parts, i ≤ d).card := by
  rw [boxPartitionCount, ite_eq_right (by omega)]
  rfl

private theorem youngDiagram_box_iff (μ : YoungDiagram) {n : ℕ} (h : μ.card = n) (k d : ℕ) :
    ((μ.toPartition h).parts.card ≤ k ∧ ∀ i ∈ (μ.toPartition h).parts, i ≤ d) ↔
      μ.colLen 0 ≤ k ∧ μ.rowLen 0 ≤ d := by
  simp only [YoungDiagram.toPartition, Multiset.coe_card, YoungDiagram.rowLens,
    Multiset.mem_coe, List.length_map, List.length_range, List.mem_map, List.mem_range,
    forall_exists_index, and_imp, forall_apply_eq_imp_iff₂]
  refine and_congr_right fun _ ↦ ⟨fun hd ↦ ?_, fun hd j _ ↦
    (μ.rowLen_anti 0 j (Nat.zero_le j)).trans hd⟩
  by_cases h0 : 0 < μ.colLen 0
  · exact hd 0 h0
  · have : ¬ 0 < μ.rowLen 0 := by
      rw [← YoungDiagram.mem_iff_lt_rowLen, YoungDiagram.mem_iff_lt_colLen]
      exact h0
    omega

private theorem box_iff_conjugate {n : ℕ} (p : Nat.Partition n) (k d : ℕ) :
    (p.conjugate.parts.card ≤ k ∧ ∀ i ∈ p.conjugate.parts, i ≤ d) ↔
      p.parts.card ≤ d ∧ ∀ i ∈ p.parts, i ≤ k := by
  conv_rhs => rw [← YoungDiagram.toPartition_ofPartition (p := p)]
  rw [Nat.Partition.conjugate, youngDiagram_box_iff, youngDiagram_box_iff,
    YoungDiagram.colLen_transpose, YoungDiagram.rowLen_transpose, and_comm]

/-- The number of partitions of `N` into at most `k` parts each at most `d` is symmetric in `k`
and `d`: conjugation of partitions exchanges the two bounds. -/
theorem boxPartitionCount_comm (k d : ℕ) (N : ℤ) :
    boxPartitionCount k d N = boxPartitionCount d k N := by
  rcases lt_or_ge N 0 with hN | hN
  · rw [boxPartitionCount_of_neg hN, boxPartitionCount_of_neg hN]
  · obtain ⟨n, rfl⟩ := Int.eq_ofNat_of_zero_le hN
    rw [boxPartitionCount_natCast, boxPartitionCount_natCast]
    refine Finset.card_nbij' Nat.Partition.conjugate Nat.Partition.conjugate ?_ ?_ ?_ ?_
    · intro p hp
      simpa [box_iff_conjugate] using hp
    · intro p hp
      simpa [box_iff_conjugate] using hp
    · intro p _
      exact p.conjugate_conjugate
    · intro p _
      exact p.conjugate_conjugate

/-! ### Binary forms -/

variable (K d)

/-- The coefficient index of `x ^ (d - i) * y ^ i` among the binary forms of degree `d`. -/
noncomputable def binaryIndex (i : Fin (d + 1)) : FormIndex 2 d :=
  ⟨Finsupp.single (0 : Fin 2) (d - i) + Finsupp.single (1 : Fin 2) (i : ℕ), by
    rw [map_add, Finsupp.degree_single, Finsupp.degree_single]
    omega⟩

/-- The coefficient `aᵢ` of `x ^ (d - i) * y ^ i` in the generic binary form of degree `d`, as a
variable of the coefficient ring. -/
noncomputable def binaryCoeff (i : Fin (d + 1)) : MvPolynomial (FormIndex 2 d) K :=
  X (binaryIndex d i)

/-- The exponent of the monomial `x ^ (d - i) * y ^ i`. -/
theorem binaryIndex_val (i : Fin (d + 1)) :
    (binaryIndex d i).1 = Finsupp.single (0 : Fin 2) (d - i) + Finsupp.single (1 : Fin 2) (i : ℕ) :=
  (rfl)

/-- The coefficient variable `aᵢ` is the variable at the index of `x ^ (d - i) * y ^ i`. -/
theorem binaryCoeff_def (i : Fin (d + 1)) : binaryCoeff K d i = X (binaryIndex d i) :=
  (rfl)

/-- The exponent of `y` in the monomial `x ^ (d - i) * y ^ i` is `i`. -/
theorem binaryIndex_apply_one (i : Fin (d + 1)) : (binaryIndex d i).1 1 = i := by
  simp [binaryIndex]

/-- The space of invariants of degree `k` of binary forms of degree `d`. -/
noncomputable abbrev binaryInvariantsOfDegree (k : ℕ) :
    Submodule K (MvPolynomial (FormIndex 2 d) K) :=
  Subalgebra.toSubmodule (formInvariants K 2 d) ⊓ homogeneousSubmodule (FormIndex 2 d) K k

/-- The discriminant `b² - 4ac` of the binary quadratic `a x² + b x y + c y²`. -/
noncomputable def binaryDiscriminantQuadratic : MvPolynomial (FormIndex 2 2) K :=
  binaryCoeff K 2 1 ^ 2 - 4 * binaryCoeff K 2 0 * binaryCoeff K 2 2

/-- The discriminant `b²c² - 4ac³ - 4b³d - 27a²d² + 18abcd` of the binary cubic
`a x³ + b x² y + c x y² + d y³`. -/
noncomputable def binaryDiscriminantCubic : MvPolynomial (FormIndex 2 3) K :=
  let a := binaryCoeff K 3 0
  let b := binaryCoeff K 3 1
  let c := binaryCoeff K 3 2
  let d := binaryCoeff K 3 3
  b ^ 2 * c ^ 2 - 4 * a * c ^ 3 - 4 * b ^ 3 * d - 27 * a ^ 2 * d ^ 2 + 18 * a * b * c * d

/-- The defining formula of the discriminant of the binary quadratic. -/
theorem binaryDiscriminantQuadratic_def : binaryDiscriminantQuadratic K =
    binaryCoeff K 2 1 ^ 2 - 4 * binaryCoeff K 2 0 * binaryCoeff K 2 2 :=
  (rfl)

/-- The defining formula of the discriminant of the binary cubic. -/
theorem binaryDiscriminantCubic_def : binaryDiscriminantCubic K =
    binaryCoeff K 3 1 ^ 2 * binaryCoeff K 3 2 ^ 2 -
      4 * binaryCoeff K 3 0 * binaryCoeff K 3 2 ^ 3 -
      4 * binaryCoeff K 3 1 ^ 3 * binaryCoeff K 3 3 -
      27 * binaryCoeff K 3 0 ^ 2 * binaryCoeff K 3 3 ^ 2 +
      18 * binaryCoeff K 3 0 * binaryCoeff K 3 1 * binaryCoeff K 3 2 * binaryCoeff K 3 3 :=
  (rfl)

/-- The invariant `i = 12ae - 3bd + c²` of degree `2` of the binary quartic
`a x⁴ + b x³ y + c x² y² + d x y³ + e y⁴`. -/
noncomputable def binaryQuarticI : MvPolynomial (FormIndex 2 4) K :=
  12 * binaryCoeff K 4 0 * binaryCoeff K 4 4 - 3 * binaryCoeff K 4 1 * binaryCoeff K 4 3 +
    binaryCoeff K 4 2 ^ 2

/-- The defining formula of the invariant `i` of the binary quartic. -/
theorem binaryQuarticI_def : binaryQuarticI K =
    12 * binaryCoeff K 4 0 * binaryCoeff K 4 4 - 3 * binaryCoeff K 4 1 * binaryCoeff K 4 3 +
      binaryCoeff K 4 2 ^ 2 :=
  (rfl)

/-- The invariant `j = 72ace + 9bcd - 27ad² - 27eb² - 2c³` of degree `3` of the binary quartic
`a x⁴ + b x³ y + c x² y² + d x y³ + e y⁴`. -/
noncomputable def binaryQuarticJ : MvPolynomial (FormIndex 2 4) K :=
  let a := binaryCoeff K 4 0
  let b := binaryCoeff K 4 1
  let c := binaryCoeff K 4 2
  let d := binaryCoeff K 4 3
  let e := binaryCoeff K 4 4
  72 * a * c * e + 9 * b * c * d - 27 * a * d ^ 2 - 27 * e * b ^ 2 - 2 * c ^ 3

/-- The defining formula of the invariant `j` of the binary quartic. -/
theorem binaryQuarticJ_def : binaryQuarticJ K =
    72 * binaryCoeff K 4 0 * binaryCoeff K 4 2 * binaryCoeff K 4 4 +
      9 * binaryCoeff K 4 1 * binaryCoeff K 4 2 * binaryCoeff K 4 3 -
      27 * binaryCoeff K 4 0 * binaryCoeff K 4 3 ^ 2 -
      27 * binaryCoeff K 4 4 * binaryCoeff K 4 1 ^ 2 - 2 * binaryCoeff K 4 2 ^ 3 :=
  (rfl)

end POLY
