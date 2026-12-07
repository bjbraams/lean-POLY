/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import Mathlib.Algebra.QuadraticAlgebra.Basic
public import Mathlib.FieldTheory.IsRealClosed.Basic
public import POLY.Positivity.PfisterForm

import Mathlib.Algebra.BigOperators.Field
import POLY.Positivity.CasselsPfister
import POLY.Positivity.TsenLang
import TauCeti.FieldTheory.RealClosure.AlgebraicClosed

/-!
# Pfister's bound for sums of squares in `R(x₁, …, xₙ)`

Let `F` be a field in which `-1` is not a sum of squares, and suppose that every diagonal
quadratic form in `2ⁿ + 1` variables over `F(i) = F[ω]/(ω² + 1)` is isotropic. Then every sum of
squares in `F` is a sum of `2ⁿ` squares (Pfister). By `POLY.PfisterForm` it suffices that every
`n`-fold Pfister form `τ` over `F` represents every `1 + x²`. The form `τ ⊥ ⟨-(1 + x i)⟩` is
isotropic over `F(i)`, so `τ(a + b i) = 1 + x i` for vectors `a, b` over `F`; then
`τ(a) - τ(b) = 1` and `2 B(a, b) = x`, and `τ((τ(a) - τ(b)) a + 2 B(a, b) b) = τ(a) (1 + x²)`,
so `1 + x²` is a quotient of two values of `τ`.

For a real closed field `R` and `F = R(x₁, …, xₙ)`, the field `F(i)` is a fraction field of
`R(i)[x₁, …, xₙ]`, and `R(i)` is algebraically closed (TauCeti's
`TauCeti.RealClosure.isAlgClosed_quadraticAlgebra`), so the Tsen–Lang theorem of
`POLY.Positivity.TsenLang` supplies the isotropy.

## Main results

* `POLY.classRepresents_pfisterProduct_one_add_sq`: Pfister forms represent every `1 + x²`.
* `POLY.exists_eq_sum_sq_of_isSumSq_of_isotropic`: the abstract Pfister bound.
* `POLY.exists_ne_zero_sum_mul_sq_eq_zero_complexify`: Tsen–Lang over `R(x₁, …, xₙ)(i)`.
* `POLY.exists_eq_sum_sq_of_isSumSq_fractionRing`: Pfister's theorem for `R(x₁, …, xₙ)`.

## References

* A. Prestel, C. N. Delzell, *Positive Polynomials*, Theorem 3.4.8 and its proof, pp. 69–72.
* J. Bochnak, M. Coste, M.-F. Roy, *Real Algebraic Geometry*, Theorem 6.4.17, p. 120.
-/

public section

open MvPolynomial QuadraticAlgebra TauCeti QuadraticMap

namespace POLY

section TwoSquares

variable {F : Type*} [Field F]

local notation "𝕃" => QuadraticAlgebra F (-1) 0

/-- Expansion of `∑ wⱼ (l aⱼ + m bⱼ)²`. -/
private theorem sum_weighted_mul_add_mul_sq {ι : Type*} [Fintype ι] (w a b : ι → F) (l m : F) :
    ∑ j, w j * ((l * a j + m * b j) * (l * a j + m * b j)) =
      l ^ 2 * ∑ j, w j * (a j * a j) + 2 * l * m * ∑ j, w j * (a j * b j) +
        m ^ 2 * ∑ j, w j * (b j * b j) := by
  simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun j _ => by ring

/-- Real part of `r y²` in `F(i)`. -/
private theorem re_algebraMap_mul_sq (r : F) (y : 𝕃) :
    (algebraMap F 𝕃 r * y ^ 2).re = r * (y.re * y.re) - r * (y.im * y.im) := by
  rw [_root_.sq, re_mul, re_mul, im_mul, algebraMap_re, algebraMap_im]
  ring

/-- Imaginary part of `r y²` in `F(i)`. -/
private theorem im_algebraMap_mul_sq (r : F) (y : 𝕃) :
    (algebraMap F 𝕃 r * y ^ 2).im = 2 * (r * (y.re * y.im)) := by
  rw [_root_.sq, im_mul, re_mul, im_mul, algebraMap_re, algebraMap_im]
  ring

/-- If every diagonal form in `N + 1` variables over `F(i)` is isotropic, then every diagonal
form in `N` variables with unit coefficients from `F` represents every element of `F(i)`. -/
theorem exists_sum_algebraMap_mul_sq_eq [IsSemireal F] {N : ℕ}
    (hTL : ∀ w : Fin (N + 1) → 𝕃, ∃ z : Fin (N + 1) → 𝕃, z ≠ 0 ∧ ∑ j, w j * z j ^ 2 = 0)
    (w : Fin N → Fˣ) (α : 𝕃) : ∃ y : Fin N → 𝕃, ∑ j, algebraMap F 𝕃 (w j) * y j ^ 2 = α := by
  obtain ⟨z, hz0, hz⟩ := hTL (Fin.cons (-α) fun j => algebraMap F 𝕃 (w j))
  rw [Fin.sum_univ_succ] at hz
  simp only [Fin.cons_zero, Fin.cons_succ] at hz
  by_cases h0 : z 0 = 0
  · let q : RegularFormPresentation 𝕃 := ⟨N, fun j => Units.map (algebraMap F 𝕃) (w j)⟩
    have hiso : ¬ (presentedForm q).Anisotropic := by
      rw [QuadraticMap.not_anisotropic_iff_exists]
      refine ⟨fun j => z j.succ, fun h => hz0 (funext fun j => ?_), ?_⟩
      · refine Fin.cases h0 (fun k => ?_) j
        simpa using congrFun h k
      · rw [presentedForm_apply]
        simpa [q, h0, _root_.sq] using hz
    obtain ⟨v, hv⟩ := (represents_iff _ _).1
      (represents_of_nondegenerate_of_not_anisotropic _ (nondegenerate_presentedForm q) hiso α)
    refine ⟨v, ?_⟩
    rw [← hv, presentedForm_apply]
    simp [q, _root_.sq]
  · refine ⟨fun j => z j.succ / z 0, ?_⟩
    have : ∑ j, algebraMap F 𝕃 (w j) * z j.succ ^ 2 = α * z 0 ^ 2 := by
      linear_combination hz
    simp only [div_pow, mul_div_assoc', ← Finset.sum_div, this]
    field_simp

/-- The final computation of P–D 3.4.8.1: if an anisotropic diagonal form `τ` satisfies
`τ(a) - τ(b) = 1` and `2 B(a, b) = x`, then `1 + x²` is a quotient of two values of `τ`. -/
private theorem classRepresents_one_add_sq_of_re_im [Invertible (2 : F)] {n : ℕ}
    {c : Fin n → Fˣ} {w : Fin (2 ^ n) → Fˣ}
    (hp : Quotient.mk (regularFormSetoid F) ⟨2 ^ n, w⟩ = pfisterProduct c)
    (hτ : (presentedForm (⟨2 ^ n, w⟩ : RegularFormPresentation F)).Anisotropic)
    {a b : Fin (2 ^ n) → F} {x : F}
    (h1 : ∑ j, (w j : F) * (a j * a j) - ∑ j, (w j : F) * (b j * b j) = 1)
    (h2 : 2 * ∑ j, (w j : F) * (a j * b j) = x) :
    ClassRepresents (pfisterProduct c) (1 + x ^ 2) := by
  set A := ∑ j, (w j : F) * (a j * a j) with hAdef
  set B := ∑ j, (w j : F) * (a j * b j) with hBdef
  set C := ∑ j, (w j : F) * (b j * b j) with hCdef
  have hval (v : Fin (2 ^ n) → F) :
      ClassRepresents (pfisterProduct c) (presentedForm ⟨2 ^ n, w⟩ v) := by
    rw [← hp, classRepresents_mk]
    exact ⟨v, rfl⟩
  by_cases hA : A = 0
  · have ha : a = 0 := hτ a (by rw [presentedForm_apply]; exact hA)
    have hx : x = 0 := by rw [← h2, hBdef, ha]; simp
    simpa [hx] using classRepresents_pfisterProduct_one c
  have hv : presentedForm ⟨2 ^ n, w⟩ ((A - C) • a + (2 * B) • b) = A * (1 + x ^ 2) := by
    rw [presentedForm_apply]
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    rw [sum_weighted_mul_add_mul_sq, ← hAdef, ← hBdef, ← hCdef]
    linear_combination (A * (A - C + 1)) * h1 + (A * (2 * B + x)) * h2
  have hAv : presentedForm ⟨2 ^ n, w⟩ a = A := by rw [presentedForm_apply]
  have := (hval ((A - C) • a + (2 * B) • b)).mul_of_pfisterProduct (hval a).inv
  rw [hv, hAv] at this
  convert this using 1
  field_simp

/-- **Prestel–Delzell 3.4.8, two-squares step.** Let `F` be semireal, and suppose every diagonal
form in `2ⁿ + 1` variables over `F(i)` is isotropic. Then every `n`-fold Pfister form over `F`
represents every `1 + x²`. -/
theorem classRepresents_pfisterProduct_one_add_sq [Invertible (2 : F)] [IsSemireal F] {n : ℕ}
    (hTL : ∀ w : Fin (2 ^ n + 1) → QuadraticAlgebra F (-1) 0,
      ∃ z : Fin (2 ^ n + 1) → QuadraticAlgebra F (-1) 0, z ≠ 0 ∧ ∑ j, w j * z j ^ 2 = 0)
    (c : Fin n → Fˣ) (x : F) : ClassRepresents (pfisterProduct c) (1 + x ^ 2) := by
  by_cases hτ : (pfisterProduct c).Anisotropic
  swap
  · exact classRepresents_of_not_anisotropic hτ _
  obtain ⟨⟨N, w⟩, hp⟩ := Quotient.exists_rep (pfisterProduct c)
  have hN : N = 2 ^ n := by
    have := rank_pfisterProduct c
    rwa [← hp, RegularFormClass.rank_mk] at this
  subst hN
  rw [← hp, RegularFormClass.anisotropic_mk] at hτ
  obtain ⟨y, hy⟩ := exists_sum_algebraMap_mul_sq_eq hTL w ⟨1, x⟩
  have hre := congrArg (reₗ (R := F) (a := (-1 : F)) (b := 0)) hy
  have him := congrArg (imₗ (R := F) (a := (-1 : F)) (b := 0)) hy
  simp only [map_sum, reₗ_apply, imₗ_apply, re_algebraMap_mul_sq, im_algebraMap_mul_sq] at hre him
  refine classRepresents_one_add_sq_of_re_im hp hτ (a := fun j => (y j).re)
    (b := fun j => (y j).im) ?_ ?_
  · rw [← Finset.sum_sub_distrib]
    exact hre
  · rw [Finset.mul_sum]
    exact him

/-- **Pfister's bound, abstract form.** Let `F` be semireal, and suppose every diagonal form in
`2ⁿ + 1` variables over `F(i)` is isotropic. Then every sum of squares in `F` is a sum of `2ⁿ`
squares. -/
theorem exists_eq_sum_sq_of_isSumSq_of_isotropic [IsSemireal F] {n : ℕ}
    (hTL : ∀ w : Fin (2 ^ n + 1) → QuadraticAlgebra F (-1) 0,
      ∃ z : Fin (2 ^ n + 1) → QuadraticAlgebra F (-1) 0, z ≠ 0 ∧ ∑ j, w j * z j ^ 2 = 0)
    {f : F} (hf : IsSumSq f) : ∃ v : Fin (2 ^ n) → F, f = ∑ i, v i ^ 2 := by
  have hreal (x : F) : 1 + x ^ 2 ≠ 0 :=
    IsSemireal.one_add_ne_zero (by rw [_root_.sq]; exact IsSumSq.mul_self x)
  have h2 : (2 : F) ≠ 0 := fun h => hreal 1 (by rw [one_pow, one_add_one_eq_two, h])
  let : Invertible (2 : F) := invertibleOfNonzero h2
  exact classRepresents_pfisterProduct_one_iff.1 <| classRepresents_pfisterProduct_one_of_isSumSq
    hreal (classRepresents_pfisterProduct_one_add_sq hTL) hf

end TwoSquares

section Complexify

variable {R : Type*} [Field R] {n : ℕ}

local notation "𝔸" => MvPolynomial (Fin n) R
local notation "𝔽" => FractionRing (MvPolynomial (Fin n) R)

/-- The coefficientwise map `S[i] → T[i]` induced by a ring map `S → T`. -/
@[expose] def quadraticAlgebraMap {S T : Type*} [CommRing S] [CommRing T] (f : S →+* T) :
    QuadraticAlgebra S (-1) 0 →+* QuadraticAlgebra T (-1) 0 where
  toFun z := ⟨f z.re, f z.im⟩
  map_one' := by ext <;> simp
  map_mul' _ _ := by ext <;> simp
  map_zero' := by ext <;> simp
  map_add' _ _ := by ext <;> simp

/-- Real part of `quadraticAlgebraMap`. -/
@[simp]
theorem re_quadraticAlgebraMap {S T : Type*} [CommRing S] [CommRing T] (f : S →+* T)
    (z : QuadraticAlgebra S (-1) 0) : (quadraticAlgebraMap f z).re = f z.re := rfl

/-- Imaginary part of `quadraticAlgebraMap`. -/
@[simp]
theorem im_quadraticAlgebraMap {S T : Type*} [CommRing S] [CommRing T] (f : S →+* T)
    (z : QuadraticAlgebra S (-1) 0) : (quadraticAlgebraMap f z).im = f z.im := rfl

/-- The ring map `R[i][x₁, …, xₙ] → R(x₁, …, xₙ)[i]`. -/
noncomputable def complexifyHom :
    MvPolynomial (Fin n) (QuadraticAlgebra R (-1) 0) →+* QuadraticAlgebra 𝔽 (-1) 0 :=
  eval₂Hom (quadraticAlgebraMap ((algebraMap 𝔸 𝔽).comp C))
    fun i => algebraMap 𝔽 (QuadraticAlgebra 𝔽 (-1) 0) (algebraMap 𝔸 𝔽 (X i))

/-- `complexifyHom` on polynomials with coefficients in `R`. -/
theorem complexifyHom_map (p : 𝔸) :
    complexifyHom (map (algebraMap R (QuadraticAlgebra R (-1) 0)) p) =
      algebraMap 𝔽 (QuadraticAlgebra 𝔽 (-1) 0) (algebraMap 𝔸 𝔽 p) := by
  rw [← RingHom.comp_apply, ← RingHom.comp_apply (algebraMap 𝔽 _)]
  congr 1
  refine MvPolynomial.ringHom_ext (fun r => ?_) fun i => ?_
  · simp only [complexifyHom, RingHom.comp_apply, map_C, eval₂Hom_C]
    ext <;> simp
  · simp [complexifyHom]

/-- `complexifyHom` sends the constant `i` to `i`. -/
theorem complexifyHom_C_omega :
    complexifyHom (C (ω : QuadraticAlgebra R (-1) 0)) = (ω : QuadraticAlgebra 𝔽 (-1) 0) := by
  simp only [complexifyHom, eval₂Hom_C]
  ext <;> simp

/-- Every polynomial over `R[i]` is `P₁ + i P₂` with `P₁, P₂` over `R`. -/
theorem exists_eq_map_add_C_omega_mul_map
    (P : MvPolynomial (Fin n) (QuadraticAlgebra R (-1) 0)) :
    ∃ P₁ P₂ : 𝔸, P = map (algebraMap R _) P₁ + C ω * map (algebraMap R _) P₂ := by
  induction P using MvPolynomial.induction_on with
  | C c =>
    refine ⟨C c.re, C c.im, ?_⟩
    simp only [map_C, ← MvPolynomial.C_mul, ← MvPolynomial.C_add]
    congr 1
    ext <;> simp
  | add P Q hP hQ =>
    obtain ⟨P₁, P₂, rfl⟩ := hP
    obtain ⟨Q₁, Q₂, rfl⟩ := hQ
    exact ⟨P₁ + Q₁, P₂ + Q₂, by simp only [map_add]; ring⟩
  | mul_X P i hP =>
    obtain ⟨P₁, P₂, rfl⟩ := hP
    exact ⟨P₁ * X i, P₂ * X i, by simp only [map_mul, map_X]; ring⟩

/-- `complexifyHom (P₁ + i P₂) = P₁ + i P₂` in `R(x₁, …, xₙ)[i]`. -/
theorem complexifyHom_apply_eq (P₁ P₂ : 𝔸) :
    complexifyHom (map (algebraMap R (QuadraticAlgebra R (-1) 0)) P₁ +
      C ω * map (algebraMap R _) P₂) = ⟨algebraMap 𝔸 𝔽 P₁, algebraMap 𝔸 𝔽 P₂⟩ := by
  rw [map_add, map_mul, complexifyHom_map, complexifyHom_map, complexifyHom_C_omega]
  ext <;> simp

/-- `complexifyHom` is injective. -/
theorem complexifyHom_injective : Function.Injective (complexifyHom (R := R) (n := n)) := by
  rw [injective_iff_map_eq_zero]
  intro P hP
  obtain ⟨P₁, P₂, rfl⟩ := exists_eq_map_add_C_omega_mul_map P
  rw [complexifyHom_apply_eq] at hP
  have h1 : algebraMap 𝔸 𝔽 P₁ = 0 := congrArg QuadraticAlgebra.re hP
  have h2 : algebraMap 𝔸 𝔽 P₂ = 0 := congrArg QuadraticAlgebra.im hP
  rw [IsFractionRing.to_map_eq_zero_iff] at h1 h2
  simp [h1, h2]

/-- Every element of `R(x₁, …, xₙ)[i]` is a quotient of two values of `complexifyHom`. -/
theorem exists_complexifyHom_div [Fact (∀ r : 𝔽, r ^ 2 ≠ -1 + 0 * r)]
    (z : QuadraticAlgebra 𝔽 (-1) 0) :
    ∃ x y, z = complexifyHom (R := R) (n := n) x / complexifyHom y := by
  obtain ⟨p₁, q₁, hq₁, h1⟩ := IsFractionRing.div_surjective (A := 𝔸) z.re
  obtain ⟨p₂, q₂, hq₂, h2⟩ := IsFractionRing.div_surjective (A := 𝔸) z.im
  have hq₁' : algebraMap 𝔸 𝔽 q₁ ≠ 0 :=
    IsFractionRing.to_map_ne_zero_of_mem_nonZeroDivisors hq₁
  have hq₂' : algebraMap 𝔸 𝔽 q₂ ≠ 0 :=
    IsFractionRing.to_map_ne_zero_of_mem_nonZeroDivisors hq₂
  refine ⟨map (algebraMap R _) (p₁ * q₂) + C ω * map (algebraMap R _) (p₂ * q₁),
    map (algebraMap R _) (q₁ * q₂), ?_⟩
  rw [complexifyHom_apply_eq, complexifyHom_map]
  have hd : algebraMap 𝔽 (QuadraticAlgebra 𝔽 (-1) 0) (algebraMap 𝔸 𝔽 (q₁ * q₂)) ≠ 0 := by
    simp [hq₁', hq₂']
  rw [eq_div_iff hd]
  ext
  · simp only [map_mul, re_mul, ← h1, algebraMap_re, algebraMap_im, mul_zero, add_zero, neg_mul,
      one_mul, im_mul, zero_mul]
    field_simp
  · simp only [map_mul, im_mul, algebraMap_re, algebraMap_im, mul_zero, zero_mul, add_zero, ← h2,
      re_mul, zero_add]
    field_simp

open scoped TauCeti.RealClosure in
/-- **Tsen–Lang over `R(x₁, …, xₙ)(i)`.** For `R` real closed, every diagonal form in more than
`2ⁿ` variables over `R(x₁, …, xₙ)(i)` is isotropic. -/
theorem exists_ne_zero_sum_mul_sq_eq_zero_complexify [LinearOrder R] [IsStrictOrderedRing R]
    [IsRealClosed R] [IsSemireal 𝔽] {m : ℕ} (hm : 2 ^ n < m)
    (w : Fin m → QuadraticAlgebra 𝔽 (-1) 0) :
    ∃ z : Fin m → QuadraticAlgebra 𝔽 (-1) 0, z ≠ 0 ∧ ∑ j, w j * z j ^ 2 = 0 := by
  let : Algebra (MvPolynomial (Fin n) (QuadraticAlgebra R (-1) 0)) (QuadraticAlgebra 𝔽 (-1) 0) :=
    complexifyHom.toAlgebra
  have : FaithfulSMul (MvPolynomial (Fin n) (QuadraticAlgebra R (-1) 0))
      (QuadraticAlgebra 𝔽 (-1) 0) :=
    (faithfulSMul_iff_algebraMap_injective _ _).2 complexifyHom_injective
  have := IsFractionRing.of_field (MvPolynomial (Fin n) (QuadraticAlgebra R (-1) 0))
    (QuadraticAlgebra 𝔽 (-1) 0) exists_complexifyHom_div
  exact exists_ne_zero_sum_mul_sq_eq_zero_of_isFractionRing
    (K := QuadraticAlgebra R (-1) 0) hm w

end Complexify

variable {R : Type*} [Field R] [LinearOrder R] [IsStrictOrderedRing R] [IsRealClosed R]

/-- `R(x₁, …, xₙ)` is semireal for a real closed field `R`. -/
theorem isSemireal_fractionRing_mvPolynomial (n : ℕ) :
    IsSemireal (FractionRing (MvPolynomial (Fin n) R)) :=
  SumSqAnisotropic.isSemireal <|
    (MvPolynomial.sumSqAnisotropic (sumSqAnisotropic_of_isSemireal R) n).of_isFractionRing

/-- **Pfister's theorem.** For `R` real closed, every sum of squares in `R(x₁, …, xₙ)` is a sum of
`2ⁿ` squares. -/
theorem exists_eq_sum_sq_of_isSumSq_fractionRing {n : ℕ}
    {f : FractionRing (MvPolynomial (Fin n) R)} (hf : IsSumSq f) :
    ∃ v : Fin (2 ^ n) → FractionRing (MvPolynomial (Fin n) R), f = ∑ i, v i ^ 2 := by
  have := isSemireal_fractionRing_mvPolynomial (R := R) n
  exact exists_eq_sum_sq_of_isSumSq_of_isotropic
    (exists_ne_zero_sum_mul_sq_eq_zero_complexify (Nat.lt_succ_self _)) hf

end POLY
