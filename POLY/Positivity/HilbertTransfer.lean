/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import Mathlib.FieldTheory.IsRealClosed.Basic
public import Mathlib.RingTheory.Algebraic.Defs
public import POLY.Positivity.Basic
public import POLY.Positivity.QuarticCoords

import Mathlib.Algebra.MvPolynomial.Monad
import Mathlib.Algebra.Order.Archimedean.Basic
import Mathlib.Algebra.Order.CompleteField
import Mathlib.Algebra.Ring.Subsemiring.Order
import Mathlib.FieldTheory.AlgebraicClosure
import Mathlib.FieldTheory.IsRealClosed.Real
import Mathlib.FieldTheory.Minpoly.Basic
import POLY.Positivity.ArtinLang
import POLY.Positivity.HilbertTernary
import POLY.Positivity.Positivstellensatz
import POLY.Positivity.QuarticBad

/-!
# Hilbert's theorem on ternary quartics over real closed fields

Every psd ternary quartic form over a real closed field is a sum of three squares of quadratic
forms. Over `ℝ`, forms with a nontrivial zero are handled by Pfister's construction
(`POLY.MvPolynomial.exists_sum_three_sq_of_eval_eq_zero`, valid over every real closed field) and
positive definite forms by the continuity argument of `POLY.Positivity.QuarticBad`.

The statement is transferred from `ℝ` to an arbitrary real closed field `R` by specialization.
If a psd quartic form `f` over `R` were not a sum of three squares, the Positivstellensatz would
give algebraic certificates for `f ≥ 0` (`p f = f²ᵐ + q` with sums of squares `p, q`) and for
the insolvability of the coefficient equations of `f = g₀² + g₁² + g₂²` (`-1` is a sum of
squares modulo these equations). Their finitely many coefficients generate a finitely generated
algebra over the real algebraic numbers `K ⊆ R`; the Artin–Lang homomorphism theorem maps it to
`K`, and `K` embeds in `ℝ` since it is archimedean (`POLY.exists_ringHom_real`). The images of the
certificates show that the specialized form over `ℝ` is psd and not a sum of three squares,
contradicting the theorem over `ℝ`.

## Main results

* `POLY.exists_ringHom_real`: finitely many elements of a real closed field lie in a subring
  with a ring homomorphism to `ℝ`.
* `POLY.MvPolynomial.exists_sum_three_sq_of_mem_psdForms`: psd ternary quartics over a real
  closed field are sums of three squares of quadratic forms.
* `POLY.MvPolynomial.exists_sum_three_sq_of_pos`: the positive definite case.
* `POLY.MvPolynomial.isSumSq_of_mem_psdForms_fin_three`: psd ternary quartics over a real closed
  field are sums of squares.

## References

* S. Lang, *Algebra*, revised third edition, Chapter XI, §3, Theorem 3.1, pp. 457–460
  (the Artin–Lang homomorphism theorem).
* J. Bochnak, M. Coste, M.-F. Roy, *Real Algebraic Geometry*, Theorem 4.4.2, p. 92
  (Positivstellensatz), Theorem 6.3.7, p. 114 (Hilbert's theorem).
* A. Pfister, C. Scheiderer, *An elementary proof of Hilbert's theorem on ternary quartics*,
  J. Algebra 371 (2012), 1–25.
* V. V. Prasolov, *Polynomials*, Theorem 7.1.8, p. 253.
-/

public section

open MvPolynomial

namespace POLY

/-- An element of an ordered field that is algebraic over `ℚ` is bounded above by a natural
number. -/
theorem exists_le_natCast_of_isAlgebraic {K : Type*} [Field K] [LinearOrder K]
    [IsStrictOrderedRing K] {x : K} (hx : IsAlgebraic ℚ x) : ∃ n : ℕ, x ≤ n := by
  set P := minpoly ℚ x
  set p := P.map (algebraMap ℚ K)
  have hmon : p.Monic := (minpoly.monic hx.isIntegral).map _
  have hp : p.eval x = 0 := by
    rw [Polynomial.eval_map_algebraMap]; exact minpoly.aeval ℚ x
  set d := p.natDegree
  set B : K := ∑ i ∈ Finset.range d, |p.coeff i|
  obtain ⟨n, hn⟩ := exists_nat_ge (1 + ∑ i ∈ Finset.range d, |P.coeff i|)
  have hB : B = ((∑ i ∈ Finset.range d, |P.coeff i| : ℚ) : K) := by
    simp [B, p, Polynomial.coeff_map]
  refine ⟨n, le_trans ?_ (show (1 : K) + B ≤ n by rw [hB]; exact_mod_cast hn)⟩
  by_contra! hlt
  have hB0 : 0 ≤ B := Finset.sum_nonneg fun _ _ => abs_nonneg _
  have hx1 : 1 ≤ x := by linarith
  have hx0 : 0 < x := by linarith
  set s := ∑ i ∈ Finset.range d, p.coeff i * x ^ i
  have heval : p.eval x = s + x ^ d := by
    rw [Polynomial.eval_eq_sum_range, Finset.sum_range_succ, hmon.coeff_natDegree, one_mul]
  have hbound : x * |s| ≤ B * x ^ d := by
    calc x * |s| ≤ x * ∑ i ∈ Finset.range d, |p.coeff i| * x ^ i := by
          gcongr
          refine (Finset.abs_sum_le_sum_abs _ _).trans
            (le_of_eq (Finset.sum_congr rfl fun i _ => ?_))
          rw [abs_mul, abs_pow, abs_of_pos hx0]
      _ = ∑ i ∈ Finset.range d, |p.coeff i| * x ^ (i + 1) := by
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ => by ring
      _ ≤ ∑ i ∈ Finset.range d, |p.coeff i| * x ^ d :=
          Finset.sum_le_sum fun i hi => mul_le_mul_of_nonneg_left
            (pow_le_pow_right₀ hx1 (Finset.mem_range.1 hi)) (abs_nonneg _)
      _ = B * x ^ d := by rw [Finset.sum_mul]
  have hxd : 0 < x ^ d := pow_pos hx0 d
  have hs : |s| < x ^ d := by
    by_contra! h
    have : x * x ^ d ≤ B * x ^ d := (mul_le_mul_of_nonneg_left h hx0.le).trans hbound
    have : x ≤ B := le_of_mul_le_mul_right this hxd
    linarith
  have := neg_abs_le s
  linarith

/-- **Specialization to `ℝ`.** Finitely many elements of a real closed field lie in a subring
that admits a ring homomorphism to `ℝ`. -/
theorem exists_ringHom_real {R : Type*} [Field R] [LinearOrder R] [IsStrictOrderedRing R]
    [IsRealClosed R] (T : Finset R) : ∃ (S : Subring R) (_ : S →+* ℝ), (T : Set R) ⊆ S := by
  let K := algebraicClosure ℚ R
  have : IsRealClosed K := isRealClosed_algebraicClosure ℚ
  have : Archimedean K := archimedean_iff_nat_le.2 fun x => by
    obtain ⟨n, hn⟩ := exists_le_natCast_of_isAlgebraic (mem_algebraicClosure_iff.1 x.2)
    exact ⟨n, by exact_mod_cast hn⟩
  let A := Algebra.adjoin K (T : Set R)
  have : Algebra.FiniteType K A :=
    (Subalgebra.fg_iff_finiteType A).1 (Subalgebra.fg_adjoin_finset T)
  obtain ⟨ψ⟩ := artin_lang (R := K) (L := R) A.val
  exact ⟨A.toSubring,
    (ConditionallyCompleteLinearOrderedField.inducedOrderRingHom K ℝ : K →+* ℝ).comp ψ.toRingHom,
    Algebra.subset_adjoin⟩

namespace MvPolynomial

/-- Positive definite ternary quartics over `ℝ` are sums of three squares of quadratic forms.
This is a step of the proof over `ℝ` (the continuity argument along a segment from
`x⁴ + y⁴ + z⁴` of `POLY.MvPolynomial.mem_range_sumSqMap_of_pos`); the statement over every real
closed field is `exists_sum_three_sq_of_pos`. -/
private theorem exists_sum_three_sq_of_pos_real {f : MvPolynomial (Fin 3) ℝ}
    (hf : f.IsHomogeneous 4) (hpos : ∀ x : Fin 3 → ℝ, x ≠ 0 → 0 < eval x f) :
    ∃ g : Fin 3 → MvPolynomial (Fin 3) ℝ, (∀ i, (g i).IsHomogeneous 2) ∧ f = ∑ i, g i ^ 2 := by
  have hf' := formPoly_formCoord hf
  obtain ⟨g, hg⟩ := mem_range_sumSqMap_of_pos (y := formCoord 4 f) (by rwa [hf'])
  refine ⟨fun i => formPoly 2 (g i), fun i => isHomogeneous_formPoly _, ?_⟩
  rw [← formPoly_sumSqMap, hg, hf']

/-- Hilbert's theorem on ternary quartics over `ℝ`: a step of the proof of
`exists_sum_three_sq_of_mem_psdForms`, which transfers it to every real closed field. A form
with a nontrivial zero is handled by `exists_sum_three_sq_of_eval_eq_zero`
(Pfister–Scheiderer, Proposition 2.4), a positive definite one by the continuity argument. -/
private theorem exists_sum_three_sq_of_mem_psdForms_real {f : MvPolynomial (Fin 3) ℝ}
    (hf : f ∈ psdForms (Fin 3) ℝ 4) :
    ∃ g : Fin 3 → MvPolynomial (Fin 3) ℝ, (∀ i, (g i).IsHomogeneous 2) ∧ f = ∑ i, g i ^ 2 := by
  by_cases hz : ∃ v : Fin 3 → ℝ, v ≠ 0 ∧ eval v f = 0
  · obtain ⟨v, hv, h0⟩ := hz
    exact exists_sum_three_sq_of_eval_eq_zero hf hv h0
  push Not at hz
  exact exists_sum_three_sq_of_pos_real (mem_psdForms.1 hf).1 fun x hx =>
    lt_of_le_of_ne ((mem_psdForms.1 hf).2.nonneg x) (hz x hx).symm

/-- The ternary quadratic form with coefficient vector `c`. -/
private noncomputable def quadOf {A : Type*} [CommRing A] (c : FormIdx 2 → A) :
    MvPolynomial (Fin 3) A :=
  ∑ v, monomial (FormIdx.exp v) (c v)

/-- `quadOf c` is a quadratic form. -/
private theorem isHomogeneous_quadOf {A : Type*} [CommRing A] (c : FormIdx 2 → A) :
    (quadOf c).IsHomogeneous 2 :=
  IsHomogeneous.sum _ _ _ fun v _ => by
    simpa [FormIdx.degree_exp] using isHomogeneous_monomial (R := A) (c v) (FormIdx.degree_exp v)

/-- The coefficient equations of `f = g₀² + g₁² + g₂²` in the coefficients of the quadratic
forms `gᵢ`. -/
private noncomputable def quadEqn {A : Type*} [CommRing A] (f : MvPolynomial (Fin 3) A)
    (α : FormIdx 4) : MvPolynomial (Fin 3 × FormIdx 2) A :=
  (map C f - ∑ i, quadOf (fun v => (X (i, v) : MvPolynomial (Fin 3 × FormIdx 2) A)) ^ 2).coeff
    (FormIdx.exp α)

/-- `quadOf` commutes with ring homomorphisms. -/
private theorem map_quadOf {A B : Type*} [CommRing A] [CommRing B] (φ : A →+* B)
    (c : FormIdx 2 → A) : map φ (quadOf c) = quadOf (φ ∘ c) := by
  simp [quadOf, map_sum, map_monomial]

/-- The coefficient equations commute with ring homomorphisms. -/
private theorem map_quadEqn {A B : Type*} [CommRing A] [CommRing B] (φ : A →+* B)
    (f : MvPolynomial (Fin 3) A) (α : FormIdx 4) :
    map φ (quadEqn f α) = quadEqn (map φ f) α := by
  rw [quadEqn, quadEqn, ← coeff_map, map_sub, map_map, map_comp_C, ← map_map, map_sum]
  simp only [map_pow, map_quadOf, Function.comp_def, map_X]

/-- The value of the coefficient equations at `c` is a coefficient of
`f - ∑ᵢ (quadOf cᵢ)²`. -/
private theorem eval_quadEqn {A : Type*} [CommRing A] (f : MvPolynomial (Fin 3) A)
    (α : FormIdx 4) (c : Fin 3 × FormIdx 2 → A) :
    eval c (quadEqn f α) = (f - ∑ i, quadOf (fun v => c (i, v)) ^ 2).coeff (FormIdx.exp α) := by
  rw [quadEqn, ← coeff_map, map_sub, map_map, map_sum]
  simp only [map_pow, map_quadOf, Function.comp_def, eval_X]
  have hC : (eval c).comp C = RingHom.id A := by ext; simp
  rw [hC, map_id]

/-- A quartic form all of whose coefficients vanish is zero. -/
private theorem eq_zero_of_coeff_formIdx {A : Type*} [CommRing A] {P : MvPolynomial (Fin 3) A}
    (hP : P.IsHomogeneous 4) (h : ∀ α : FormIdx 4, P.coeff (FormIdx.exp α) = 0) : P = 0 := by
  refine MvPolynomial.ext _ _ fun m => ?_
  by_cases hm : m.degree = 4
  · have hv : Finsupp.equivFunOnFinite m ∈ Finset.Nat.antidiagonalTuple 3 4 := by
      rw [Finset.Nat.mem_antidiagonalTuple, ← hm, Finsupp.degree_eq_sum]
      simp
    have : m = FormIdx.exp (⟨_, hv⟩ : FormIdx 4) := by simp [FormIdx.exp]
    rw [this, h]; simp
  · simpa using hP.coeff_eq_zero (by simpa [Finsupp.degree_eq_weight_one] using hm)


/-- A polynomial `F` over an ordered field with `(∑ bⱼ²) F = F²ᵐ + ∑ dⱼ²` is psd. -/
private theorem posSemidef_of_mul_eq {K σ : Type*} [Field K] [LinearOrder K]
    [IsStrictOrderedRing K] {F : MvPolynomial σ K} {k₁ k₂ : ℕ} (m : ℕ)
    (b : Fin k₁ → MvPolynomial σ K) (d : Fin k₂ → MvPolynomial σ K)
    (h : (∑ j, b j ^ 2) * F = F ^ (2 * m) + ∑ j, d j ^ 2) : PosSemidef F :=
  posSemidef_iff.2 fun x => by
    by_contra! hx
    have := congrArg (eval x) h
    simp only [map_add, map_sum, map_pow, map_mul] at this
    have h1 : (∑ j, eval x (b j) ^ 2) * eval x F ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos (Finset.sum_nonneg fun _ _ => sq_nonneg _) hx.le
    have h2 : 0 < eval x F ^ (2 * m) + ∑ j, eval x (d j) ^ 2 :=
      add_pos_of_pos_of_nonneg ((even_two_mul m).pow_pos hx.ne)
        (Finset.sum_nonneg fun _ _ => sq_nonneg _)
    linarith

/-- Over `ℝ`, the coefficient equations of `F = g₀² + g₁² + g₂²` for a psd quartic form `F`
admit no certificate of insolvability `∑ aⱼ² + 1 + ∑ uₐ Eₐ = 0`, since they have a real
solution (`exists_sum_three_sq_of_mem_psdForms_real`). -/
private theorem not_sum_sq_add_one_add_quadEqn_eq_zero {F : MvPolynomial (Fin 3) ℝ}
    (hF : F ∈ psdForms (Fin 3) ℝ 4) {k : ℕ} (a : Fin k → MvPolynomial (Fin 3 × FormIdx 2) ℝ)
    (u : FormIdx 4 → MvPolynomial (Fin 3 × FormIdx 2) ℝ) :
    ∑ j, a j ^ 2 + 1 + ∑ α, u α * quadEqn F α ≠ 0 := by
  intro h
  obtain ⟨g, hg, hFg⟩ := exists_sum_three_sq_of_mem_psdForms_real hF
  set c : Fin 3 × FormIdx 2 → ℝ := fun iv => (g iv.1).coeff (FormIdx.exp iv.2)
  have hc (i : Fin 3) : quadOf (fun v => c (i, v)) = g i := formPoly_formCoord (hg i)
  have hc0 (α : FormIdx 4) : eval c (quadEqn F α) = 0 := by
    rw [eval_quadEqn]
    simp only [hc, ← hFg, sub_self]
    simp
  have := congrArg (eval c) h
  simp only [map_add, map_sum, map_pow, map_mul, map_one, map_zero, hc0, mul_zero,
    Finset.sum_const_zero, add_zero] at this
  have : 0 ≤ ∑ j, eval c (a j) ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
  linarith

variable {R : Type*} [Field R] [LinearOrder R] [IsStrictOrderedRing R] [IsRealClosed R]

omit [LinearOrder R] [IsStrictOrderedRing R] [IsRealClosed R] in
/-- A polynomial whose coefficients lie in a subring `S` comes from a polynomial over `S`. -/
private theorem exists_map_eq {σ : Type*} (S : Subring R) {P : MvPolynomial σ R}
    (h : ∀ x ∈ P.coeffs, x ∈ S) : ∃ P' : MvPolynomial σ S, map S.subtype P' = P :=
  mem_range_map_iff_coeffs_subset.2 fun x hx => ⟨⟨x, h x hx⟩, rfl⟩

/-- **Hilbert's theorem on ternary quartics.** Every psd ternary quartic form over a real closed
field is a sum of three squares of quadratic forms (Prasolov, Theorem 7.1.8, p. 253, over `ℝ`;
Bochnak–Coste–Roy, Theorem 6.3.7, p. 114). The case `R = ℝ` is proved first: a form with a
nontrivial zero by `exists_sum_three_sq_of_eval_eq_zero`, a positive definite one by the
continuity argument of `POLY.MvPolynomial.mem_range_sumSqMap_of_pos`. For general `R`, if `f` is
not a sum of three squares, the Positivstellensatz gives certificates for `f ≥ 0` and for the
insolvability of the coefficient equations of `f = g₀² + g₁² + g₂²`; specializing their finitely
many coefficients to `ℝ` (`POLY.exists_ringHom_real`) gives a psd quartic form over `ℝ` that is
not a sum of three squares, contradicting the case `R = ℝ`. -/
theorem exists_sum_three_sq_of_mem_psdForms {f : MvPolynomial (Fin 3) R}
    (hf : f ∈ psdForms (Fin 3) R 4) :
    ∃ g : Fin 3 → MvPolynomial (Fin 3) R, (∀ i, (g i).IsHomogeneous 2) ∧ f = ∑ i, g i ^ 2 := by
  classical
  obtain ⟨hhom, hpsd⟩ := mem_psdForms.1 hf
  by_contra hno
  -- the coefficient system of `f = g₀² + g₁² + g₂²` has no solution over `R`
  have hempty : {c : Fin 3 × FormIdx 2 → R |
      (∀ j : Empty, 0 ≤ eval c (Empty.elim j : MvPolynomial (Fin 3 × FormIdx 2) R)) ∧
      (∀ k : Empty, eval c (Empty.elim k : MvPolynomial (Fin 3 × FormIdx 2) R) ≠ 0) ∧
      ∀ α, eval c (quadEqn f α) = 0} = ∅ := by
    refine Set.eq_empty_iff_forall_notMem.2 fun c hc => hno ⟨fun i => quadOf fun v => c (i, v),
      fun i => isHomogeneous_quadOf _, sub_eq_zero.1 (eq_zero_of_coeff_formIdx ?_ fun α => ?_)⟩
    · exact hhom.sub (IsHomogeneous.sum _ _ _ fun i _ => (isHomogeneous_quadOf _).pow 2)
    · rw [← eval_quadEqn]; exact hc.2.2 α
  obtain ⟨p, hp, m, q, hq, hpq⟩ := (positivstellensatz _ _ _).1 hempty
  obtain ⟨k₁, a, rfl⟩ := IsSumSq.exists_fin (isSumSq_of_mem_preordering_empty hp)
  obtain ⟨u, rfl⟩ := Ideal.mem_span_range_iff_exists_fun.1 hq
  simp only [Finset.univ_eq_empty, Finset.prod_empty, one_pow] at hpq
  -- a certificate for `f ≥ 0`
  obtain ⟨m', p', hp', q', hq', hpq'⟩ :=
    (nonneg_on_basicClosedSet_iff (Empty.elim : Empty → MvPolynomial (Fin 3) R) f).1
      fun x _ => hpsd.nonneg x
  obtain ⟨k₂, b, rfl⟩ := IsSumSq.exists_fin (isSumSq_of_mem_preordering_empty hp')
  obtain ⟨k₃, d, rfl⟩ := IsSumSq.exists_fin (isSumSq_of_mem_preordering_empty hq')
  -- specialize all coefficients to `ℝ`
  obtain ⟨S, θ, hT⟩ := exists_ringHom_real (f.coeffs ∪ Finset.univ.biUnion (fun j => (a j).coeffs) ∪
    Finset.univ.biUnion (fun α => (u α).coeffs) ∪ Finset.univ.biUnion (fun j => (b j).coeffs) ∪
    Finset.univ.biUnion (fun j => (d j).coeffs))
  have hmem {x : R} (hx : x ∈ f.coeffs ∨ (∃ j, x ∈ (a j).coeffs) ∨ (∃ α, x ∈ (u α).coeffs) ∨
      (∃ j, x ∈ (b j).coeffs) ∨ ∃ j, x ∈ (d j).coeffs) : x ∈ S :=
    hT (by simpa [or_assoc] using hx)
  obtain ⟨f', hf'⟩ := exists_map_eq S (P := f) fun x hx => hmem (.inl hx)
  choose a' ha' using fun j => exists_map_eq S (P := a j) fun x hx => hmem (.inr (.inl ⟨j, hx⟩))
  choose u' hu' using fun α => exists_map_eq S (P := u α) fun x hx =>
    hmem (.inr (.inr (.inl ⟨α, hx⟩)))
  choose b' hb' using fun j => exists_map_eq S (P := b j) fun x hx =>
    hmem (.inr (.inr (.inr (.inl ⟨j, hx⟩))))
  choose d' hd' using fun j => exists_map_eq S (P := d j) fun x hx =>
    hmem (.inr (.inr (.inr (.inr ⟨j, hx⟩))))
  have h₁ : ∑ j, a' j ^ 2 + 1 + ∑ α, u' α * quadEqn f' α = 0 := by
    apply map_injective S.subtype Subtype.val_injective
    simpa [map_quadEqn, ha', hu', hf'] using hpq
  have h₂ : (∑ j, b' j ^ 2) * f' = f' ^ (2 * m') + ∑ j, d' j ^ 2 := by
    apply map_injective S.subtype Subtype.val_injective
    simpa [hb', hd', hf'] using hpq'
  have h₁' := congrArg (map θ) h₁
  have h₂' := congrArg (map θ) h₂
  simp only [map_add, map_sum, map_pow, map_mul, map_one, map_zero, map_quadEqn] at h₁' h₂'
  set F := map θ f'
  have hFhom : F.IsHomogeneous 4 := by
    refine IsHomogeneous.map (fun {m} hm => hhom ?_) θ
    rwa [← hf', coeff_map, ne_eq, map_eq_zero_iff _ Subtype.val_injective]
  have hFpsd : PosSemidef F :=
    posSemidef_of_mul_eq m' (fun j => map θ (b' j)) (fun j => map θ (d' j)) h₂'
  exact not_sum_sq_add_one_add_quadEqn_eq_zero (mem_psdForms.2 ⟨hFhom, hFpsd⟩)
    (fun j => map θ (a' j)) (fun α => map θ (u' α)) h₁'

/-- **Positive definite ternary quartics.** Every ternary quartic form over a real closed field
that is positive on `R³ ∖ {0}` is a sum of three squares of quadratic forms (Hilbert 1888;
Pfister–Scheiderer, *An elementary proof of Hilbert's theorem on ternary quartics*, J. Algebra
371 (2012)); a special case of `exists_sum_three_sq_of_mem_psdForms`. -/
theorem exists_sum_three_sq_of_pos {f : MvPolynomial (Fin 3) R} (hf : f.IsHomogeneous 4)
    (hpos : ∀ x : Fin 3 → R, x ≠ 0 → 0 < eval x f) :
    ∃ g : Fin 3 → MvPolynomial (Fin 3) R, (∀ i, (g i).IsHomogeneous 2) ∧ f = ∑ i, g i ^ 2 := by
  refine exists_sum_three_sq_of_mem_psdForms (mem_psdForms.2 ⟨hf, posSemidef_iff.2 fun x => ?_⟩)
  rcases eq_or_ne x 0 with rfl | hx
  · rw [MvPolynomial.eval_zero, MvPolynomial.constantCoeff_eq, hf.coeff_eq_zero (by simp)]
  · exact (hpos x hx).le

/-- **Hilbert's theorem on ternary quartics, sums of squares.** Over a real closed field, every
psd ternary quartic form is a sum of squares (`exists_sum_three_sq_of_mem_psdForms`). -/
theorem isSumSq_of_mem_psdForms_fin_three {f : MvPolynomial (Fin 3) R}
    (hf : f ∈ psdForms (Fin 3) R 4) : IsSumSq f := by
  obtain ⟨g, -, rfl⟩ := exists_sum_three_sq_of_mem_psdForms hf
  exact IsSumSq.sum_sq Finset.univ g

end MvPolynomial

end POLY
