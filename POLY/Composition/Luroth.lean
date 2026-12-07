/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import Mathlib.FieldTheory.IntermediateField.Adjoin.Defs
public import Mathlib.FieldTheory.RatFunc.Basic
public import Mathlib.RingTheory.Coprime.Basic
public import POLY.Composition.Basic

import Mathlib.FieldTheory.IntermediateField.Adjoin.Algebra
import Mathlib.FieldTheory.IntermediateField.Adjoin.Basic
import Mathlib.FieldTheory.RatFunc.Luroth

/-!
# Lüroth's theorem for polynomials and the intermediate fields of `F(t)/F(f)`

Let `F` be a field and `t` an indeterminate. Mathlib proves Lüroth's theorem: every
intermediate field `F ⊊ K ⊆ F(t)` is `F(u)` for a rational function `u`
(`RatFunc.Luroth.eq_adjoin_generator`). This file proves its polynomial refinement and the
correspondence between decompositions of a polynomial `f` and the intermediate fields of
`F(t)/F(f)`:

* if `K` contains a nonconstant polynomial, then `K = F(u)` for a nonconstant polynomial `u`;
* a polynomial lies in `F(f)` exactly when it is `g ∘ f` for a polynomial `g`;
* the fields between `F(f)` and `F(t)` are exactly the `F(h)` with `f = g ∘ h`;
* `F(h) = F(h')` for polynomials exactly when `h' = λ ∘ h` with `λ` linear;
* hence `h ↦ F(h)` is a bijection from the normalized right components of `f` (monic with
  `h(0) = 0`) onto the intermediate fields of `F(t)/F(f)`, and `f` is indecomposable exactly
  when there is no field strictly between `F(f)` and `F(t)`.

Polynomials are viewed in `F(t)` through `algebraMap F[X] (RatFunc F)`.

The polynomial form of Lüroth's theorem is derived from Mathlib's version: after a Möbius
normalization the generator is `P/Q` with `P, Q` coprime and `deg Q < deg P`, and clearing
denominators in `p = A(P/Q)/B(P/Q)` (`POLY.Polynomial.homComp`) shows that `Q` is constant.
Membership `p ∈ F(f)` reduces to `p · s(f) = r(f)`, which is solved by induction
(`POLY.Polynomial.exists_comp_of_mul_comp_eq`).

## Main results

* `POLY.RatFunc.exists_polynomial_eq_adjoin`: the polynomial generator in Lüroth's theorem.
* `POLY.RatFunc.mem_adjoin_polynomial_iff`: `p ∈ F(f) ↔ p = g ∘ f` for some `g`.
* `POLY.RatFunc.le_iff_exists_comp_eq`: the intermediate fields of `F(t)/F(f)`.
* `POLY.RatFunc.adjoin_polynomial_eq_iff`: `F(h) = F(h') ↔ h' = λ ∘ h` with `λ` linear.
* `POLY.RatFunc.bijOn_adjoin_rightComponents`: decompositions up to linear normalization
  correspond to intermediate fields.
* `POLY.RatFunc.indecomposable_iff_forall_le`: `f` is indecomposable iff no field lies strictly
  between `F(f)` and `F(t)`.

## References

* A. Schinzel, *Polynomials with Special Regard to Reducibility*, Cambridge University Press
  (2000), Theorem 2 (Lüroth), p. 13, Theorem 4, p. 16, Lemmas 1 and 2, p. 18, and Corollary 3,
  p. 20.
* S. Roman, *Field Theory*, 2nd ed., Springer GTM 158 (2006), Theorem 4.4.1, p. 105.
-/

public section

open Polynomial IntermediateField

namespace POLY

namespace Polynomial

variable {F : Type*} [Field F]

/-- `q = q(0) + x (q div x)`. -/
theorem eq_C_add_X_mul_divByMonic_X (q : F[X]) : q = C (q.coeff 0) + X * (q /ₘ X) := by
  conv_lhs => rw [← modByMonic_add_div q X, modByMonic_X, ← coeff_zero_eq_eval_zero]

/-- **Polynomials in `F(f)`, polynomial form.** If `p · s(f) = r(f)` with `s ≠ 0` and `f`
nonconstant, then `p = g(f)` for a polynomial `g` (the key step of Schinzel, Lemma 1, p. 18). The
proof is by induction on `deg p + deg s`: if `s(0) = 0` one cancels a factor `f`; otherwise the
remainder of `p` modulo `f` is the constant `r(0)/s(0)`, and one passes to the quotient. -/
theorem exists_comp_of_mul_comp_eq {f : F[X]} (hf : 0 < f.natDegree) :
    ∀ N, ∀ p r s : F[X], p.natDegree + s.natDegree ≤ N → s ≠ 0 → p * s.comp f = r.comp f →
      ∃ g : F[X], p = g.comp f := by
  have hf0 : f ≠ 0 := by rintro rfl; simp at hf
  have hdvd0 : ∀ q : F[X], f ∣ q → q.natDegree < f.natDegree → q = 0 := fun q hq hlt ↦
    eq_zero_of_dvd_of_natDegree_lt hq hlt
  intro N
  induction N using Nat.strong_induction_on with
  | _ N ih =>
  intro p r s hN hs h
  have hs' := eq_C_add_X_mul_divByMonic_X s
  have hr' := eq_C_add_X_mul_divByMonic_X r
  set s' := s /ₘ X
  set r' := r /ₘ X
  by_cases hs0 : s.coeff 0 = 0
  · -- `s = x s'`
    rw [hs0, C_0, zero_add] at hs'
    have hs'0 : s' ≠ 0 := by rintro h0; rw [h0, mul_zero] at hs'; exact hs hs'
    have hdeg : s'.natDegree < s.natDegree := by
      rw [hs', natDegree_X_mul hs'0]; omega
    have hr0 : r.coeff 0 = 0 := by
      have : f ∣ C (r.coeff 0) := by
        refine ⟨p * s'.comp f - r'.comp f, ?_⟩
        have h2 := h
        rw [hs', hr', mul_comp, X_comp, add_comp, C_comp, mul_comp, X_comp] at h2
        linear_combination -h2
      have := hdvd0 _ this (by rw [natDegree_C]; exact hf)
      exact C_eq_zero.mp this
    rw [hr0, C_0, zero_add] at hr'
    have h' : p * s'.comp f = r'.comp f := by
      apply mul_left_cancel₀ hf0
      have h2 := h
      rw [hs', hr', mul_comp, X_comp, mul_comp, X_comp] at h2
      linear_combination h2
    exact ih (p.natDegree + s'.natDegree) (by omega) p r' s' le_rfl hs'0 h'
  · set c := r.coeff 0 / s.coeff 0 with hc
    have hp := (EuclideanDomain.div_add_mod p f).symm
    set p₁ := p / f
    set p₀ := p % f
    have hp₀deg : p₀.natDegree < f.natDegree := by
      rcases eq_or_ne p₀ 0 with h0 | h0
      · rw [h0, natDegree_zero]; exact hf
      · exact natDegree_lt_natDegree h0 (EuclideanDomain.mod_lt p hf0)
    have hp₀ : p₀ = C c := by
      have : f ∣ p₀ * C (s.coeff 0) - C (r.coeff 0) := by
        refine ⟨r'.comp f - p₁ * s.comp f - p₀ * s'.comp f, ?_⟩
        have h2 := h
        conv at h2 => rhs; rw [hr', add_comp, C_comp, mul_comp, X_comp]
        have h3 : s.comp f = C (s.coeff 0) + f * s'.comp f := by
          conv_lhs => rw [hs', add_comp, C_comp, mul_comp, X_comp]
        rw [hp] at h2
        rw [h3] at h2 ⊢
        linear_combination h2
      have h4 := hdvd0 _ this ((natDegree_sub_le _ _).trans_lt (max_lt
        ((natDegree_mul_le).trans_lt (by rw [natDegree_C]; omega)) (by rw [natDegree_C]; omega)))
      rw [sub_eq_zero] at h4
      have hinv : C (s.coeff 0) * C (s.coeff 0)⁻¹ = 1 := by rw [← C_mul, mul_inv_cancel₀ hs0, C_1]
      rw [hc, div_eq_mul_inv, C_mul]
      linear_combination C (s.coeff 0)⁻¹ * h4 - p₀ * hinv
    set t := r - C c * s with ht
    have ht0 : t.coeff 0 = 0 := by
      rw [ht, coeff_sub, coeff_C_mul, hc, div_mul_cancel₀ _ hs0, sub_self]
    have ht' := eq_C_add_X_mul_divByMonic_X t
    rw [ht0, C_0, zero_add] at ht'
    have h' : p₁ * s.comp f = (t /ₘ X).comp f := by
      apply mul_left_cancel₀ hf0
      have h5 : t.comp f = f * (t /ₘ X).comp f := by
        conv_lhs => rw [ht', mul_comp, X_comp]
      rw [← h5, ht, sub_comp, mul_comp, C_comp, ← h, hp, hp₀]
      ring
    rcases eq_or_ne p₁ 0 with hp₁ | hp₁
    · exact ⟨C c, by rw [hp, hp₁, mul_zero, zero_add, hp₀, C_comp]⟩
    have hdeg : p₁.natDegree < p.natDegree := by
      have : (f * p₁).natDegree = f.natDegree + p₁.natDegree := natDegree_mul hf0 hp₁
      rw [hp, natDegree_add_eq_left_of_natDegree_lt (by omega), this]
      omega
    obtain ⟨g₁, hg₁⟩ := ih (p₁.natDegree + s.natDegree) (by omega) p₁ (t /ₘ X) s le_rfl hs h'
    exact ⟨C c + X * g₁, by rw [hp, hp₀, hg₁, add_comp, C_comp, mul_comp, X_comp]; ring⟩

/-- The homogenized composition `Q^N A(P/Q) = ∑_{i ≤ N} aᵢ Pⁱ Q^{N-i}`. -/
noncomputable def homComp (N : ℕ) (A P Q : F[X]) : F[X] :=
  ∑ i ∈ Finset.range (N + 1), C (A.coeff i) * P ^ i * Q ^ (N - i)

/-- The defining formula of `homComp`. -/
theorem homComp_def (N : ℕ) (A P Q : F[X]) :
    homComp N A P Q = ∑ i ∈ Finset.range (N + 1), C (A.coeff i) * P ^ i * Q ^ (N - i) := by
  rw [homComp]

/-- The terms of `homComp` below the top degree `a` have degree less than `a deg P + (N - a) deg Q`,
when `deg Q < deg P`. -/
theorem natDegree_homComp_term_lt {N a i : ℕ} {P Q : F[X]} (hPQ : Q.natDegree < P.natDegree)
    (hi : i < a) (ha : a ≤ N) (c : F) :
    (C c * P ^ i * Q ^ (N - i)).natDegree < a * P.natDegree + (N - a) * Q.natDegree := by
  refine (natDegree_mul_le.trans (add_le_add (natDegree_C_mul_le _ _) natDegree_pow_le)).trans_lt
    ?_
  refine (add_le_add natDegree_pow_le le_rfl).trans_lt ?_
  obtain ⟨j, rfl⟩ : ∃ j, a = i + j + 1 := ⟨a - i - 1, by omega⟩
  obtain ⟨k, rfl⟩ : ∃ k, N = i + j + 1 + k := ⟨N - (i + j + 1), by omega⟩
  rw [show i + j + 1 + k - i = j + 1 + k by omega, show i + j + 1 + k - (i + j + 1) = k by omega]
  nlinarith

/-- The degree of `Q^N A(P/Q)` is `deg A · deg P + (N - deg A) · deg Q` when `deg Q < deg P`. -/
theorem natDegree_homComp {N : ℕ} {A P Q : F[X]} (hA : A ≠ 0) (hN : A.natDegree ≤ N)
    (hP : P ≠ 0) (hQ : Q ≠ 0) (hPQ : Q.natDegree < P.natDegree) :
    (homComp N A P Q).natDegree = A.natDegree * P.natDegree + (N - A.natDegree) * Q.natDegree := by
  set a := A.natDegree
  set top := C (A.coeff a) * P ^ a * Q ^ (N - a) with htop
  have hA0 : A.coeff a ≠ 0 := by rw [coeff_natDegree, Ne, leadingCoeff_eq_zero]; exact hA
  have htop0 : top ≠ 0 :=
    mul_ne_zero (mul_ne_zero (C_ne_zero.mpr hA0) (pow_ne_zero _ hP)) (pow_ne_zero _ hQ)
  have htopdeg : top.natDegree = a * P.natDegree + (N - a) * Q.natDegree := by
    rw [htop, natDegree_mul (mul_ne_zero (C_ne_zero.mpr hA0) (pow_ne_zero _ hP))
      (pow_ne_zero _ hQ), natDegree_C_mul hA0, natDegree_pow, natDegree_pow]
  have hrest : (∑ i ∈ (Finset.range (N + 1)).erase a,
      C (A.coeff i) * P ^ i * Q ^ (N - i)).degree < top.degree := by
    refine (degree_sum_le _ _).trans_lt ((Finset.sup_lt_iff
      (bot_lt_iff_ne_bot.mpr (degree_eq_bot.not.mpr htop0))).mpr fun i hi ↦ ?_)
    rw [Finset.mem_erase, Finset.mem_range] at hi
    rcases lt_or_gt_of_ne hi.1 with h | h
    · exact degree_lt_degree (htopdeg ▸ natDegree_homComp_term_lt hPQ h hN _)
    · rw [coeff_eq_zero_of_natDegree_lt h, C_0, zero_mul, zero_mul, degree_zero]
      exact bot_lt_iff_ne_bot.mpr (degree_eq_bot.not.mpr htop0)
  rw [homComp, ← Finset.add_sum_erase _ _ (Finset.mem_range.mpr (by omega : a < N + 1)),
    natDegree_add_eq_left_of_degree_lt hrest, htopdeg]

/-- `Q ∣ Q^N B(P/Q)` when `deg B < N`. -/
theorem dvd_homComp {N : ℕ} {B : F[X]} (hB : B.natDegree < N) (P Q : F[X]) :
    Q ∣ homComp N B P Q := by
  refine Finset.dvd_sum fun i hi ↦ ?_
  rcases le_or_gt i B.natDegree with h | h
  · exact Dvd.dvd.mul_left (dvd_pow_self Q (by omega)) _
  · rw [coeff_eq_zero_of_natDegree_lt h, C_0, zero_mul, zero_mul]
    exact dvd_zero Q

/-- `Q^a A(P/Q) ≡ lc(A) Pᵃ (mod Q)` for `a = deg A`. -/
theorem dvd_homComp_sub (A P Q : F[X]) :
    Q ∣ homComp A.natDegree A P Q - C A.leadingCoeff * P ^ A.natDegree := by
  rw [homComp, Finset.sum_range_succ, Nat.sub_self, pow_zero, mul_one, coeff_natDegree,
    add_sub_cancel_right]
  refine Finset.dvd_sum fun i hi ↦ Dvd.dvd.mul_left (dvd_pow_self Q ?_) _
  rw [Finset.mem_range] at hi
  omega

end Polynomial

namespace RatFunc

open POLY.Polynomial

variable {F : Type*} [Field F]

/-- The image of a polynomial in the field of rational functions. -/
local notation "↑ₚ" p => algebraMap F[X] (_root_.RatFunc F) p

/-- The image of `g ∘ f` in `F(t)` is `g(f)`. -/
theorem algebraMap_comp (g f : F[X]) : (↑ₚ (g.comp f)) = aeval (↑ₚ f) g := by
  rw [comp_eq_aeval, ← IsScalarTower.toAlgHom_apply F F[X] (_root_.RatFunc F), ← aeval_algHom_apply]
  rfl

/-- `g ∘ f ∈ F(f)`. -/
theorem comp_mem_adjoin (g f : F[X]) : (↑ₚ (g.comp f)) ∈ F⟮↑ₚ f⟯ := by
  rw [algebraMap_comp]
  exact algebra_adjoin_le_adjoin F _ (Polynomial.aeval_mem_adjoin_singleton F _)

/-- The image of a constant polynomial. -/
theorem algebraMap_C (c : F) : (↑ₚ (C c)) = algebraMap F (_root_.RatFunc F) c := by
  rw [← algebraMap_eq (R := F), ← IsScalarTower.algebraMap_apply]

/-- A polynomial lies in `F` exactly when it is constant. -/
theorem mem_bot_iff_natDegree_eq_zero (p : F[X]) :
    (↑ₚ p) ∈ (⊥ : IntermediateField F (_root_.RatFunc F)) ↔ p.natDegree = 0 := by
  constructor
  · intro hp
    obtain ⟨c, hc⟩ := IntermediateField.mem_bot.mp hp
    rw [← algebraMap_C, (IsFractionRing.injective _ _).eq_iff] at hc
    rw [← hc, natDegree_C]
  · intro hp
    rw [eq_C_of_natDegree_eq_zero hp, algebraMap_C]
    exact IntermediateField.algebraMap_mem _ _

/-- The image of `homComp N A P Q` in `F(t)` is `A(P/Q) Q^N`. -/
theorem algebraMap_homComp {N : ℕ} {A : F[X]} (hN : A.natDegree ≤ N) (P : F[X]) {Q : F[X]}
    (hQ : Q ≠ 0) : (↑ₚ (homComp N A P Q)) = aeval ((↑ₚ P) / ↑ₚ Q) A * (↑ₚ Q) ^ N := by
  have hQ' : (↑ₚ Q) ≠ 0 := by simpa using hQ
  rw [homComp, map_sum, aeval_eq_sum_range' (Nat.lt_succ_of_le hN), Finset.sum_mul]
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  rw [Finset.mem_range] at hi
  rw [map_mul, map_mul, map_pow, map_pow, algebraMap_C, Algebra.smul_def, div_pow,
    ← Nat.sub_add_cancel (Nat.le_of_lt_succ hi), pow_add, Nat.sub_add_cancel (Nat.le_of_lt_succ hi)]
  field_simp

/-- An arithmetic step in the proof of `natDegree_eq_zero_of_mem_adjoin_div`. -/
private theorem lt_of_natDegree_add_eq {d a b N n m : ℕ} (hd : 0 < d) (hmn : m < n)
    (hN : N = max a b)
    (h : d + (b * n + (N - b) * m) = a * n + (N - a) * m) : b < a := by
  by_contra hab
  have hN' : N = b := by omega
  subst hN'
  obtain ⟨j, rfl⟩ : ∃ j, N = a + j := ⟨N - a, by omega⟩
  rw [Nat.sub_self, zero_mul, add_zero, show a + j - a = j by omega] at h
  nlinarith

/-- If `F(P/Q)`, with `P, Q` coprime and `deg Q < deg P`, contains a nonconstant polynomial, then
`Q` is constant: write `p = A(P/Q)/B(P/Q)`, clear denominators, compare degrees to get
`deg B < deg A`, and reduce modulo `Q` to get `Q ∣ Pᵃ`. -/
theorem natDegree_eq_zero_of_mem_adjoin_div {P Q : F[X]} (hcop : IsCoprime P Q) (hQ : Q ≠ 0)
    (hPQ : Q.natDegree < P.natDegree) {p : F[X]} (hp : 0 < p.natDegree)
    (hpK : (↑ₚ p) ∈ F⟮(↑ₚ P) / ↑ₚ Q⟯) : Q.natDegree = 0 := by
  obtain ⟨A, B, hAB⟩ := (mem_adjoin_simple_iff F _).mp hpK
  set v := (↑ₚ P) / ↑ₚ Q
  have hp0 : p ≠ 0 := by rintro rfl; simp at hp
  have hp0' : (↑ₚ p) ≠ 0 := by simpa using hp0
  have hQ' : (↑ₚ Q) ≠ 0 := by simpa using hQ
  have hP : P ≠ 0 := by rintro rfl; simp at hPQ
  have hBv : aeval v B ≠ 0 := by
    intro h0; rw [h0, div_zero] at hAB; exact hp0' hAB
  have hB0 : B ≠ 0 := by rintro rfl; simp at hBv
  have hpB : (↑ₚ p) * aeval v B = aeval v A := by rw [hAB, div_mul_cancel₀ _ hBv]
  have hA0 : A ≠ 0 := by
    rintro rfl; rw [map_zero] at hpB; exact mul_ne_zero hp0' hBv hpB
  set a := A.natDegree
  set b := B.natDegree
  set N := max a b
  have hAN : a ≤ N := le_max_left _ _
  have hBN : b ≤ N := le_max_right _ _
  have hmain : p * homComp N B P Q = homComp N A P Q := by
    apply IsFractionRing.injective F[X] (_root_.RatFunc F)
    rw [map_mul, algebraMap_homComp hBN P hQ, algebraMap_homComp hAN P hQ, ← hpB, mul_assoc]
  have hBN0 : homComp N B P Q ≠ 0 := by
    intro h0
    have := algebraMap_homComp hBN P hQ
    rw [h0, map_zero] at this
    exact mul_ne_zero hBv (pow_ne_zero _ hQ') this.symm
  have hdeg := congrArg natDegree hmain
  rw [natDegree_mul hp0 hBN0, natDegree_homComp hB0 hBN hP hQ hPQ,
    natDegree_homComp hA0 hAN hP hQ hPQ] at hdeg
  have hab : b < a := lt_of_natDegree_add_eq hp hPQ rfl hdeg
  have hN : N = a := max_eq_left hab.le
  rw [hN] at hmain
  have h1 : Q ∣ homComp a A P Q := hmain ▸ Dvd.dvd.mul_left (dvd_homComp hab P Q) p
  have h2 : Q ∣ C A.leadingCoeff * P ^ a := by
    have := dvd_sub h1 (dvd_homComp_sub A P Q)
    rwa [sub_sub_cancel] at this
  have h3 : Q ∣ P ^ a :=
    (IsUnit.dvd_mul_left (isUnit_C.mpr (leadingCoeff_ne_zero.mpr hA0).isUnit)).mp h2
  exact natDegree_eq_zero_of_isUnit (hcop.pow_left.isUnit_of_dvd' h3 dvd_rfl)

/-- `F((u - c)⁻¹) = F(u)`. -/
theorem adjoin_inv_sub_algebraMap (u : _root_.RatFunc F) (c : F) :
    F⟮(u - algebraMap F _ c)⁻¹⟯ = F⟮u⟯ := by
  refine le_antisymm ((adjoin_simple_le_iff).mpr (inv_mem (sub_mem (mem_adjoin_simple_self F u)
    (IntermediateField.algebraMap_mem _ c)))) ((adjoin_simple_le_iff).mpr ?_)
  have h := add_mem (inv_mem (mem_adjoin_simple_self F (u - algebraMap F _ c)⁻¹))
    (IntermediateField.algebraMap_mem F⟮(u - algebraMap F _ c)⁻¹⟯ c)
  rwa [inv_inv, sub_add_cancel] at h

/-- A nontrivial intermediate field of `F(t)/F` is `F(P/Q)` with `P, Q` coprime and
`deg Q < deg P`: apply a Möbius transformation to the generator of Lüroth's theorem
(`RatFunc.Luroth.eq_adjoin_generator`). -/
theorem exists_coprime_eq_adjoin_div {K : IntermediateField F (_root_.RatFunc F)} (hK : K ≠ ⊥) :
    ∃ P Q : F[X], IsCoprime P Q ∧ Q ≠ 0 ∧ Q.natDegree < P.natDegree ∧ K = F⟮(↑ₚ P) / ↑ₚ Q⟯ := by
  set u := RatFunc.Luroth.generator K
  have hu : K = F⟮u⟯ := RatFunc.Luroth.eq_adjoin_generator
  have hconst : ∀ c : F, u ≠ algebraMap F _ c := by
    rintro c hc
    apply hK
    rw [hu, hc, adjoin_simple_eq_bot_iff]
    exact IntermediateField.algebraMap_mem _ c
  have huPQ := RatFunc.num_div_denom u
  set P₀ := u.num
  set Q₀ := u.denom
  have hQ₀ : Q₀ ≠ 0 := RatFunc.denom_ne_zero u
  have hcop := RatFunc.isCoprime_num_denom u
  rcases lt_trichotomy Q₀.natDegree P₀.natDegree with h | h | h
  · exact ⟨P₀, Q₀, hcop, hQ₀, h, by rw [huPQ]; exact hu⟩
  · have hP₀ : P₀ ≠ 0 := by
      intro h0
      apply hconst 0
      rw [← huPQ, h0, map_zero, zero_div, map_zero]
    have hQ₀' : (↑ₚ Q₀) ≠ 0 := by simpa using hQ₀
    set c := P₀.leadingCoeff / Q₀.leadingCoeff
    have hc : c ≠ 0 := div_ne_zero (leadingCoeff_ne_zero.mpr hP₀) (leadingCoeff_ne_zero.mpr hQ₀)
    set P₁ := P₀ - C c * Q₀ with hP₁def
    have hP₁map : (↑ₚ P₁) = (↑ₚ P₀) - (↑ₚ Q₀) * algebraMap F _ c := by
      rw [hP₁def, map_sub, map_mul, algebraMap_C, mul_comm]
    have hP₁ : P₁ ≠ 0 := by
      intro h0
      apply hconst c
      rw [← huPQ, ← sub_eq_zero, div_sub' hQ₀', ← hP₁map, h0, map_zero, zero_div]
    have hlt : P₁.natDegree < Q₀.natDegree := by
      rw [h]
      refine natDegree_lt_natDegree hP₁ (degree_sub_lt_left ?_ hP₀ ?_)
      · rw [degree_C_mul hc, degree_eq_natDegree hP₀, degree_eq_natDegree hQ₀, h]
      · rw [leadingCoeff_mul, leadingCoeff_C, div_mul_cancel₀ _ (leadingCoeff_ne_zero.mpr hQ₀)]
    have hcop₁ : IsCoprime P₁ Q₀ := by
      have := hcop.add_mul_left_left (-C c)
      rwa [mul_neg, ← sub_eq_add_neg, mul_comm] at this
    refine ⟨Q₀, P₁, hcop₁.symm, hP₁, hlt, ?_⟩
    rw [hu, ← adjoin_inv_sub_algebraMap u c, hP₁map, ← huPQ, div_sub' hQ₀', inv_div]
  · have hP₀ : P₀ ≠ 0 := by
      intro h0
      apply hconst 0
      rw [← huPQ, h0, map_zero, zero_div, map_zero]
    refine ⟨Q₀, P₀, hcop.symm, hP₀, h, ?_⟩
    rw [hu, ← adjoin_inv_sub_algebraMap u 0, map_zero, sub_zero, ← huPQ, inv_div]


/-- **Lüroth's theorem, polynomial form.** If an intermediate field `K` of `F(t)/F` contains a
nonconstant polynomial, then `K = F(u)` for a nonconstant polynomial `u` (Schinzel, Theorem 4,
p. 16). -/
theorem exists_polynomial_eq_adjoin {K : IntermediateField F (_root_.RatFunc F)}
    (hK : ∃ p : F[X], 0 < p.natDegree ∧ (↑ₚ p) ∈ K) :
    ∃ u : F[X], 0 < u.natDegree ∧ K = F⟮↑ₚ u⟯ := by
  obtain ⟨p, hp, hpK⟩ := hK
  have hK : K ≠ ⊥ := by
    rintro rfl
    obtain ⟨c, hc⟩ := IntermediateField.mem_bot.mp hpK
    rw [← algebraMap_C, (IsFractionRing.injective _ _).eq_iff] at hc
    rw [← hc, natDegree_C] at hp
    exact lt_irrefl 0 hp
  obtain ⟨P, Q, hcop, hQ, hPQ, hKPQ⟩ := exists_coprime_eq_adjoin_div hK
  have hQ0 := natDegree_eq_zero_of_mem_adjoin_div hcop hQ hPQ hp (hKPQ ▸ hpK)
  rw [eq_C_of_natDegree_eq_zero hQ0] at hQ hKPQ
  have hq : Q.coeff 0 ≠ 0 := by simpa using hQ
  refine ⟨C (Q.coeff 0)⁻¹ * P, by rw [natDegree_C_mul (inv_ne_zero hq)]; omega, ?_⟩
  rw [hKPQ, map_mul, algebraMap_C, algebraMap_C, map_inv₀, div_eq_inv_mul]

/-- A polynomial `p` lies in `F(f)`, for a polynomial `f`, exactly when `p = g ∘ f` for a
polynomial `g` (Schinzel, Lemma 1, p. 18). For constant `f` both sides say that `p` is
constant. -/
theorem mem_adjoin_polynomial_iff (f p : F[X]) :
    (↑ₚ p) ∈ F⟮↑ₚ f⟯ ↔ ∃ g : F[X], p = g.comp f := by
  refine ⟨fun h ↦ ?_, fun ⟨g, hg⟩ ↦ hg ▸ comp_mem_adjoin g f⟩
  rcases Nat.eq_zero_or_pos f.natDegree with hf | hf
  · rw [adjoin_simple_eq_bot_iff.mpr ((mem_bot_iff_natDegree_eq_zero f).mpr hf),
      mem_bot_iff_natDegree_eq_zero] at h
    exact ⟨C (p.coeff 0), by rw [C_comp]; exact eq_C_of_natDegree_eq_zero h⟩
  obtain ⟨r, s, hrs⟩ := (mem_adjoin_simple_iff F _).mp h
  rw [← algebraMap_comp, ← algebraMap_comp] at hrs
  rcases eq_or_ne (s.comp f) 0 with hs | hs
  · rw [hs, map_zero, div_zero, map_eq_zero_iff _ (IsFractionRing.injective _ _)] at hrs
    exact ⟨0, by rw [hrs, zero_comp]⟩
  have hs0 : s ≠ 0 := by rintro rfl; simp at hs
  rw [eq_div_iff (by simpa using hs), ← map_mul, (IsFractionRing.injective _ _).eq_iff] at hrs
  exact exists_comp_of_mul_comp_eq hf _ p r s le_rfl hs0 hrs

/-- **Intermediate fields of `F(t)/F(f)`.** For a nonconstant polynomial `f`, the intermediate
fields `K` of `F(t)/F` containing `F(f)` are exactly the fields `F(h)` with `h` a polynomial
and `f = g ∘ h` for some polynomial `g` (Schinzel, Theorem 4, p. 16, and Lemma 1, p. 18, as in
the proof of Corollary 3, p. 20). -/
theorem le_iff_exists_comp_eq {f : F[X]} (hf : 0 < f.natDegree)
    (K : IntermediateField F (_root_.RatFunc F)) :
    F⟮↑ₚ f⟯ ≤ K ↔ ∃ g h : F[X], f = g.comp h ∧ K = F⟮↑ₚ h⟯ := by
  constructor
  · intro hle
    have hfK : (↑ₚ f) ∈ K := (adjoin_simple_le_iff).mp hle
    obtain ⟨u, hu, hKu⟩ := exists_polynomial_eq_adjoin ⟨f, hf, hfK⟩
    obtain ⟨g, hg⟩ := (mem_adjoin_polynomial_iff u f).mp (hKu ▸ hfK)
    exact ⟨g, u, hg, hKu⟩
  · rintro ⟨g, h, rfl, rfl⟩
    exact (adjoin_simple_le_iff).mpr (comp_mem_adjoin g h)

/-- For polynomials `h, h'`, the fields `F(h)` and `F(h')` coincide exactly when
`h' = λ ∘ h` for a linear polynomial `λ`; this follows from Lemma 1 and the degree formula
`[F(t) : F(h)] = deg h` of Lemma 2 in Schinzel, p. 18. This includes the case of constant
`h, h'`, where both fields are `F`. -/
theorem adjoin_polynomial_eq_iff (h h' : F[X]) :
    F⟮↑ₚ h⟯ = F⟮↑ₚ h'⟯ ↔ ∃ l : F[X], l.natDegree = 1 ∧ h' = l.comp h := by
  constructor
  · intro heq
    have h'mem : (↑ₚ h') ∈ F⟮↑ₚ h⟯ := heq ▸ mem_adjoin_simple_self F _
    have hmem : (↑ₚ h) ∈ F⟮↑ₚ h'⟯ := heq ▸ mem_adjoin_simple_self F _
    rcases Nat.eq_zero_or_pos h.natDegree with h0 | h0
    · have hbot : F⟮↑ₚ h⟯ = ⊥ := by
        rw [adjoin_simple_eq_bot_iff, mem_bot_iff_natDegree_eq_zero]; exact h0
      rw [hbot, mem_bot_iff_natDegree_eq_zero] at h'mem
      refine ⟨X + C (h'.coeff 0 - h.coeff 0), by compute_degree!, ?_⟩
      rw [eq_C_of_natDegree_eq_zero h0, eq_C_of_natDegree_eq_zero h'mem]
      simp
    · have h'0 : 0 < h'.natDegree := by
        by_contra h'0
        have hbot : F⟮↑ₚ h'⟯ = ⊥ := by
          rw [adjoin_simple_eq_bot_iff, mem_bot_iff_natDegree_eq_zero]; omega
        rw [hbot, mem_bot_iff_natDegree_eq_zero] at hmem
        omega
      obtain ⟨l, hl⟩ := (mem_adjoin_polynomial_iff h h').mp h'mem
      obtain ⟨l', hl'⟩ := (mem_adjoin_polynomial_iff h' h).mp hmem
      refine ⟨l, ?_, hl⟩
      have e1 := congrArg natDegree hl
      have e2 := congrArg natDegree hl'
      rw [natDegree_comp] at e1 e2
      rw [e1, ← mul_assoc] at e2
      have : l'.natDegree * l.natDegree = 1 :=
        Nat.eq_of_mul_eq_mul_right h0 (by rw [one_mul]; exact e2.symm)
      exact Nat.eq_one_of_mul_eq_one_left this
  · rintro ⟨l, hl, rfl⟩
    have hβ : l.coeff 1 ≠ 0 := by
      rw [← hl, coeff_natDegree, Ne, leadingCoeff_eq_zero]
      rintro rfl
      simp at hl
    set β := l.coeff 1
    set γ := l.coeff 0
    have hl'' : l = C β * X + C γ := eq_X_add_C_of_natDegree_le_one hl.le
    have hl' : (C β⁻¹ * (X - C γ)).comp (l.comp h) = h := by
      rw [hl'']
      simp only [mul_comp, C_comp, sub_comp, X_comp, add_comp, add_sub_cancel_right, ← mul_assoc,
        ← C_mul, inv_mul_cancel₀ hβ, C_1, one_mul]
    refine le_antisymm ?_ ((adjoin_simple_le_iff).mpr (comp_mem_adjoin l h))
    rw [adjoin_simple_le_iff]
    have := comp_mem_adjoin (C β⁻¹ * (X - C γ)) (l.comp h)
    rwa [hl'] at this

/-- The **normalized right components** of `f`: the monic polynomials `h` with `h(0) = 0` such
that `f = g ∘ h` for some polynomial `g`. -/
def rightComponents (f : F[X]) : Set F[X] :=
  {h | h.Monic ∧ h.coeff 0 = 0 ∧ ∃ g : F[X], f = g.comp h}

/-- Membership in the set of normalized right components. -/
theorem mem_rightComponents_iff {f h : F[X]} :
    h ∈ rightComponents f ↔ h.Monic ∧ h.coeff 0 = 0 ∧ ∃ g : F[X], f = g.comp h :=
  Iff.rfl

/-- `X` is a normalized right component of every polynomial. -/
theorem X_mem_rightComponents (f : F[X]) : X ∈ rightComponents f :=
  ⟨monic_X, coeff_X_zero, f, (comp_X).symm⟩

/-- **Decompositions and intermediate fields.** For a nonconstant polynomial `f`, the map
`h ↦ F(h)` is a bijection from the normalized right components of `f` onto the intermediate
fields of `F(t)/F` that contain `F(f)` (Schinzel, Theorem 4, p. 16, and Lemmas 1 and 2,
p. 18). -/
theorem bijOn_adjoin_rightComponents {f : F[X]} (hf : 0 < f.natDegree) :
    Set.BijOn (fun h : F[X] ↦ F⟮↑ₚ h⟯) (rightComponents f) (Set.Ici F⟮↑ₚ f⟯) := by
  refine ⟨fun h ⟨_, _, g, hg⟩ ↦ (le_iff_exists_comp_eq hf _).mpr ⟨g, h, hg, rfl⟩,
    fun h₁ ⟨hm₁, h0₁, _⟩ h₂ ⟨hm₂, h0₂, _⟩ heq ↦ ?_, fun K hK ↦ ?_⟩
  · obtain ⟨l, hl, hl₂⟩ := (adjoin_polynomial_eq_iff h₁ h₂).mp heq
    have hd₁ : h₁.natDegree ≠ 0 := by
      intro h0
      rw [hm₁.natDegree_eq_zero.mp h0, coeff_one, ite_eq_left rfl] at h0₁
      exact one_ne_zero h0₁
    have hl' := eq_X_add_C_of_natDegree_le_one hl.le
    have hγ : l.coeff 0 = 0 := by
      have := congrArg (fun p ↦ p.coeff 0) hl₂
      simp only [h0₂, coeff_zero_eq_eval_zero, eval_comp] at this
      rw [← coeff_zero_eq_eval_zero, h0₁, ← coeff_zero_eq_eval_zero] at this
      exact this.symm
    have hβ : l.coeff 1 = 1 := by
      have := congrArg leadingCoeff hl₂
      rw [leadingCoeff_comp hd₁, hm₁.leadingCoeff, hm₂.leadingCoeff, one_pow, mul_one,
        leadingCoeff, hl] at this
      exact this.symm
    rw [hl₂, hl', hβ, hγ, C_1, C_0, one_mul, add_zero, X_comp]
  · obtain ⟨g, h, hgh, rfl⟩ := (le_iff_exists_comp_eq hf K).mp hK
    have hh : h.natDegree ≠ 0 := by
      intro h0; rw [hgh, natDegree_comp, h0, mul_zero] at hf; exact lt_irrefl 0 hf
    have hlc : h.leadingCoeff ≠ 0 := leadingCoeff_ne_zero.mpr (by rintro rfl; simp at hh)
    set l := C h.leadingCoeff⁻¹ * (X - C (h.coeff 0))
    set l' := C h.leadingCoeff * X + C (h.coeff 0)
    have hl : l.natDegree = 1 := by
      simp only [l]
      rw [natDegree_C_mul (inv_ne_zero hlc), natDegree_X_sub_C]
    have hll' : l'.comp (l.comp h) = h := by
      simp only [l, l', add_comp, mul_comp, C_comp, X_comp, sub_comp, ← mul_assoc, ← C_mul,
        mul_inv_cancel₀ hlc, C_1, one_mul, sub_add_cancel]
    refine ⟨l.comp h, ⟨?_, ?_, g.comp l', ?_⟩, ?_⟩
    · rw [Monic, leadingCoeff_comp hh, hl, pow_one, leadingCoeff_mul, leadingCoeff_C,
        leadingCoeff_X_sub_C, mul_one, inv_mul_cancel₀ hlc]
    · simp [l, coeff_zero_eq_eval_zero]
    · rw [comp_assoc, hll', hgh]
    · exact ((adjoin_polynomial_eq_iff h (l.comp h)).mpr ⟨l, hl, rfl⟩).symm

/-- **Indecomposability and intermediate fields.** A polynomial `f` of degree at least `2` is
indecomposable exactly when no field lies strictly between `F(f)` and `F(t)`
(Schinzel, Corollary 3, p. 20). -/
theorem indecomposable_iff_forall_le {f : F[X]} (hf : 2 ≤ f.natDegree) :
    Polynomial.Indecomposable f ↔
      ∀ K : IntermediateField F (_root_.RatFunc F), F⟮↑ₚ f⟯ ≤ K → K = F⟮↑ₚ f⟯ ∨ K = ⊤ := by
  have hX : F⟮↑ₚ (X : F[X])⟯ = ⊤ := by
    rw [RatFunc.algebraMap_X]
    exact RatFunc.adjoin_X
  constructor
  · intro hI K hK
    obtain ⟨g, h, hgh, rfl⟩ := (le_iff_exists_comp_eq (by omega) K).mp hK
    have hf' := hf
    rw [hgh, natDegree_comp] at hf'
    rcases hI.natDegree_le_one_or hgh with hg | hh
    · have hg1 : g.natDegree = 1 := by
        rcases Nat.lt_or_ge g.natDegree 1 with h0 | h0
        · rw [Nat.lt_one_iff.mp h0, zero_mul] at hf'; omega
        · omega
      exact Or.inl ((adjoin_polynomial_eq_iff h f).mpr ⟨g, hg1, hgh⟩)
    · have hh1 : h.natDegree = 1 := by
        rcases Nat.lt_or_ge h.natDegree 1 with h0 | h0
        · rw [Nat.lt_one_iff.mp h0, mul_zero] at hf'; omega
        · omega
      refine Or.inr ?_
      rw [← hX]
      exact (adjoin_polynomial_eq_iff X h).mpr ⟨h, hh1, (comp_X).symm⟩ |>.symm
  · intro H
    refine indecomposable_iff.mpr ⟨hf, fun g h hgh ↦ ?_⟩
    rcases H _ ((le_iff_exists_comp_eq (by omega) _).mpr ⟨g, h, hgh, rfl⟩) with h1 | h1
    · obtain ⟨l, hl, hlf⟩ := (adjoin_polynomial_eq_iff h f).mp h1
      left
      have e1 := congrArg natDegree hlf
      have e2 := congrArg natDegree hgh
      rw [natDegree_comp, hl, one_mul] at e1
      rw [natDegree_comp] at e2
      have : g.natDegree * h.natDegree = 1 * h.natDegree := by rw [one_mul, ← e2, e1]
      exact (Nat.eq_of_mul_eq_mul_right (by omega) this).le
    · rw [← hX] at h1
      obtain ⟨l, -, hlX⟩ := (adjoin_polynomial_eq_iff h X).mp h1
      right
      have e1 := congrArg natDegree hlX
      rw [natDegree_X, natDegree_comp] at e1
      exact (Nat.eq_one_of_mul_eq_one_left e1.symm).le

end RatFunc

end POLY
