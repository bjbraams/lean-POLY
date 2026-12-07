/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import POLY.Composition.CommutingEuclid

/-!
# Centred decompositions of commuting polynomials

A polynomial `f` of degree `n` is *centred* if the coefficient of `xⁿ⁻¹` vanishes,
`f.nextCoeff = 0`. For `deg B ≥ 2` the next coefficient of `A ∘ B` is
`lc(A) · deg A · lc(B)^{deg A - 1} · nextCoeff(B)`; hence a polynomial commuting with a centred
polynomial of degree `≥ 2` is centred. Commuting `F, G` of degrees `dp, dq` with `p, q ≥ 2`
coprime have a common right component `h` of degree `d`, `F = f ∘ h`, `G = g ∘ h`, and after a
translation `f` and `g` are both centred. Applied twice, this produces the two levels
`f₀ ∘ g₁ = g₀ ∘ f₁` of the proof of Ritt's theorem by Dorfer and Woracek.

## Main results

* `POLY.Polynomial.nextCoeff_comp`: the next coefficient of a composite.
* `POLY.Polynomial.nextCoeff_comp_C_mul_X_add_C`: the next coefficient after a linear
  substitution.
* `POLY.Polynomial.nextCoeff_eq_zero_of_comp_comm`: commuting with a centred polynomial.
* `POLY.Polynomial.exists_centred_comp_eq_comp`: centred common right components.

## References

* G. Dorfer and H. Woracek, *Formal power series and some theorems of J. F. Ritt in arbitrary
  characteristic*, Monatsh. Math. 127 (1999), 277–293, proof of Theorem 5.1, Step 4.
-/

public section

open Polynomial

namespace POLY

namespace Polynomial

variable {K : Type*} [Field K]

/-- The coefficient of `x^{ab-1}` in `Bᵃ`, `b = deg B ≥ 1`, `a ≥ 1`. -/
theorem coeff_pow_mul_natDegree_sub_one {B : K[X]} (hB : 1 ≤ B.natDegree) {a : ℕ}
    (ha : 1 ≤ a) : (B ^ a).coeff (a * B.natDegree - 1) =
      a * B.leadingCoeff ^ (a - 1) * B.nextCoeff := by
  have hB0 : B ≠ 0 := by rintro rfl; simp at hB
  have hlc : B.leadingCoeff ≠ 0 := leadingCoeff_ne_zero.mpr hB0
  set B₁ := C B.leadingCoeff⁻¹ * B
  have hmon : B₁.Monic := monic_C_mul_of_mul_leadingCoeff_eq_one (inv_mul_cancel₀ hlc)
  have hdeg₁ : B₁.natDegree = B.natDegree := natDegree_C_mul (inv_ne_zero hlc)
  have hpos : 0 < (B₁ ^ a).natDegree := by
    rw [hmon.natDegree_pow, hdeg₁]; exact Nat.mul_pos (by omega) (by omega)
  have hpow : B ^ a = C (B.leadingCoeff ^ a) * B₁ ^ a := by
    rw [mul_pow, ← C_pow, ← mul_assoc, ← C_mul, ← mul_pow, mul_inv_cancel₀ hlc, one_pow, C_1,
      one_mul]
  rw [hpow, coeff_C_mul, ← hdeg₁, ← hmon.natDegree_pow, ← nextCoeff_of_natDegree_pos hpos,
    hmon.nextCoeff_pow, nextCoeff_C_mul, nsmul_eq_mul]
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' ha
  rw [Nat.add_sub_cancel, pow_succ]
  field_simp

/-- **The next coefficient of a composite.** For `deg A ≥ 1` and `deg B ≥ 2`,
`nextCoeff (A ∘ B) = lc(A) · deg A · lc(B)^{deg A - 1} · nextCoeff B`. -/
theorem nextCoeff_comp {A B : K[X]} (hA : 1 ≤ A.natDegree) (hB : 2 ≤ B.natDegree) :
    (A.comp B).nextCoeff =
      A.leadingCoeff * A.natDegree * B.leadingCoeff ^ (A.natDegree - 1) * B.nextCoeff := by
  have hdeg : (A.comp B).natDegree = A.natDegree * B.natDegree := natDegree_comp
  have hab : (A.natDegree - 1) * B.natDegree + B.natDegree = A.natDegree * B.natDegree := by
    rw [← Nat.succ_mul, Nat.succ_eq_add_one, Nat.sub_add_cancel hA]
  rw [nextCoeff_of_natDegree_pos (by rw [hdeg]; exact Nat.mul_pos (by omega) (by omega)), hdeg]
  have hAB : A.comp B = A.eraseLead.comp B + C A.leadingCoeff * B ^ A.natDegree := by
    conv_lhs => rw [← eraseLead_add_C_mul_X_pow A]
    rw [add_comp, mul_comp, C_comp, X_pow_comp]
  rw [hAB, coeff_add, coeff_C_mul, coeff_pow_mul_natDegree_sub_one (by omega) hA]
  have h1 : (A.eraseLead.comp B).coeff (A.natDegree * B.natDegree - 1) = 0 := by
    refine coeff_eq_zero_of_natDegree_lt (natDegree_comp_le.trans_lt ?_)
    have := Nat.mul_le_mul_right B.natDegree (eraseLead_natDegree_le A)
    omega
  rw [h1, zero_add]
  ring

/-- **The next coefficient after a linear substitution.**
`nextCoeff (A(mx + e)) = m^{deg A - 1} (nextCoeff A + deg A · lc(A) · e)`. -/
theorem nextCoeff_comp_C_mul_X_add_C {A : K[X]} (hA : 1 ≤ A.natDegree) {m : K} (hm : m ≠ 0)
    (e : K) : (A.comp (C m * X + C e)).nextCoeff =
      m ^ (A.natDegree - 1) * (A.nextCoeff + A.natDegree * A.leadingCoeff * e) := by
  set a := A.natDegree
  have hlin : (C m * X + C e : K[X]) = (X + C e).comp (C m * X) := by simp
  have hdeg₁ : (A.comp (X + C e)).natDegree = a := by
    rw [natDegree_comp, natDegree_X_add_C, mul_one]
  have hdeg : (A.comp (C m * X + C e)).natDegree = a := by
    rw [natDegree_comp, natDegree_linear hm, mul_one]
  rw [nextCoeff_of_natDegree_pos (by omega), hdeg, hlin, ← comp_assoc, coeff_comp_C_mul_X,
    nextCoeff_of_natDegree_pos (by omega)]
  congr 1
  conv_lhs => rw [← eraseLead_add_C_mul_X_pow A]
  rw [add_comp, mul_comp, C_comp, X_pow_comp, coeff_add, coeff_C_mul, coeff_X_add_C_pow,
    Nat.sub_sub_self hA, pow_one, Nat.choose_symm hA, Nat.choose_one_right]
  have h1 : (A.eraseLead.comp (X + C e)).coeff (a - 1) = A.coeff (a - 1) := by
    rcases lt_or_eq_of_le (eraseLead_natDegree_le A) with hlt | heq
    · rw [coeff_eq_zero_of_natDegree_lt ((natDegree_comp_le).trans_lt (by
        rw [natDegree_X_add_C, mul_one]; exact hlt)), ← eraseLead_coeff_of_ne (f := A) (a - 1)
        (by omega), coeff_eq_zero_of_natDegree_lt hlt]
    · have := coeff_comp_degree_mul_degree (p := A.eraseLead) (q := X + C e)
        (by rw [natDegree_X_add_C]; exact one_ne_zero)
      rw [natDegree_X_add_C, mul_one, leadingCoeff_X_add_C, one_pow, mul_one, heq] at this
      rw [this, leadingCoeff, heq, eraseLead_coeff_of_ne _ (by omega)]
  rw [h1]
  ring

/-- **Composing with a centred polynomial.** If `deg B ≥ 2` and `B` is centred, then `A ∘ B` is
centred. -/
theorem nextCoeff_comp_eq_zero {A B : K[X]} (hA : 1 ≤ A.natDegree) (hB : 2 ≤ B.natDegree)
    (hB0 : B.nextCoeff = 0) : (A.comp B).nextCoeff = 0 := by
  rw [nextCoeff_comp hA hB, hB0, mul_zero]

/-- **Cancelling a left factor.** If `A ∘ B` is centred, `deg A ≥ 1` and `deg B ≥ 2`, then `B`
is centred. -/
theorem nextCoeff_eq_zero_of_comp [CharZero K] {A B : K[X]} (hA : 1 ≤ A.natDegree)
    (hB : 2 ≤ B.natDegree) (h : (A.comp B).nextCoeff = 0) : B.nextCoeff = 0 := by
  rw [nextCoeff_comp hA hB] at h
  have hA0 : A.leadingCoeff ≠ 0 := leadingCoeff_ne_zero.mpr (by rintro rfl; simp at hA)
  have hB0 : B.leadingCoeff ≠ 0 := leadingCoeff_ne_zero.mpr (by rintro rfl; simp at hB)
  have hn : (A.natDegree : K) ≠ 0 := by exact_mod_cast (by omega : A.natDegree ≠ 0)
  simpa [hA0, hB0, hn] using h

/-- **A centred right factor.** If `S` is centred of degree `≥ 1`, `L` is linear and `L ∘ S ∘ M`
is centred with `M = m x + e` and `deg S ≥ 2`, then `e = 0`. -/
theorem coeff_zero_eq_zero_of_nextCoeff_comp [CharZero K] {L S M : K[X]} (hL : L.natDegree = 1)
    (hS : 2 ≤ S.natDegree) (hS0 : S.nextCoeff = 0) (hM : M.natDegree = 1)
    (h : (L.comp (S.comp M)).nextCoeff = 0) : M.coeff 0 = 0 := by
  have hm : M.coeff 1 ≠ 0 := by
    rw [← hM]; exact leadingCoeff_ne_zero.mpr (by rintro rfl; simp at hM)
  have hSM : 2 ≤ (S.comp M).natDegree := by rw [natDegree_comp, hM, mul_one]; exact hS
  have h' := nextCoeff_eq_zero_of_comp (by omega) hSM h
  rw [eq_X_add_C_of_natDegree_le_one hM.le, nextCoeff_comp_C_mul_X_add_C (by omega) hm, hS0,
    zero_add] at h'
  have hlc : S.leadingCoeff ≠ 0 := leadingCoeff_ne_zero.mpr (by rintro rfl; simp at hS)
  have hn : (S.natDegree : K) ≠ 0 := by exact_mod_cast (by omega : S.natDegree ≠ 0)
  simpa [hm, hlc, hn] using h'

/-- **Commuting with a centred polynomial.** If `F ∘ G = G ∘ F` with `deg F, deg G ≥ 2` and `F`
is centred, then `G` is centred. -/
theorem nextCoeff_eq_zero_of_comp_comm [CharZero K] {F G : K[X]} (hF : 2 ≤ F.natDegree)
    (hG : 2 ≤ G.natDegree) (hFG : F.comp G = G.comp F) (hF0 : F.nextCoeff = 0) :
    G.nextCoeff = 0 := by
  have h := congrArg nextCoeff hFG
  rw [nextCoeff_comp_eq_zero (by omega) hF hF0] at h
  exact nextCoeff_eq_zero_of_comp (by omega) hG h

/-- Commuting `f ∘ h, g ∘ h` give commuting `h ∘ f, h ∘ g`. -/
theorem comp_comp_comm_of_comp_comm {f g h : K[X]} (hh : 0 < h.natDegree)
    (hfg : (f.comp h).comp (g.comp h) = (g.comp h).comp (f.comp h)) :
    f.comp (h.comp g) = g.comp (h.comp f) := by
  refine comp_right_cancel ?_ hh
  simpa only [comp_assoc] using hfg

/-- **Centred common right components.** Let `F, G` commute with `deg F = dp`, `deg G = dq`,
`p, q ≥ 2` coprime. Then `F = f ∘ h`, `G = g ∘ h` with `deg h = d`, `deg f = p`, `deg g = q`,
and `f, g` centred. -/
theorem exists_centred_comp_eq_comp [CharZero K] {F G : K[X]} {d p q : ℕ} (hd : 1 ≤ d) (hp : 2 ≤ p)
    (hq : 2 ≤ q) (hpq : Nat.Coprime p q) (hF : F.natDegree = d * p) (hG : G.natDegree = d * q)
    (hFG : F.comp G = G.comp F) :
    ∃ h f g : K[X], h.natDegree = d ∧ f.natDegree = p ∧ g.natDegree = q ∧ F = f.comp h ∧
      G = g.comp h ∧ f.nextCoeff = 0 ∧ g.nextCoeff = 0 := by
  obtain ⟨h₀, f₀, g₀, hh₀, rfl, rfl⟩ := exists_comp_eq_comp_of_comp_comm
    (by rw [hF]; exact Nat.mul_pos (by omega) (by omega))
    (by rw [hG]; exact Nat.mul_pos (by omega) (by omega)) hFG
  rw [hF, hG, Nat.gcd_mul_left, hpq.gcd_eq_one, mul_one] at hh₀
  have hf₀ : f₀.natDegree = p := by
    rw [natDegree_comp, hh₀, mul_comm] at hF
    exact Nat.eq_of_mul_eq_mul_left (by omega) hF
  have hg₀ : g₀.natDegree = q := by
    rw [natDegree_comp, hh₀, mul_comm] at hG
    exact Nat.eq_of_mul_eq_mul_left (by omega) hG
  have hlc : f₀.leadingCoeff ≠ 0 := leadingCoeff_ne_zero.mpr (by rintro rfl; simp at hf₀; omega)
  set t := -f₀.nextCoeff / (p * f₀.leadingCoeff)
  have hp0 : (p : K) ≠ 0 := by exact_mod_cast (by omega : p ≠ 0)
  set f := f₀.comp (X + C t)
  set g := g₀.comp (X + C t)
  set h := (X - C t).comp h₀
  have hXt : (X + C t).comp (X - C t) = X := by simp
  have hfh : f₀.comp h₀ = f.comp h := by
    simp only [f, h, comp_assoc, ← comp_assoc (X + C t), hXt, X_comp]
  have hgh : g₀.comp h₀ = g.comp h := by
    simp only [g, h, comp_assoc, ← comp_assoc (X + C t), hXt, X_comp]
  have hh : h.natDegree = d := by
    rw [natDegree_comp, natDegree_X_sub_C, one_mul, hh₀]
  have hf : f.natDegree = p := by rw [natDegree_comp, natDegree_X_add_C, mul_one, hf₀]
  have hg : g.natDegree = q := by rw [natDegree_comp, natDegree_X_add_C, mul_one, hg₀]
  have hf0 : f.nextCoeff = 0 := by
    have := nextCoeff_comp_C_mul_X_add_C (A := f₀) (by omega) one_ne_zero t
    rw [C_1, one_mul] at this
    rw [this, hf₀]
    simp only [t]
    field_simp
    ring
  refine ⟨h, f, g, hh, hf, hg, hfh, hgh, hf0, ?_⟩
  -- `h ∘ f` and `h ∘ g` commute, and `h ∘ f` is centred
  rw [hfh, hgh] at hFG
  have hc := comp_comp_comm_of_comp_comm (by omega) hFG
  have hc' : (h.comp f).comp (h.comp g) = (h.comp g).comp (h.comp f) :=
    calc (h.comp f).comp (h.comp g) = h.comp (f.comp (h.comp g)) := comp_assoc _ _ _
      _ = h.comp (g.comp (h.comp f)) := by rw [hc]
      _ = (h.comp g).comp (h.comp f) := (comp_assoc _ _ _).symm
  have hdf : 2 ≤ (h.comp f).natDegree := by rw [natDegree_comp, hh, hf]; nlinarith
  have hdg : 2 ≤ (h.comp g).natDegree := by rw [natDegree_comp, hh, hg]; nlinarith
  have := nextCoeff_eq_zero_of_comp_comm hdf hdg hc'
    (nextCoeff_comp_eq_zero (by omega) (by omega) hf0)
  exact nextCoeff_eq_zero_of_comp (by omega) (by omega) this

/-- **The level relation.** If `F = f₀ ∘ h₀` and `G = g₀ ∘ h₀` commute and
`h₀ ∘ f₀ = f₁ ∘ h₁`, `h₀ ∘ g₀ = g₁ ∘ h₁`, then `f₀ ∘ g₁ = g₀ ∘ f₁`. -/
theorem comp_eq_comp_of_level {f₀ g₀ h₀ f₁ g₁ h₁ : K[X]} (hh₀ : 0 < h₀.natDegree)
    (hh₁ : 0 < h₁.natDegree) (hFG : (f₀.comp h₀).comp (g₀.comp h₀) = (g₀.comp h₀).comp (f₀.comp h₀))
    (hf : h₀.comp f₀ = f₁.comp h₁) (hg : h₀.comp g₀ = g₁.comp h₁) :
    f₀.comp g₁ = g₀.comp f₁ := by
  have hc := comp_comp_comm_of_comp_comm hh₀ hFG
  rw [hf, hg, ← comp_assoc, ← comp_assoc] at hc
  exact comp_right_cancel hc hh₁

end Polynomial

end POLY
