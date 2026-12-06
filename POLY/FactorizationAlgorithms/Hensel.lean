/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import Mathlib.Algebra.Polynomial.Div
public import Mathlib.Data.ZMod.Basic
public import Mathlib.RingTheory.Coprime.Basic

/-!
# Hensel lifting

This file states the quadratic Hensel step for factorizations of polynomials over a commutative
ring `R` modulo an element `m`, with Bézout cofactors, and Hensel's lemma for factorizations of
integer polynomials modulo powers of a prime (synopsis item 10.5).

A congruence `u ≡ v (mod m)` of polynomials, coefficientwise, is written `C m ∣ u - v`.

TauCeti's `Ideal.existsUnique_monic_mul_eq` lifts factorizations of a monic polynomial into
coprime monic factors uniquely along every Henselian pair; the statements here cover a
non-monic `f` whose leading coefficient is invertible modulo `p`, and the quadratic step with
cofactors over an arbitrary commutative ring.

## Main results

* `POLY.Polynomial.exists_hensel_step`: the quadratic Hensel step from `m` to `m²`.
* `POLY.Polynomial.exists_hensel_lift_int`: Hensel's lemma over `ℤ`: a factorization
  `f ≡ g h (mod p)` with `h` monic and `g, h` coprime modulo `p` lifts to `f ≡ g_k h_k (mod pᵏ)`.
* `POLY.Polynomial.hensel_lift_int_unique`: the lift is unique modulo `pᵏ`.

## References

* J. von zur Gathen and J. Gerhard, *Modern Computer Algebra*, Algorithm 15.10, pp. 445–446,
  Theorem 15.11, p. 446, Theorem 15.12, p. 447, and Theorem 15.14, p. 448.
* M. Mignotte and D. Ştefănescu, *Polynomials: An Algorithmic Approach*, Theorem 4.2.3, p. 252.
-/

public section

open Polynomial

namespace POLY

namespace Polynomial

/-- **Quadratic Hensel step**: let `R` be a commutative ring, `m ∈ R`, and `f, g, h, s, t ∈ R[x]`
with `f ≡ g h` and `s g + t h ≡ 1 (mod m)`, `h` monic, `deg f = deg g + deg h`, `lc(f)` not a
zero divisor modulo `m`, `deg s < deg h` and `deg t < deg g`. Then there are `g*, h*, s*, t*`
with `f ≡ g* h*` and `s* g* + t* h* ≡ 1 (mod m²)`, `g* ≡ g`, `h* ≡ h`, `s* ≡ s`,
`t* ≡ t (mod m)`, `h*` monic, `deg g* = deg g` and `deg h* = deg h`. (They are given by the
explicit formulas of von zur Gathen–Gerhard's Algorithm 15.10.) See von zur Gathen–Gerhard,
*Modern Computer Algebra*, Theorem 15.11, p. 446. -/
theorem exists_hensel_step {R : Type*} [CommRing R] (m : R) {f g h s t : R[X]}
    (hfgh : C m ∣ f - g * h) (hst : C m ∣ s * g + t * h - 1) (hh : h.Monic)
    (hdeg : f.natDegree = g.natDegree + h.natDegree)
    (hlc : ∀ r : R, m ∣ f.leadingCoeff * r → m ∣ r)
    (hs : s.degree < h.degree) (ht : t.degree < g.degree) :
    ∃ g' h' s' t' : R[X], C (m ^ 2) ∣ f - g' * h' ∧ C (m ^ 2) ∣ s' * g' + t' * h' - 1 ∧
      C m ∣ g' - g ∧ C m ∣ h' - h ∧ C m ∣ s' - s ∧ C m ∣ t' - t ∧ h'.Monic ∧
      g'.natDegree = g.natDegree ∧ h'.natDegree = h.natDegree := by
  sorry

/-- **Hensel's lemma over `ℤ`**: let `f, g, h ∈ ℤ[x]` and `p` a prime with `p ∤ lc(f)`,
`f ≡ g h (mod p)`, `h` monic, `deg f = deg g + deg h`, and `g, h` coprime in `𝔽_p[x]`. Then for
every `k ≥ 1` there are `g_k, h_k ∈ ℤ[x]` with `f ≡ g_k h_k (mod pᵏ)`, `g_k ≡ g` and
`h_k ≡ h (mod p)`, `h_k` monic and `deg h_k = deg h`. (For `k = 0` the statement is trivial.)
See von zur Gathen–Gerhard,
*Modern Computer Algebra*, Theorem 15.12, p. 447, and Mignotte–Ştefănescu, *Polynomials: An
Algorithmic Approach*, Theorem 4.2.3, p. 252. -/
theorem exists_hensel_lift_int {p : ℕ} (hp : p.Prime) {f g h : ℤ[X]}
    (hlc : ¬ (p : ℤ) ∣ f.leadingCoeff) (hfgh : C (p : ℤ) ∣ f - g * h) (hh : h.Monic)
    (hdeg : f.natDegree = g.natDegree + h.natDegree)
    (hcop : IsCoprime (g.map (Int.castRingHom (ZMod p))) (h.map (Int.castRingHom (ZMod p))))
    (k : ℕ) :
    ∃ gₖ hₖ : ℤ[X], C ((p : ℤ) ^ k) ∣ f - gₖ * hₖ ∧ C (p : ℤ) ∣ gₖ - g ∧
      C (p : ℤ) ∣ hₖ - h ∧ hₖ.Monic ∧ hₖ.natDegree = h.natDegree := by
  sorry

/-- **Uniqueness of Hensel lifting over `ℤ`**: under the hypotheses of Hensel's lemma, two
lifts `(g_k, h_k)` and `(g'_k, h'_k)` with `f ≡ g_k h_k ≡ g'_k h'_k (mod pᵏ)`, both congruent to
`(g, h)` modulo `p`, with `h_k, h'_k` monic of degree `deg h`, agree modulo `pᵏ`.
See von zur Gathen–Gerhard, *Modern Computer Algebra*, Theorem 15.14, p. 448, and
Mignotte–Ştefănescu, *Polynomials: An Algorithmic Approach*, Theorem 4.2.3, p. 252. -/
theorem hensel_lift_int_unique {p : ℕ} (hp : p.Prime) {f g h : ℤ[X]}
    (hlc : ¬ (p : ℤ) ∣ f.leadingCoeff) (hfgh : C (p : ℤ) ∣ f - g * h) (hh : h.Monic)
    (hdeg : f.natDegree = g.natDegree + h.natDegree)
    (hcop : IsCoprime (g.map (Int.castRingHom (ZMod p))) (h.map (Int.castRingHom (ZMod p))))
    {k : ℕ} {g₁ h₁ g₂ h₂ : ℤ[X]}
    (h₁f : C ((p : ℤ) ^ k) ∣ f - g₁ * h₁) (h₁g : C (p : ℤ) ∣ g₁ - g) (h₁h : C (p : ℤ) ∣ h₁ - h)
    (h₁m : h₁.Monic) (h₁d : h₁.natDegree = h.natDegree)
    (h₂f : C ((p : ℤ) ^ k) ∣ f - g₂ * h₂) (h₂g : C (p : ℤ) ∣ g₂ - g) (h₂h : C (p : ℤ) ∣ h₂ - h)
    (h₂m : h₂.Monic) (h₂d : h₂.natDegree = h.natDegree) :
    C ((p : ℤ) ^ k) ∣ g₁ - g₂ ∧ C ((p : ℤ) ^ k) ∣ h₁ - h₂ := by
  sorry

end Polynomial

end POLY
