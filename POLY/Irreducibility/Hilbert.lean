/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import Mathlib.NumberTheory.NumberField.Basic

/-!
# Hilbert's irreducibility theorem

Let `K` be a number field (for instance `ℚ`). Hilbert's irreducibility theorem (synopsis item
5.10) states: if `F₁, …, F_h ∈ K[t₁, …, t_r, x₁, …, x_s]` are irreducible, none of them lying
in `K[t₁, …, t_r]`, and `F₀ ∈ K[t₁, …, t_r]` is nonzero, then there are an integer `a ≥ 1` and
`b ∈ ℤ^r` such that for every `t* ∈ ℤ^r` with `t* ≡ b (mod a)` one has `F₀(t*) ≠ 0` and every
specialization `F_j(t*, x₁, …, x_s)` is irreducible in `K[x₁, …, x_s]`. In particular, an
irreducible `F ∈ K[t][x]` of positive degree in `x` has `F(t₀, x)` irreducible in `K[x]` for
infinitely many integers `t₀`.

The polynomials in the variables `t` and `x` are written as polynomials in the variables
`Fin r ⊕ Fin s`, the left summand carrying the parameters `t` and the right summand the
variables `x`; "not in `K[t₁, …, t_r]`" means not in the image of `MvPolynomial.rename Sum.inl`.
The specialization `t ↦ t*` is `POLY.MvPolynomial.specialize`.

## Main definitions

* `POLY.MvPolynomial.specialize t`: the substitution of the values `t` for the left variables
  of a polynomial in the variables `ι ⊕ κ`.

## Main results

* `POLY.MvPolynomial.exists_forall_irreducible_specialize`: Hilbert's irreducibility theorem
  over a number field, with an arithmetic progression of specializations.
* `POLY.Polynomial.infinite_setOf_irreducible_map_eval`: the one-parameter, one-variable
  consequence.

## References

* A. Schinzel, *Polynomials with special regard to reducibility*, Cambridge University Press
  (2000), Definition 21 and Theorem 46, p. 298 (finite extensions of `ℚ`).
* V. V. Prasolov, *Polynomials*, Springer (2004), Theorem 2.4.1, p. 65 (one polynomial
  `f(t, x)` over `ℚ`), with Dörge's proof on pp. 65–68.
-/

public section

namespace POLY

namespace MvPolynomial

open _root_.MvPolynomial

variable {ι κ R : Type*} [CommSemiring R]

/-- The **specialization** at `t : ι → R` of polynomials in the variables `ι ⊕ κ`: the
`R`-algebra homomorphism to polynomials in the variables `κ` that substitutes the value `t i`
for the variable `inl i` and keeps each variable `inr k`. -/
noncomputable def specialize (t : ι → R) : MvPolynomial (ι ⊕ κ) R →ₐ[R] MvPolynomial κ R :=
  aeval (Sum.elim (fun i ↦ C (t i)) X)

/-- The specialization at `t` is evaluation at `Sum.elim (C ∘ t) X`. -/
theorem specialize_def (t : ι → R) :
    specialize (κ := κ) t = aeval (Sum.elim (fun i ↦ C (t i)) X) :=
  (rfl)

/-- The specialization at `t` sends the parameter variable `inl i` to the constant `t i`. -/
@[simp]
theorem specialize_X_inl (t : ι → R) (i : ι) :
    specialize (κ := κ) t (X (Sum.inl i)) = C (t i) := by
  simp [specialize]

/-- The specialization at `t` keeps the variable `inr k`. -/
@[simp]
theorem specialize_X_inr (t : ι → R) (k : κ) :
    specialize t (X (Sum.inr k) : MvPolynomial (ι ⊕ κ) R) = X k := by
  simp [specialize]

/-- The specialization of a polynomial in the parameters alone is its value at `t`. -/
@[simp]
theorem specialize_rename_inl (t : ι → R) (p : MvPolynomial ι R) :
    specialize (κ := κ) t (rename Sum.inl p) = C (eval t p) := by
  induction p using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp [hp, hq]
  | mul_X p i hp => simp [hp]

/-- **Hilbert's irreducibility theorem** over a number field `K`: let
`F₁, …, F_h ∈ K[t₁, …, t_r, x₁, …, x_s]` be irreducible, none of them a polynomial in the
`t` alone, and let `F₀ ∈ K[t₁, …, t_r]` be nonzero. Then there are an integer `a ≥ 1` and
`b ∈ ℤ^r` such that for every `t* ∈ ℤ^r` with `t* ≡ b (mod a)` one has `F₀(t*) ≠ 0` and every
`F_j(t*, x₁, …, x_s)` is irreducible in `K[x₁, …, x_s]`. Schinzel, Theorem 46, p. 298. -/
theorem exists_forall_irreducible_specialize {K : Type*} [Field K] [NumberField K]
    {r s h : ℕ} (F : Fin h → MvPolynomial (Fin r ⊕ Fin s) K) (hF : ∀ j, Irreducible (F j))
    (hFx : ∀ j, F j ∉ Set.range (rename (Sum.inl : Fin r → Fin r ⊕ Fin s)))
    (F₀ : MvPolynomial (Fin r) K) (hF₀ : F₀ ≠ 0) :
    ∃ a : ℕ, 1 ≤ a ∧ ∃ b : Fin r → ℤ, ∀ t : Fin r → ℤ, (∀ i, t i ≡ b i [ZMOD a]) →
      eval (fun i ↦ (t i : K)) F₀ ≠ 0 ∧
        ∀ j, Irreducible (specialize (fun i ↦ (t i : K)) (F j)) := by
  sorry

end MvPolynomial

namespace Polynomial

open _root_.Polynomial

/-- **Hilbert's irreducibility theorem, one parameter and one variable**: over a number field
`K`, if `F ∈ K[t][x]` is irreducible and has positive degree in `x`, then the specialization
`F(t₀, x) ∈ K[x]` is irreducible for infinitely many integers `t₀`. Prasolov, Theorem 2.4.1,
p. 65 (over `ℚ`); Schinzel, Theorem 46, p. 298. -/
theorem infinite_setOf_irreducible_map_eval {K : Type*} [Field K] [NumberField K]
    {F : K[X][X]} (hF : Irreducible F) (hdeg : 0 < F.natDegree) :
    {t₀ : ℤ | Irreducible (F.map (evalRingHom (t₀ : K)))}.Infinite := by
  sorry

end Polynomial

end POLY
