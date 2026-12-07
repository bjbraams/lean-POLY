/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
public import Mathlib.NumberTheory.Cyclotomic.Basic
public import Mathlib.RingTheory.Polynomial.Dickson
public import POLY.Composition.Basic
public import POLY.Composition.SeparatedDifference

import Mathlib.NumberTheory.Cyclotomic.PrimitiveRoots
import POLY.Composition.BurnsideSchur
import POLY.Composition.CriticalValues
import POLY.Composition.FriedMonodromy
import POLY.Composition.RittFirst

/-!
# Fried's theorem on the separated difference

For `f ∈ R[x]` the **separated difference** is the polynomial
`(f(x) - f(y)) / (x - y) ∈ R[x, y]`; it is
`∑ᵢ aᵢ (xⁱ⁻¹ + xⁱ⁻²y + ⋯ + yⁱ⁻¹)` for `f = ∑ᵢ aᵢ xⁱ`. **Fried's theorem** characterizes the
polynomials whose separated difference is absolutely irreducible: for `f ∈ F[x]` of degree
`n ≥ 2` with `char F = 0` or `char F > n`, the following are equivalent:

1. `(f(x) - f(y)) / (x - y)` is irreducible over an algebraic closure of `F`;
2. it is irreducible over `F(ζₙ)`, `ζₙ` a primitive `n`-th root of unity;
3. `f` is indecomposable over `F`, and if `n` is an odd prime then `f` is not of the form
   `α Dₙ(x + b, a) + c` with `α ≠ 0`, where `a = 0` when `n = 3`.

The bivariate polynomial ring is `MvPolynomial (Fin 2) R`, with `x = X 0` and `y = X 1`; the
separated difference and its basic algebra are in `POLY.Composition.SeparatedDifference`.

## Main results

* `POLY.Polynomial.irreducible_map_of_irreducible_map_algebraicClosure`,
  `POLY.Polynomial.indecomposable_of_irreducible_map`,
  `POLY.Polynomial.not_exists_dickson_of_irreducible_map`: the implications (1) ⇒ (2) ⇒ (3).
* `POLY.Polynomial.irreducible_separatedDifference_of_indecomposable`: the implication
  (3) ⇒ (1), reduced to the algebraically closed case
  `POLY.Polynomial.irreducible_separatedDifference_of_isAlgClosed`, Fried's hard direction via
  the monodromy group. Its prime-degree case uses Schinzel's Lemma 3
  (`POLY.Polynomial.exists_dickson_of_rootMultiplicity`).
* `POLY.Polynomial.fried`: Fried's theorem.

## References

* A. Schinzel, *Polynomials with Special Regard to Reducibility*, Cambridge University Press
  (2000), Theorem 10 (Fried), p. 52, with Definition 4 and Corollary 1, p. 52, and Lemma 1,
  p. 52. Schinzel's theorem covers all tame `f`; the hypothesis on the characteristic here is
  the sufficient condition of Corollary 1.
-/

public section

open Polynomial

namespace POLY

namespace Polynomial

section Fried

variable {F : Type*} [Field F]

/-- **Fried's theorem, (1) ⇒ (2)**: if the separated difference of `f ∈ F[x]` is irreducible
over an algebraic closure of `F`, then it is irreducible over every algebraic extension of `F`.
-/
theorem irreducible_map_of_irreducible_map_algebraicClosure {f : F[X]} (K : Type*) [Field K]
    [Algebra F K] [Algebra.IsAlgebraic F K]
    (h : Irreducible ((separatedDifference f).map (algebraMap F (AlgebraicClosure F)))) :
    Irreducible ((separatedDifference f).map (algebraMap F K)) := by
  let φ : K →ₐ[F] AlgebraicClosure F := IsAlgClosed.lift
  refine irreducible_of_irreducible_map (φ : K →+* AlgebraicClosure F) ?_
  rwa [MvPolynomial.map_map, AlgHom.comp_algebraMap]

/-- **Fried's theorem, (2) ⇒ (3), first part**: if the separated difference of `f`, with
`deg f ≥ 2`, is irreducible over some extension field of `F`, then `f` is indecomposable over
`F`. -/
theorem indecomposable_of_irreducible_map {f : F[X]} (hf : 2 ≤ f.natDegree) {K : Type*}
    [Field K] [Algebra F K] (h : Irreducible ((separatedDifference f).map (algebraMap F K))) :
    Indecomposable f := by
  refine indecomposable_iff.2 ⟨hf, fun g k hgk ↦ ?_⟩
  by_contra hne
  rw [not_or, not_le, not_le] at hne
  rw [separatedDifference_map, hgk, Polynomial.map_comp] at h
  exact not_irreducible_separatedDifference_comp (by rw [natDegree_map]; omega)
    (by rw [natDegree_map]; omega) h

/-- **Fried's theorem, (2) ⇒ (3), second part**: if `n = deg f` is odd and at least `3`, and the
separated difference of `f` is irreducible over an extension `K` of `F` containing a primitive
`n`-th root of unity, then `f` is not of the form `α Dₙ(x + b, a) + c` with `α ≠ 0` (and
`a = 0` when `n = 3`). -/
theorem not_exists_dickson_of_irreducible_map {f : F[X]} {K : Type*} [Field K] [Algebra F K]
    {ζ : K} (hζ : IsPrimitiveRoot ζ f.natDegree) (hodd : Odd f.natDegree)
    (hf : 3 ≤ f.natDegree) (h : Irreducible ((separatedDifference f).map (algebraMap F K))) :
    ¬ ∃ α a b c : F, α ≠ 0 ∧ (f.natDegree = 3 → a = 0) ∧
      f = C α * (dickson 1 a f.natDegree).comp (X + C b) + C c := by
  rintro ⟨α, a, b, c, hα, ha, hfeq⟩
  obtain ⟨m, hm⟩ := hodd
  rw [separatedDifference_map] at h
  have hmap : f.map (algebraMap F K) = C (algebraMap F K α) *
      (dickson 1 (algebraMap F K a) (2 * m + 1)).comp (X + C (algebraMap F K b)) +
        C (algebraMap F K c) := by
    conv_lhs => rw [hfeq]
    rw [hm, Polynomial.map_add, Polynomial.map_mul, map_C, Polynomial.map_comp, map_dickson,
      Polynomial.map_add, map_X, map_C, map_C]
  rw [hmap, irreducible_separatedDifference_affine_iff
    (isUnit_iff_ne_zero.2 ((_root_.map_ne_zero _).2 hα))] at h
  rw [hm] at hζ
  exact not_irreducible_separatedDifference_dickson_one hζ (by omega)
    (fun h1 ↦ by rw [ha (by omega), map_zero]) h

/-- **Fried's theorem, (3) ⇒ (1), over an algebraically closed field** (the hard direction;
Schinzel, Theorem 10, p. 52). Let `L` be algebraically closed and `f ∈ L[x]` of degree `n ≥ 2`,
with `char L = 0` or `char L > n`. If `f` is indecomposable and, when `n` is an odd prime, not of
the form `α Dₙ(x + b, a) + c` with `α ≠ 0` (`a = 0` when `n = 3`), then `(f(x) - f(y)) / (x - y)`
is irreducible.

Fried's argument: the monodromy group `G` of `f(x) - t` over `L(t)` is primitive, by
indecomposability and Lüroth's theorem (`POLY.Polynomial.isPreprimitive_monodromy`), and
contains an `n`-cycle, from the Laurent expansion of the roots at `t = ∞`
(`POLY.Polynomial.exists_gal_pow_smul_eq`). A primitive group with an `n`-cycle is doubly
transitive unless `n` is a prime `p` and only the identity fixes two points (Schur, Burnside:
`POLY.isMultiplyPretransitive_two_or_of_pow_smul`); in that case the expansions at the finite
points `t = c` force `f` to be `α (x + b)ᵖ + c` or a linear transform of a Dickson polynomial
(`POLY.Polynomial.isMultiplyPretransitive_or_exists_dickson`). Double transitivity of `G` gives
the irreducibility of `(f(x) - f(y)) / (x - y)`
(`POLY.Polynomial.irreducible_separatedDifference_of_isMultiplyPretransitive`). -/
theorem irreducible_separatedDifference_of_isAlgClosed {L : Type*} [Field L] [IsAlgClosed L]
    {f : L[X]} (hf : 2 ≤ f.natDegree) (hchar : ringChar L = 0 ∨ f.natDegree < ringChar L)
    (h : Indecomposable f ∧
      (f.natDegree.Prime → Odd f.natDegree →
        ¬ ∃ α a b c : L, α ≠ 0 ∧ (f.natDegree = 3 → a = 0) ∧
          f = C α * (dickson 1 a f.natDegree).comp (X + C b) + C c)) :
    Irreducible (separatedDifference f) := by
  have hn0 : (f.natDegree : L) ≠ 0 := natCast_ne_zero_of_ringChar hchar (by omega) le_rfl
  have hsep := separable_monodromyPoly (by omega) hn0
  have := isPreprimitive_monodromy hf h.1 hsep
  obtain ⟨σ, x₀, hσ⟩ := exists_gal_pow_smul_eq (by omega) hn0
  have hcard : Nat.card ((monodromyPoly f).rootSet (monodromyPoly f).SplittingField) =
      f.natDegree := by
    rw [Nat.card_eq_fintype_card, card_rootSet_eq_natDegree hsep (SplittingField.splits _),
      natDegree_monodromyPoly]
  rcases isMultiplyPretransitive_two_or_of_pow_smul hσ (by omega) with h2 | ⟨hp, hfix⟩
  · exact irreducible_separatedDifference_of_isMultiplyPretransitive hf hsep h2
  rw [hcard] at hp
  rcases isMultiplyPretransitive_or_exists_dickson hp hchar hsep hfix with h2 | ⟨hodd, hd⟩
  · exact irreducible_separatedDifference_of_isMultiplyPretransitive hf hsep h2
  · exact absurd hd (h.2 hp hodd)

/-- **Fried's theorem, (3) ⇒ (1)** (Schinzel, Theorem 10, p. 52). Let `f ∈ F[x]` have degree
`n ≥ 2`, with `char F = 0` or `char F > n`. If `f` is indecomposable over `F` and, when `n` is
an odd prime, not of the form `α Dₙ(x + b, a) + c` with `α ≠ 0` (`a = 0` when `n = 3`), then
`(f(x) - f(y)) / (x - y)` is irreducible over an algebraic closure of `F`. Both hypotheses pass
to the algebraic closure (`POLY.Polynomial.Indecomposable.map`,
`POLY.Polynomial.exists_dickson_of_map_eq`), which reduces the claim to
`POLY.Polynomial.irreducible_separatedDifference_of_isAlgClosed`. -/
theorem irreducible_separatedDifference_of_indecomposable {f : F[X]} (hf : 2 ≤ f.natDegree)
    (hchar : ringChar F = 0 ∨ f.natDegree < ringChar F)
    (h : Indecomposable f ∧
      (f.natDegree.Prime → Odd f.natDegree →
        ¬ ∃ α a b c : F, α ≠ 0 ∧ (f.natDegree = 3 → a = 0) ∧
          f = C α * (dickson 1 a f.natDegree).comp (X + C b) + C c)) :
    Irreducible ((separatedDifference f).map (algebraMap F (AlgebraicClosure F))) := by
  set φ := algebraMap F (AlgebraicClosure F)
  have hn : (f.map φ).natDegree = f.natDegree := natDegree_map φ
  rw [separatedDifference_map]
  refine irreducible_separatedDifference_of_isAlgClosed (hn ▸ hf)
    (by rwa [hn, ← Algebra.ringChar_eq F (AlgebraicClosure F)])
    ⟨h.1.map (natCast_ne_zero_of_ringChar hchar (by omega) le_rfl) _, ?_⟩
  rw [hn]
  rintro hp hodd ⟨α, a, b, c, hα, ha, hfeq⟩
  obtain ⟨q, hq⟩ : ∃ q, f.natDegree = q + 3 := ⟨f.natDegree - 3, by
    obtain ⟨m, hm⟩ := hodd
    have := hp.two_le
    omega⟩
  rw [hq] at hfeq hchar
  obtain ⟨α', a', b', c', hα', -, ha', -, -, hf'⟩ :=
    exists_dickson_of_map_eq φ (natCast_ne_zero_of_ringChar hchar (by omega) le_rfl) hα hfeq
  refine h.2 hp hodd ⟨α', a', b', c', hα', fun h3 ↦ φ.injective ?_, by rw [hq]; exact hf'⟩
  rw [ha', map_zero]
  exact ha h3

end Fried



/-- **Fried's theorem.** Let `f ∈ F[x]` have degree `n ≥ 2`, with `char F = 0` or
`char F > n`, and let `K` be a cyclotomic extension `F(ζₙ)` of `F`. The following are
equivalent (Schinzel, Theorem 10 and Corollary 1, p. 52):
1. the separated difference `(f(x) - f(y)) / (x - y)` is irreducible over an algebraic closure
   of `F`;
2. it is irreducible over `K`;
3. `f` is indecomposable over `F`, and if `n` is an odd prime, then `f` is not of the form
   `α Dₙ(x + b, a) + c` with `α, a, b, c ∈ F`, `α ≠ 0`, and `a = 0` when `n = 3`. -/
theorem fried {F : Type*} [Field F] {f : F[X]} (hf : 2 ≤ f.natDegree)
    (hchar : ringChar F = 0 ∨ f.natDegree < ringChar F)
    (K : Type*) [Field K] [Algebra F K] [IsCyclotomicExtension {f.natDegree} F K] :
    List.TFAE
      [Irreducible ((separatedDifference f).map (algebraMap F (AlgebraicClosure F))),
        Irreducible ((separatedDifference f).map (algebraMap F K)),
        Indecomposable f ∧
          (f.natDegree.Prime → Odd f.natDegree →
            ¬ ∃ α a b c : F, α ≠ 0 ∧ (f.natDegree = 3 → a = 0) ∧
              f = C α * (dickson 1 a f.natDegree).comp (X + C b) + C c)] := by
  have : NeZero f.natDegree := ⟨by omega⟩
  have : Algebra.IsIntegral F K := IsCyclotomicExtension.integral {f.natDegree} F K
  tfae_have 1 → 2 := irreducible_map_of_irreducible_map_algebraicClosure K
  tfae_have 2 → 3 := fun h ↦ ⟨indecomposable_of_irreducible_map hf h, fun hp hodd ↦
    not_exists_dickson_of_irreducible_map (IsCyclotomicExtension.zeta_spec f.natDegree F K) hodd
      (by obtain ⟨m, hm⟩ := hodd; have := hp.two_le; omega) h⟩
  tfae_have 3 → 1 := irreducible_separatedDifference_of_indecomposable hf hchar
  tfae_finish

end Polynomial

end POLY
