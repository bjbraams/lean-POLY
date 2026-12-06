/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import Mathlib.Algebra.CharZero.Defs
public import Mathlib.RingTheory.AdjoinRoot
public import Mathlib.RingTheory.Polynomial.Resultant.Basic
public import Mathlib.RingTheory.Polynomial.UniqueFactorization

/-!
# Factoring over algebraic extensions: the norm method

Let `K` be a field of characteristic `0` and `α` algebraic over `K` with minimal polynomial `P`
of degree `n`. The field `K(α)` is realized as `AdjoinRoot P`, with `α = AdjoinRoot.root P`.
Every `f ∈ K(α)[x]` is written `f = F(x, α)` with `F ∈ K[x][y]` of degree less than `n` in `y`
(`POLY.Polynomial.normLift`), and the norm of `f` is `N(f) = Res_y(P, F) ∈ K[x]`, which equals
`∏ᵢ F(x, αᵢ)` over the conjugates `αᵢ` of `α`. This file defines the norm and states the
theorems behind Trager's factorization algorithm (synopsis item 10.10). Gcds in `K(α)[x]` are
normalized gcds.

TauCeti's `AdjoinRoot.norm_mk_eq_resultant` identifies the algebraic norm on `R[y]/(g)` with a
resultant, which connects `POLY.Polynomial.adjoinRootNorm` with `Algebra.norm`.

## Main definitions

* `POLY.Polynomial.normLift hP f`: the polynomial `F ∈ K[x][y]` with `f = F(x, α)` and
  `deg_y F < n`.
* `POLY.Polynomial.adjoinRootNorm hP f`: the norm `N(f) = Res_y(P, F) ∈ K[x]`.

## Main results

* `POLY.Polynomial.map_adjoinRootNorm_eq_prod`: `N(f) = ∏ᵢ F(x, αᵢ)`.
* `POLY.Polynomial.adjoinRootNorm_mul`: the norm is multiplicative.
* `POLY.Polynomial.exists_irreducible_associated_adjoinRootNorm_pow`: the norm of an irreducible
  `f` is, up to a constant, a power of an irreducible polynomial of `K[x]`.
* `POLY.Polynomial.finite_setOf_not_squarefree_adjoinRootNorm_comp`: for squarefree `f`,
  `N(f(x - sα))` is squarefree for all but finitely many `s ∈ K`.
* `POLY.Polynomial.associated_prod_gcd_of_squarefree_adjoinRootNorm` and
  `POLY.Polynomial.irreducible_gcd_of_squarefree_adjoinRootNorm`: if `N(f)` is squarefree with
  irreducible factors `G₁, …, G_k`, then `f = ∏ gcd(f, Gᵢ)` up to a constant, and each
  `gcd(f, Gᵢ)` is irreducible over `K(α)`.

## References

* F. Winkler, *Polynomial Algorithms in Computer Algebra*, §5.4, Theorems 5.4.1 and 5.4.2,
  p. 141, and Lemma 5.4.3 and Theorem 5.4.5, p. 142.
* M. Pohst and H. Zassenhaus, *Algorithmic Algebraic Number Theory*, §5.4, Definition (4.6)
  and Lemmas (4.8) and (4.9), p. 346.
-/

public section

open Polynomial UniqueFactorizationMonoid

namespace POLY

namespace Polynomial

variable {K : Type*} [Field K] {P : K[X]}

/-- The polynomial `F ∈ K[x][y]` representing `f ∈ (K[y]/(P))[x]`: the coefficient of `xʲ` in
`f` is replaced by its representative of degree less than `deg P` in `K[y]`, so that
`f = F(x, α)` with `α` the class of `y`. The outer variable of `K[x][y]` is `y`. See Winkler,
*Polynomial Algorithms in Computer Algebra*, §5.4, p. 141. -/
noncomputable def normLift (hP : P.Monic) (f : (AdjoinRoot P)[X]) : K[X][X] :=
  ∑ j ∈ f.support, (AdjoinRoot.modByMonicHom hP (f.coeff j)).map C * C (X ^ j)

/-- Defining equation of `POLY.Polynomial.normLift`. -/
theorem normLift_def (hP : P.Monic) (f : (AdjoinRoot P)[X]) :
    normLift hP f =
      ∑ j ∈ f.support, (AdjoinRoot.modByMonicHom hP (f.coeff j)).map C * C (X ^ j) := by
  rw [normLift]

/-- `F(x, α) = f`: substituting `y = α` in `normLift hP f` gives back `f`. -/
theorem eval_map_normLift (hP : P.Monic) (f : (AdjoinRoot P)[X]) :
    ((normLift hP f).map (mapRingHom (AdjoinRoot.of P))).eval (C (AdjoinRoot.root P)) = f := by
  sorry

/-- The **norm** `N(f) = Res_y(P, F) ∈ K[x]` of `f = F(x, α) ∈ K(α)[x]`, for `P` monic.
See Winkler, *Polynomial Algorithms in Computer Algebra*, §5.4, p. 141, and Pohst–Zassenhaus,
*Algorithmic Algebraic Number Theory*, §5.4, Definition (4.6), p. 346. -/
noncomputable def adjoinRootNorm (hP : P.Monic) (f : (AdjoinRoot P)[X]) : K[X] :=
  resultant (P.map C) (normLift hP f)

/-- Defining equation of `POLY.Polynomial.adjoinRootNorm`. -/
theorem adjoinRootNorm_def (hP : P.Monic) (f : (AdjoinRoot P)[X]) :
    adjoinRootNorm hP f = resultant (P.map C) (normLift hP f) := by
  rw [adjoinRootNorm]

/-- **The norm as a product over conjugates**: if `P` splits in the field `Ω` with roots
`α₁, …, αₙ`, then the image of `N(f)` in `Ω[x]` is `∏ᵢ F(x, αᵢ)`. See Winkler,
*Polynomial Algorithms in Computer Algebra*, §5.4, p. 141. -/
theorem map_adjoinRootNorm_eq_prod (hP : P.Monic) (f : (AdjoinRoot P)[X]) {Ω : Type*}
    [Field Ω] [Algebra K Ω] (hsplit : (P.aroots Ω).card = P.natDegree) :
    (adjoinRootNorm hP f).map (algebraMap K Ω) =
      ((P.aroots Ω).map fun β ↦
        ((normLift hP f).map (mapRingHom (algebraMap K Ω))).eval (C β)).prod := by
  sorry

/-- **Multiplicativity of the norm**: `N(fg) = N(f) N(g)` for `P` monic. See
Winkler, *Polynomial Algorithms in Computer Algebra*, Theorem 5.4.1, p. 141. -/
theorem adjoinRootNorm_mul (hP : P.Monic) (f g : (AdjoinRoot P)[X]) :
    adjoinRootNorm hP (f * g) = adjoinRootNorm hP f * adjoinRootNorm hP g := by
  sorry

/-- **Norm of an irreducible polynomial**: if `f` is irreducible over `K(α)`, then `N(f)` is,
up to a constant factor, a power of an irreducible polynomial of `K[x]`. See Winkler,
*Polynomial Algorithms in Computer Algebra*, Theorem 5.4.2, p. 141. -/
theorem exists_irreducible_associated_adjoinRootNorm_pow [CharZero K] (hP : P.Monic)
    [Fact (Irreducible P)] {f : (AdjoinRoot P)[X]} (hf : Irreducible f) :
    ∃ (G : K[X]) (k : ℕ), Irreducible G ∧ Associated (adjoinRootNorm hP f) (G ^ k) := by
  sorry

/-- **The squarefree shift**: if `f` is squarefree over `K(α)`, then `N(f(x - sα))` is
squarefree for all but finitely many `s ∈ K`. See Winkler, *Polynomial Algorithms in Computer
Algebra*, Lemma 5.4.3, p. 142. -/
theorem finite_setOf_not_squarefree_adjoinRootNorm_comp [CharZero K] (hP : P.Monic)
    [Fact (Irreducible P)] {f : (AdjoinRoot P)[X]} (hf : Squarefree f) :
    {s : K | ¬ Squarefree (adjoinRootNorm hP
      (f.comp (X - C (algebraMap K (AdjoinRoot P) s * AdjoinRoot.root P))))}.Finite := by
  sorry

open scoped Classical in
/-- **Factorization from the norm, product**: if `f ≠ 0` and `N(f)` is squarefree with
irreducible factors `G₁, …, G_k` in `K[x]`, then `f = ∏ᵢ gcd(f, Gᵢ)` up to a constant factor,
the gcds taken in `K(α)[x]`. See Winkler, *Polynomial Algorithms in Computer Algebra*,
Theorem 5.4.5, p. 142. -/
theorem associated_prod_gcd_of_squarefree_adjoinRootNorm [CharZero K] (hP : P.Monic)
    [Fact (Irreducible P)] {f : (AdjoinRoot P)[X]} (hf : f ≠ 0)
    (hN : Squarefree (adjoinRootNorm hP f)) :
    Associated f ((normalizedFactors (adjoinRootNorm hP f)).map
      fun G ↦ gcd f (G.map (algebraMap K (AdjoinRoot P)))).prod := by
  sorry

open scoped Classical in
/-- **Factorization from the norm, irreducibility**: if `f ≠ 0` and `N(f)` is squarefree, then
for each irreducible factor `G` of `N(f)` in `K[x]` the gcd `gcd(f, G)` in `K(α)[x]` is
irreducible. See Winkler, *Polynomial Algorithms in Computer Algebra*, Theorem 5.4.5,
p. 142. -/
theorem irreducible_gcd_of_squarefree_adjoinRootNorm [CharZero K] (hP : P.Monic)
    [Fact (Irreducible P)] {f : (AdjoinRoot P)[X]} (hf : f ≠ 0)
    (hN : Squarefree (adjoinRootNorm hP f)) {G : K[X]}
    (hG : G ∈ normalizedFactors (adjoinRootNorm hP f)) :
    Irreducible (gcd f (G.map (algebraMap K (AdjoinRoot P)))) := by
  sorry

end Polynomial

end POLY
