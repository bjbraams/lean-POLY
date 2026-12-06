/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import Mathlib.FieldTheory.Finite.Basic
public import Mathlib.LinearAlgebra.Matrix.Rank
public import Mathlib.RingTheory.AdjoinRoot
public import Mathlib.RingTheory.Polynomial.UniqueFactorization

/-!
# Berlekamp's algorithm

Let `f ∈ 𝔽_q[x]` be monic of degree `n ≥ 1` and `R = 𝔽_q[x]/(f)`. This file defines the
Berlekamp subalgebra `B = {h ∈ R : h^q = h}` and the Petr–Berlekamp matrix `Q` of the Frobenius
`h ↦ h^q` of `R` in the basis `1, x, …, x^{n-1}`, and states the theorems on which Berlekamp's
factoring algorithm rests (synopsis item 10.3). Gcds are the normalized (monic) gcds of `K[X]`.

The running-time claim of the source (deterministic, polynomial in `n` and `q`) concerns a cost
model that is not formalized here.

## Main definitions

* `POLY.Polynomial.berlekampSubalgebra f`: the subalgebra of `K[X]/(f)` fixed by the Frobenius.
* `POLY.Polynomial.berlekampMatrix f hf`: the matrix `Q` of the Frobenius of `K[X]/(f)` in the
  power basis.

## Main results

* `POLY.Polynomial.prod_gcd_sub_C_eq` and `POLY.Polynomial.exists_gcd_sub_C_nontrivial`:
  if `h^q ≡ h (mod f)`, then `f = ∏_{c ∈ 𝔽_q} gcd(f, h - c)`, nontrivially when
  `1 ≤ deg h < n`.
* `POLY.Polynomial.mk_mem_berlekampSubalgebra_iff`: for squarefree `f = f₁ ⋯ f_r`, `h` lies in
  `B` if and only if `h` is congruent to a constant modulo every `fᵢ`; that is, `B` corresponds
  to `𝔽_q^r` under the Chinese remainder isomorphism.
* `POLY.Polynomial.finrank_berlekampSubalgebra` and
  `POLY.Polynomial.card_normalizedFactors_eq_sub_rank`: `dim B = r = n - rank(Q - I)`.
* `POLY.Polynomial.irreducible_iff_rank_berlekampMatrix_sub_one`: `f` is irreducible if and
  only if `rank(Q - I) = n - 1`.
* `POLY.Polynomial.exists_basis_separates`: every basis of `B` separates any two distinct
  irreducible factors of `f`.

## References

* R. Lidl and H. Niederreiter, *Finite Fields*, Theorem 4.1, p. 148, and pp. 149–150.
* J. von zur Gathen and J. Gerhard, *Modern Computer Algebra*, §14.8, pp. 401–402.
* M. Mignotte, *Mathematics for Computer Algebra*, Theorem 6.2, p. 251.
-/

public section

open Polynomial UniqueFactorizationMonoid

namespace POLY

namespace Polynomial

variable {K : Type*} [Field K] [Fintype K]

/-- The **Berlekamp subalgebra** `B = {h ∈ K[X]/(f) : h^q = h}` of `K[X]/(f)`, the fixed
subalgebra of the Frobenius `h ↦ h^q`, `q = |K|`. As a subspace it is the kernel of the
`𝔽_q`-linear map `h ↦ h^q - h`. See von zur Gathen–Gerhard, *Modern Computer Algebra*, §14.8,
p. 401. -/
noncomputable def berlekampSubalgebra (f : K[X]) : Subalgebra K (AdjoinRoot f) :=
  AlgHom.equalizer (FiniteField.frobeniusAlgHom K (AdjoinRoot f)) (AlgHom.id K _)

/-- An element `h` lies in the Berlekamp subalgebra if and only if `h^q = h`. -/
theorem mem_berlekampSubalgebra {f : K[X]} {h : AdjoinRoot f} :
    h ∈ berlekampSubalgebra f ↔ h ^ Fintype.card K = h := by
  rw [berlekampSubalgebra, AlgHom.mem_equalizer, FiniteField.frobeniusAlgHom_apply,
    AlgHom.id_apply]

/-- The **Petr–Berlekamp matrix** `Q` of a monic `f`: the matrix of the Frobenius `h ↦ h^q` of
`K[X]/(f)` in the basis `1, x, …, x^{n-1}`, `n = deg f`. See von zur Gathen–Gerhard,
*Modern Computer Algebra*, §14.8, p. 402. -/
noncomputable def berlekampMatrix (f : K[X]) (hf : f.Monic) :
    Matrix (Fin f.natDegree) (Fin f.natDegree) K :=
  LinearMap.toMatrix (AdjoinRoot.powerBasis' hf).basis (AdjoinRoot.powerBasis' hf).basis
    (FiniteField.frobeniusAlgHom K (AdjoinRoot f)).toLinearMap

/-- Defining equation of the Petr–Berlekamp matrix. -/
theorem berlekampMatrix_def (f : K[X]) (hf : f.Monic) :
    berlekampMatrix f hf =
      LinearMap.toMatrix (AdjoinRoot.powerBasis' hf).basis (AdjoinRoot.powerBasis' hf).basis
        (FiniteField.frobeniusAlgHom K (AdjoinRoot f)).toLinearMap := by
  rw [berlekampMatrix]

variable [DecidableEq K]

/-- If `h^q ≡ h (mod f)` for a monic `f ∈ 𝔽_q[x]`, then `f = ∏_{c ∈ 𝔽_q} gcd(f, h - c)`.
See Lidl–Niederreiter, *Finite Fields*, Theorem 4.1, p. 148. -/
theorem prod_gcd_sub_C_eq {f h : K[X]} (hf : f.Monic) (hh : f ∣ h ^ Fintype.card K - h) :
    ∏ c : K, gcd f (h - C c) = f := by
  sorry

/-- If moreover `1 ≤ deg h < deg f`, the factorization `f = ∏_c gcd(f, h - c)` is nontrivial:
some `gcd(f, h - c)` is neither `1` nor `f`. See Lidl–Niederreiter, *Finite Fields*, Theorem 4.1,
p. 148, and the remark on p. 149. -/
theorem exists_gcd_sub_C_nontrivial {f h : K[X]} (hf : f.Monic)
    (hh : f ∣ h ^ Fintype.card K - h) (h1 : 1 ≤ h.natDegree) (hn : h.natDegree < f.natDegree) :
    ∃ c : K, gcd f (h - C c) ≠ 1 ∧ gcd f (h - C c) ≠ f := by
  sorry

/-- **Structure of the Berlekamp subalgebra**: let `f` be monic and squarefree. The class of
`h ∈ K[X]` lies in `B` if and only if `h` is congruent to a constant modulo every irreducible
factor of `f`. Under the Chinese remainder isomorphism `K[X]/(f) ≅ ∏ᵢ K[X]/(fᵢ)` this says that
`B` corresponds to `𝔽_q × ⋯ × 𝔽_q`. See von zur Gathen–Gerhard, *Modern Computer Algebra*,
§14.8, p. 401. -/
theorem mk_mem_berlekampSubalgebra_iff {f : K[X]} (hf : f.Monic) (hsq : Squarefree f)
    (h : K[X]) :
    AdjoinRoot.mk f h ∈ berlekampSubalgebra f ↔
      ∀ g ∈ normalizedFactors f, ∃ c : K, g ∣ h - C c := by
  sorry

/-- **Dimension of the Berlekamp subalgebra**: for monic squarefree `f`, `dim B` is the number
`r` of irreducible factors of `f`. See Lidl–Niederreiter, *Finite Fields*, pp. 149–150. -/
theorem finrank_berlekampSubalgebra {f : K[X]} (hf : f.Monic) (hsq : Squarefree f) :
    Module.finrank K (berlekampSubalgebra f) = (normalizedFactors f).card := by
  sorry

/-- **Rank formula**: for monic squarefree `f` of degree `n`, the number of irreducible factors
of `f` is `n - rank(Q - I)`. See Lidl–Niederreiter, *Finite Fields*, pp. 149–150, and von zur
Gathen–Gerhard, *Modern Computer Algebra*, §14.8, p. 402. -/
theorem card_normalizedFactors_eq_sub_rank {f : K[X]} (hf : f.Monic) (hsq : Squarefree f) :
    (normalizedFactors f).card = f.natDegree - (berlekampMatrix f hf - 1).rank := by
  sorry

/-- **Irreducibility test**: a monic squarefree `f` of degree `n ≥ 1` is irreducible if and only
if `rank(Q - I) = n - 1`. See von zur Gathen–Gerhard, *Modern Computer Algebra*, §14.8,
p. 402. -/
theorem irreducible_iff_rank_berlekampMatrix_sub_one {f : K[X]} (hf : f.Monic)
    (hsq : Squarefree f) (hn : 1 ≤ f.natDegree) :
    Irreducible f ↔ (berlekampMatrix f hf - 1).rank = f.natDegree - 1 := by
  sorry

/-- **Separation of the factors**: let `f` be monic and squarefree, and `b` a basis of `B`.
For any two distinct irreducible factors `g₁ ≠ g₂` of `f` there is a basis element `b j` whose
representatives `h` are congruent to different constants modulo `g₁` and `g₂`. See Mignotte,
*Mathematics for Computer Algebra*, Theorem 6.2(ii)–(iii), p. 251. -/
theorem exists_basis_separates {f : K[X]} (hf : f.Monic) (hsq : Squarefree f) {ι : Type*}
    (b : Module.Basis ι K (berlekampSubalgebra f)) {g₁ g₂ : K[X]}
    (hg₁ : g₁ ∈ normalizedFactors f) (hg₂ : g₂ ∈ normalizedFactors f) (hne : g₁ ≠ g₂) :
    ∃ j : ι, ∀ h : K[X], AdjoinRoot.mk f h = (b j : AdjoinRoot f) →
      ∃ c₁ c₂ : K, c₁ ≠ c₂ ∧ g₁ ∣ h - C c₁ ∧ g₂ ∣ h - C c₂ := by
  sorry

end Polynomial

end POLY
