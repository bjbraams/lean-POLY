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
import POLY.FactorizationAlgorithms.Basic
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
import Mathlib.FieldTheory.Minpoly.Field
import Mathlib.FieldTheory.Perfect
import Mathlib.FieldTheory.SplittingField.Construction
import Mathlib.RingTheory.Coprime.Lemmas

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
* `POLY.Polynomial.dvd_map_adjoinRootNorm`: `f ∣ N(f)` in `K(α)[x]`.
* `POLY.Polynomial.adjoinRootNorm_map`: `N(g) = gⁿ` for `g ∈ K[x]`.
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
  have key : ∀ r : K[X], ((r.map C).map (mapRingHom (AdjoinRoot.of P))).eval
      (C (AdjoinRoot.root P)) = C (AdjoinRoot.mk P r) := fun r ↦ by
    have hc : (mapRingHom (AdjoinRoot.of P)).comp C = C.comp (AdjoinRoot.of P) :=
      RingHom.ext fun a ↦ by rw [RingHom.comp_apply, coe_mapRingHom, map_C, RingHom.comp_apply]
    rw [Polynomial.map_map, eval_map, hc, ← AdjoinRoot.aeval_eq, aeval_def,
      AdjoinRoot.algebraMap_eq, hom_eval₂]
  rw [normLift, Polynomial.map_sum, eval_finsetSum]
  conv_rhs => rw [f.as_sum_support_C_mul_X_pow]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [Polynomial.map_mul, eval_mul, key, AdjoinRoot.mk_leftInverse hP, Polynomial.map_C, eval_C,
    coe_mapRingHom, Polynomial.map_pow, map_X]

/-- `F(x, β) = f^ψ`: substituting a root `β ∈ Ω` of `P` for `y` in `normLift hP f` gives the image
of `f` under the homomorphism `ψ : K(α) → Ω`, `α ↦ β`. -/
theorem eval_map_normLift_eq_map (hP : P.Monic) (f : (AdjoinRoot P)[X]) {Ω : Type*}
    [CommRing Ω] [Algebra K Ω] {β : Ω} (hβ : P.eval₂ (algebraMap K Ω) β = 0) :
    ((normLift hP f).map (mapRingHom (algebraMap K Ω))).eval (C β) =
      f.map (AdjoinRoot.lift (algebraMap K Ω) β hβ) := by
  have key : ∀ r : K[X], ((r.map C).map (mapRingHom (algebraMap K Ω))).eval (C β) =
      C (r.eval₂ (algebraMap K Ω) β) := fun r ↦ by
    have hc : (mapRingHom (algebraMap K Ω)).comp C = C.comp (algebraMap K Ω) :=
      RingHom.ext fun a ↦ by rw [RingHom.comp_apply, coe_mapRingHom, map_C, RingHom.comp_apply]
    rw [Polynomial.map_map, eval_map, hc, hom_eval₂]
  rw [normLift, Polynomial.map_sum, eval_finsetSum]
  conv_rhs => rw [f.as_sum_support_C_mul_X_pow, Polynomial.map_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [Polynomial.map_mul, eval_mul, key, Polynomial.map_C, eval_C, coe_mapRingHom,
    Polynomial.map_pow, map_X, Polynomial.map_mul, Polynomial.map_C, Polynomial.map_pow, map_X]
  conv_rhs => rw [← AdjoinRoot.mk_leftInverse hP (f.coeff j), AdjoinRoot.lift_mk]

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
  set φ : K[X] →+* Ω[X] := mapRingHom (algebraMap K Ω)
  have hφ : Function.Injective φ := map_injective _ (algebraMap K Ω).injective
  have hPΩ : (P.map (algebraMap K Ω)).Splits :=
    splits_iff_card_roots.mpr (by rw [natDegree_map, ← hsplit, aroots_def])
  have hPC : (P.map C).map φ = (P.map (algebraMap K Ω)).map C := by
    rw [Polynomial.map_map, Polynomial.map_map]
    congr 1
    exact RingHom.ext fun a ↦ by
      rw [RingHom.comp_apply, coe_mapRingHom, map_C, RingHom.comp_apply]
  have hsp : ((P.map C).map φ).Splits := hPC ▸ hPΩ.map C
  have hm : ((P.map C).map φ).Monic := (hP.map C).map φ
  have hdeg : ((P.map C).map φ).natDegree = (P.map C).natDegree :=
    natDegree_map_eq_of_injective hφ _
  rw [adjoinRootNorm, ← coe_mapRingHom, ← resultant_map_map, ← hdeg,
    resultant_eq_prod_eval _ _ _ natDegree_map_le hsp, hm.leadingCoeff, one_pow, one_mul, hPC,
    hPΩ.roots_map_of_injective C_injective, Multiset.map_map, aroots_def]
  rfl

/-- **Multiplicativity of the norm**: `N(fg) = N(f) N(g)` for `P` monic. See
Winkler, *Polynomial Algorithms in Computer Algebra*, Theorem 5.4.1, p. 141. -/
theorem adjoinRootNorm_mul (hP : P.Monic) (f g : (AdjoinRoot P)[X]) :
    adjoinRootNorm hP (f * g) = adjoinRootNorm hP f * adjoinRootNorm hP g := by
  set Ω := P.SplittingField
  have hsplit : (P.aroots Ω).card = P.natDegree := by
    rw [aroots_def, ← (SplittingField.splits P).natDegree_eq_card_roots, natDegree_map]
  refine map_injective (algebraMap K Ω) (algebraMap K Ω).injective ?_
  rw [Polynomial.map_mul, map_adjoinRootNorm_eq_prod hP _ hsplit,
    map_adjoinRootNorm_eq_prod hP _ hsplit, map_adjoinRootNorm_eq_prod hP _ hsplit,
    ← Multiset.prod_map_mul]
  congr 1
  refine Multiset.map_congr rfl fun β hβ ↦ ?_
  have hβ' : P.eval₂ (algebraMap K Ω) β = 0 := by
    rw [← aeval_def]
    exact (mem_aroots'.mp hβ).2
  rw [eval_map_normLift_eq_map hP _ hβ', eval_map_normLift_eq_map hP _ hβ',
    eval_map_normLift_eq_map hP _ hβ', Polynomial.map_mul]

/-- The homomorphism `K(α) → Ω`, `α ↦ β`, restricts to the structure map on `K`. -/
theorem lift_comp_algebraMap {Ω : Type*} [CommRing Ω] [Algebra K Ω] {β : Ω}
    (hβ : P.eval₂ (algebraMap K Ω) β = 0) :
    (AdjoinRoot.lift (algebraMap K Ω) β hβ).comp (algebraMap K (AdjoinRoot P)) =
      algebraMap K Ω :=
  RingHom.ext fun r ↦ by rw [RingHom.comp_apply, AdjoinRoot.algebraMap_eq, AdjoinRoot.lift_of]

/-- **Norm of an irreducible polynomial, refined**: if `f` is irreducible over `K(α)`, then
there is an irreducible `G ∈ K[x]` with `f ∣ G` in `K(α)[x]` and `N(f)` associated to `G^k` for
some `k ≥ 1`. See Winkler, *Polynomial Algorithms in Computer Algebra*, Theorem 5.4.2, p. 141. -/
theorem exists_irreducible_dvd_map_associated_adjoinRootNorm_pow (hP : P.Monic)
    [Fact (Irreducible P)] {f : (AdjoinRoot P)[X]} (hf : Irreducible f) :
    ∃ (G : K[X]) (k : ℕ), Irreducible G ∧ f ∣ G.map (algebraMap K (AdjoinRoot P)) ∧ 0 < k ∧
      Associated (adjoinRootNorm hP f) (G ^ k) := by
  classical
  set Ω := AlgebraicClosure K
  have hPirr : Irreducible P := Fact.out
  have hsplit : (P.aroots Ω).card = P.natDegree := by
    rw [aroots_def, ← (IsAlgClosed.splits (P.map (algebraMap K Ω))).natDegree_eq_card_roots,
      natDegree_map]
  have hroot : ∀ β ∈ P.aroots Ω, P.eval₂ (algebraMap K Ω) β = 0 := fun β hβ ↦ by
    rw [← aeval_def]
    exact (mem_aroots'.mp hβ).2
  -- the norm over `Ω` as a product of conjugates of `f`
  have hN : ∀ θ : Ω, ((adjoinRootNorm hP f).map (algebraMap K Ω)).eval θ = 0 →
      ∃ (β : Ω) (hβ : P.eval₂ (algebraMap K Ω) β = 0),
        (f.map (AdjoinRoot.lift (algebraMap K Ω) β hβ)).eval θ = 0 := fun θ hθ ↦ by
    rw [map_adjoinRootNorm_eq_prod hP _ hsplit, eval_multiset_prod,
      Multiset.prod_eq_zero_iff, Multiset.map_map, Multiset.mem_map] at hθ
    obtain ⟨β, hβ, hβ0⟩ := hθ
    refine ⟨β, hroot β hβ, ?_⟩
    rw [Function.comp_apply, eval_map_normLift_eq_map hP _ (hroot β hβ)] at hβ0
    exact hβ0
  have hN0 : adjoinRootNorm hP f ≠ 0 := by
    intro h0
    have := map_adjoinRootNorm_eq_prod hP f hsplit
    rw [h0, Polynomial.map_zero, eq_comm, Multiset.prod_eq_zero_iff, Multiset.mem_map] at this
    obtain ⟨β, hβ, hβ0⟩ := this
    rw [eval_map_normLift_eq_map hP _ (hroot β hβ), Polynomial.map_eq_zero_iff
      (AdjoinRoot.lift (algebraMap K Ω) β (hroot β hβ)).injective] at hβ0
    exact hf.ne_zero hβ0
  -- a root `θ` of a conjugate of `f`, and its minimal polynomial `G`
  obtain ⟨β₀, hβ₀⟩ := IsAlgClosed.exists_aeval_eq_zero Ω P (degree_pos_of_irreducible hPirr).ne'
  have hβ₀' : P.eval₂ (algebraMap K Ω) β₀ = 0 := by rwa [← aeval_def]
  set ψ₀ := AdjoinRoot.lift (algebraMap K Ω) β₀ hβ₀'
  obtain ⟨θ, hθ⟩ := IsAlgClosed.exists_root (f.map ψ₀) (by
    rw [degree_map]
    exact (degree_pos_of_irreducible hf).ne')
  set G := minpoly K θ
  have hGirr : Irreducible G := minpoly.irreducible (Algebra.IsIntegral.isIntegral θ)
  -- `f` divides `G` over `K(α)`
  have hfG : f ∣ G.map (algebraMap K (AdjoinRoot P)) := by
    by_contra hnd
    obtain ⟨a, b, hab⟩ := (hf.coprime_iff_not_dvd).mpr hnd
    have := congrArg (fun u ↦ (u.map ψ₀).eval θ) hab
    rw [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_mul, Polynomial.map_map,
      lift_comp_algebraMap, eval_add, eval_mul, eval_mul, hθ.eq_zero, eval_map_algebraMap,
      minpoly.aeval,
      mul_zero, mul_zero, zero_add, Polynomial.map_one, eval_one] at this
    exact zero_ne_one this
  -- every irreducible factor of `N(f)` is associated to `G`
  have hassoc : ∀ H, Irreducible H → H ∣ adjoinRootNorm hP f → Associated H G := by
    intro H hH hHN
    obtain ⟨θ', hθ'⟩ := IsAlgClosed.exists_aeval_eq_zero Ω H (degree_pos_of_irreducible hH).ne'
    obtain ⟨β, hβ, hfθ'⟩ := hN θ' (by
      rw [eval_map, ← aeval_def]
      exact aeval_eq_zero_of_dvd_aeval_eq_zero hHN hθ')
    have hGθ' : aeval θ' G = 0 := by
      have hdvd := Polynomial.map_dvd (AdjoinRoot.lift (algebraMap K Ω) β hβ) hfG
      rw [Polynomial.map_map, lift_comp_algebraMap] at hdvd
      rw [aeval_def, ← eval_map]
      exact eval_eq_zero_of_dvd_of_eval_eq_zero hdvd hfθ'
    have h1 := (minpoly.irreducible (Algebra.IsIntegral.isIntegral θ')).associated_of_dvd hH
      (minpoly.dvd K θ' hθ')
    have h2 := (minpoly.irreducible (Algebra.IsIntegral.isIntegral θ')).associated_of_dvd hGirr
      (minpoly.dvd K θ' hGθ')
    exact h1.symm.trans h2
  have hNu : ¬ IsUnit (adjoinRootNorm hP f) := by
    intro hu
    obtain ⟨c, hc, hcN⟩ := Polynomial.isUnit_iff.mp hu
    have h0 : ((adjoinRootNorm hP f).map (algebraMap K Ω)).eval θ = 0 := by
      rw [map_adjoinRootNorm_eq_prod hP _ hsplit, eval_multiset_prod, Multiset.prod_eq_zero_iff,
        Multiset.map_map, Multiset.mem_map]
      refine ⟨β₀, mem_aroots.mpr ⟨hPirr.ne_zero, hβ₀⟩, ?_⟩
      rw [Function.comp_apply, eval_map_normLift_eq_map hP _ hβ₀']
      exact hθ
    rw [← hcN, Polynomial.map_C, eval_C, map_eq_zero] at h0
    exact hc.ne_zero h0
  refine ⟨G, (normalizedFactors (adjoinRootNorm hP f)).card, hGirr, hfG, ?_, ?_⟩
  · refine Nat.pos_of_ne_zero fun h0 ↦ hNu ?_
    rw [Multiset.card_eq_zero, normalizedFactors_eq_zero_iff hN0] at h0
    obtain ⟨u, hu⟩ := h0
    exact hu ▸ u.isUnit
  have hrep : normalizedFactors (adjoinRootNorm hP f) =
      Multiset.replicate (normalizedFactors (adjoinRootNorm hP f)).card (normalize G) :=
    Multiset.eq_replicate_card.mpr fun g hg ↦ by
      rw [← normalize_normalized_factor g hg]
      exact normalize_eq_normalize_iff.mpr ⟨(hassoc g (irreducible_of_normalized_factor g hg)
        (dvd_of_mem_normalizedFactors hg)).dvd, (hassoc g (irreducible_of_normalized_factor g hg)
        (dvd_of_mem_normalizedFactors hg)).symm.dvd⟩
  refine (prod_normalizedFactors hN0).symm.trans ?_
  rw [hrep, Multiset.prod_replicate, Multiset.card_replicate]
  exact (normalize_associated G).pow_pow

/-- **Norm of an irreducible polynomial**: if `f` is irreducible over `K(α)`, then `N(f)` is,
up to a constant factor, a power of an irreducible polynomial of `K[x]`. See Winkler,
*Polynomial Algorithms in Computer Algebra*, Theorem 5.4.2, p. 141. -/
theorem exists_irreducible_associated_adjoinRootNorm_pow (hP : P.Monic)
    [Fact (Irreducible P)] {f : (AdjoinRoot P)[X]} (hf : Irreducible f) :
    ∃ (G : K[X]) (k : ℕ), Irreducible G ∧ Associated (adjoinRootNorm hP f) (G ^ k) := by
  obtain ⟨G, k, hG, -, -, h⟩ := exists_irreducible_dvd_map_associated_adjoinRootNorm_pow hP hf
  exact ⟨G, k, hG, h⟩

/-- The norm of a polynomial with coefficients in `K` is its `n`-th power: `N(g) = gⁿ`. -/
theorem adjoinRootNorm_map (hP : P.Monic) (g : K[X]) :
    adjoinRootNorm hP (g.map (algebraMap K (AdjoinRoot P))) = g ^ P.natDegree := by
  set Ω := AlgebraicClosure K
  have hsplit : (P.aroots Ω).card = P.natDegree := by
    rw [aroots_def, ← (IsAlgClosed.splits (P.map (algebraMap K Ω))).natDegree_eq_card_roots,
      natDegree_map]
  refine map_injective (algebraMap K Ω) (algebraMap K Ω).injective ?_
  rw [map_adjoinRootNorm_eq_prod hP _ hsplit, Polynomial.map_pow, ← hsplit,
    ← Multiset.prod_replicate, ← Multiset.map_const']
  congr 1
  refine Multiset.map_congr rfl fun β hβ ↦ ?_
  have hβ' : P.eval₂ (algebraMap K Ω) β = 0 := by
    rw [← aeval_def]
    exact (mem_aroots'.mp hβ).2
  rw [eval_map_normLift_eq_map hP _ hβ', Polynomial.map_map, lift_comp_algebraMap]

/-- `N(1) = 1`. -/
theorem adjoinRootNorm_one (hP : P.Monic) : adjoinRootNorm hP 1 = 1 := by
  have := adjoinRootNorm_map hP 1
  rwa [Polynomial.map_one, one_pow] at this

/-- The norm preserves divisibility. -/
theorem adjoinRootNorm_dvd (hP : P.Monic) {f g : (AdjoinRoot P)[X]} (h : f ∣ g) :
    adjoinRootNorm hP f ∣ adjoinRootNorm hP g := by
  obtain ⟨c, rfl⟩ := h
  rw [adjoinRootNorm_mul]
  exact dvd_mul_right _ _

/-- The norm of a unit is a unit. -/
theorem isUnit_adjoinRootNorm (hP : P.Monic) {u : (AdjoinRoot P)[X]} (hu : IsUnit u) :
    IsUnit (adjoinRootNorm hP u) := by
  obtain ⟨v, hv⟩ := hu.exists_right_inv
  refine IsUnit.of_mul_eq_one (adjoinRootNorm hP v) ?_
  rw [← adjoinRootNorm_mul, hv, adjoinRootNorm_one]

/-- The norm preserves associatedness. -/
theorem associated_adjoinRootNorm (hP : P.Monic) {f g : (AdjoinRoot P)[X]}
    (h : Associated f g) : Associated (adjoinRootNorm hP f) (adjoinRootNorm hP g) := by
  obtain ⟨u, rfl⟩ := h
  rw [adjoinRootNorm_mul]
  exact associated_mul_unit_right _ _ (isUnit_adjoinRootNorm hP u.isUnit)

/-- The norm of a product is the product of the norms. -/
theorem adjoinRootNorm_multiset_prod (hP : P.Monic) (s : Multiset (AdjoinRoot P)[X]) :
    adjoinRootNorm hP s.prod = (s.map (adjoinRootNorm hP)).prod := by
  induction s using Multiset.induction_on with
  | empty => rw [Multiset.prod_zero, Multiset.map_zero, Multiset.prod_zero, adjoinRootNorm_one]
  | cons a s ih =>
    rw [Multiset.prod_cons, adjoinRootNorm_mul, ih, Multiset.map_cons, Multiset.prod_cons]

/-- **`f` divides its norm**: for every monic `P`, `f ∣ N(f)` in `(K[y]/(P))[x]`; for
irreducible `P` this is `f ∣ N(f)` in `K(α)[x]`. (For `P = 1` the quotient is the zero ring.)
See Winkler, *Polynomial Algorithms in Computer Algebra*, §5.4, p. 141. -/
theorem dvd_map_adjoinRootNorm (hP : P.Monic) (f : (AdjoinRoot P)[X]) :
    f ∣ (adjoinRootNorm hP f).map (algebraMap K (AdjoinRoot P)) := by
  by_cases hn0 : P.natDegree = 0
  · have : Subsingleton (AdjoinRoot P) := by
      rw [eq_one_of_monic_natDegree_zero hP hn0]
      refine subsingleton_of_zero_eq_one ?_
      rw [← map_one (AdjoinRoot.mk (1 : K[X])), AdjoinRoot.mk_self]
    exact ⟨1, Subsingleton.elim _ _⟩
  have hn : (P.map C).natDegree ≠ 0 := by rwa [natDegree_map]
  have hex := exists_mul_add_mul_eq_C_resultant (R := K[X]) (m := (P.map C).natDegree)
    (n := (normLift hP f).natDegree) (P.map C) (normLift hP f) le_rfl le_rfl (Or.inl hn)
  obtain ⟨a, b, -, -, hab⟩ := hex
  have hc : (mapRingHom (AdjoinRoot.of P)).comp C = C.comp (AdjoinRoot.of P) :=
    RingHom.ext fun a ↦ by rw [RingHom.comp_apply, coe_mapRingHom, map_C, RingHom.comp_apply]
  have hP0 : ((P.map C).map (mapRingHom (AdjoinRoot.of P))).eval (C (AdjoinRoot.root P)) = 0 := by
    rw [Polynomial.map_map, eval_map, hc, ← hom_eval₂, AdjoinRoot.eval₂_root, map_zero]
  have := congrArg (fun u ↦ (u.map (mapRingHom (AdjoinRoot.of P))).eval
    (C (AdjoinRoot.root P))) hab
  rw [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_mul, eval_add, eval_mul, eval_mul,
    hP0, zero_mul, zero_add, eval_map_normLift, Polynomial.map_C, eval_C, coe_mapRingHom,
    ← adjoinRootNorm_def, ← AdjoinRoot.algebraMap_eq] at this
  exact ⟨_, this.symm⟩

/-- Non-associated irreducible polynomials of `K[x]` stay coprime in `K(α)[x]`. -/
theorem isCoprime_map_of_irreducible {G G' : K[X]} (hG : Irreducible G) (hG' : Irreducible G')
    (h : ¬ Associated G G') :
    IsCoprime (G.map (algebraMap K (AdjoinRoot P))) (G'.map (algebraMap K (AdjoinRoot P))) := by
  have hc : IsCoprime G G' := (hG.coprime_iff_not_dvd).mpr fun hd ↦ h (hG.associated_of_dvd hG' hd)
  obtain ⟨a, b, hab⟩ := hc
  refine ⟨a.map (algebraMap K (AdjoinRoot P)), b.map (algebraMap K (AdjoinRoot P)), ?_⟩
  rw [← Polynomial.map_mul, ← Polynomial.map_mul, ← Polynomial.map_add, hab, Polynomial.map_one]

/-- If an irreducible `q ∈ K(α)[x]` divides an irreducible `G ∈ K[x]`, then `G ∣ N(q)`. -/
theorem dvd_adjoinRootNorm_of_dvd_map (hP : P.Monic) [Fact (Irreducible P)]
    {q : (AdjoinRoot P)[X]} (hq : Irreducible q) {G : K[X]} (hG : Irreducible G)
    (hqG : q ∣ G.map (algebraMap K (AdjoinRoot P))) : G ∣ adjoinRootNorm hP q := by
  obtain ⟨G', k, hG', hqG', hk, hN⟩ :=
    exists_irreducible_dvd_map_associated_adjoinRootNorm_pow hP hq
  by_cases hA : Associated G G'
  · exact hA.dvd.trans ((dvd_pow_self G' hk.ne').trans hN.symm.dvd)
  · exact absurd ((isCoprime_map_of_irreducible hG hG' hA).isUnit_of_dvd' hqG hqG') hq.not_isUnit

/-- If an irreducible `G ∈ K[x]` divides the norm of an irreducible `q ∈ K(α)[x]`, then
`q ∣ G` in `K(α)[x]`. -/
theorem dvd_map_of_dvd_adjoinRootNorm (hP : P.Monic) [Fact (Irreducible P)]
    {q : (AdjoinRoot P)[X]} (hq : Irreducible q) {G : K[X]} (hG : Irreducible G)
    (hGq : G ∣ adjoinRootNorm hP q) : q ∣ G.map (algebraMap K (AdjoinRoot P)) := by
  obtain ⟨G', k, hG', hqG', -, hN⟩ := exists_irreducible_dvd_map_associated_adjoinRootNorm_pow hP hq
  have h1 : G ∣ G' := hG.prime.dvd_of_dvd_pow (hGq.trans hN.dvd)
  exact hqG'.trans (Polynomial.map_dvd _ (hG.associated_of_dvd hG' h1).symm.dvd)

/-- **The squarefree shift**: if `f` is squarefree over `K(α)`, then `N(f(x - sα))` is
squarefree for all but finitely many `s ∈ K`. See Winkler, *Polynomial Algorithms in Computer
Algebra*, Lemma 5.4.3, p. 142. -/
theorem finite_setOf_not_squarefree_adjoinRootNorm_comp [CharZero K] (hP : P.Monic)
    [Fact (Irreducible P)] {f : (AdjoinRoot P)[X]} (hf : Squarefree f) :
    {s : K | ¬ Squarefree (adjoinRootNorm hP
      (f.comp (X - C (algebraMap K (AdjoinRoot P) s * AdjoinRoot.root P))))}.Finite := by
  classical
  set Ω := AlgebraicClosure K
  have : CharZero (AdjoinRoot P) :=
    charZero_of_injective_algebraMap (algebraMap K (AdjoinRoot P)).injective
  have hPirr : Irreducible P := Fact.out
  have hsplit : (P.aroots Ω).card = P.natDegree := by
    rw [aroots_def, ← (IsAlgClosed.splits (P.map (algebraMap K Ω))).natDegree_eq_card_roots,
      natDegree_map]
  set A := P.aroots Ω
  have hroot : ∀ β ∈ A, P.eval₂ (algebraMap K Ω) β = 0 := fun β hβ ↦ by
    rw [← aeval_def]
    exact (mem_aroots'.mp hβ).2
  have hAnd : A.Nodup := nodup_roots (hPirr.separable.map)
  set F : Ω → Ω[X] := fun β ↦ ((normLift hP f).map (mapRingHom (algebraMap K Ω))).eval (C β)
  have hF : ∀ β (hβ : β ∈ A), F β = f.map (AdjoinRoot.lift (algebraMap K Ω) β (hroot β hβ)) :=
    fun β hβ ↦ eval_map_normLift_eq_map hP f (hroot β hβ)
  have hroots : ∀ (p : Ω[X]) (c : Ω), (p.comp (X - C c)).roots.map (fun x ↦ x - c) = p.roots := by
    intro p c
    have := map_roots_comp_C_mul_X_add_C p 1 (-c) isUnit_one
    simpa [sub_eq_add_neg] using this
  have hcomp0 : ∀ (p : Ω[X]) (c : Ω), p ≠ 0 → p.comp (X - C c) ≠ 0 := fun p c hp ↦ by
    rw [sub_eq_add_neg, ← C_neg]
    exact comp_X_add_C_ne_zero_iff.mpr hp
  set R := A.bind fun β ↦ (F β).roots
  set T : Finset Ω := (A.toFinset ×ˢ A.toFinset ×ˢ R.toFinset ×ˢ R.toFinset).image
    fun x ↦ (x.2.2.2 - x.2.2.1) / (x.1 - x.2.1)
  refine ((T : Set Ω).toFinite.preimage (algebraMap K Ω).injective.injOn).subset ?_
  intro s hs
  by_contra hT
  apply hs
  set σ := algebraMap K Ω s
  set g := f.comp (X - C (algebraMap K (AdjoinRoot P) s * AdjoinRoot.root P))
  have hQ : (adjoinRootNorm hP g).map (algebraMap K Ω) =
      (A.map fun β ↦ (F β).comp (X - C (σ * β))).prod := by
    rw [map_adjoinRootNorm_eq_prod hP _ hsplit]
    congr 1
    refine Multiset.map_congr rfl fun β hβ ↦ ?_
    rw [eval_map_normLift_eq_map hP _ (hroot β hβ), hF β hβ, Polynomial.map_comp,
      Polynomial.map_sub, map_X, Polynomial.map_C, map_mul, AdjoinRoot.lift_root,
      ← RingHom.comp_apply, lift_comp_algebraMap]
  have hF0 : ∀ β ∈ A, F β ≠ 0 := fun β hβ ↦ by
    rw [hF β hβ, Ne, Polynomial.map_eq_zero_iff (RingHom.injective _)]
    exact hf.ne_zero
  have hFnd : ∀ β ∈ A, (F β).roots.Nodup := fun β hβ ↦ by
    rw [hF β hβ]
    exact nodup_roots (PerfectField.separable_iff_squarefree.mpr hf).map
  have hQ0 : (A.map fun β ↦ (F β).comp (X - C (σ * β))).prod ≠ 0 := by
    refine Multiset.prod_ne_zero fun h0 ↦ ?_
    obtain ⟨β, hβ, h⟩ := Multiset.mem_map.mp h0
    exact hcomp0 _ _ (hF0 β hβ) h
  have hQsq : Squarefree (A.map fun β ↦ (F β).comp (X - C (σ * β))).prod := by
    refine ((nodup_roots_iff_of_splits hQ0 (IsAlgClosed.splits _)).mp ?_).squarefree
    rw [roots_multiset_prod _ fun h0 ↦ hQ0 (Multiset.prod_eq_zero h0), Multiset.bind_map,
      Multiset.nodup_bind]
    refine ⟨fun β hβ ↦ Multiset.Nodup.of_map _ ((hroots _ _).symm ▸ hFnd β hβ), ?_⟩
    refine hAnd.pairwise fun β hβ β' hβ' hne ↦ Multiset.disjoint_left.mpr fun {x} hx hx' ↦ hT ?_
    have hγ : x - σ * β ∈ R := Multiset.mem_bind.mpr
      ⟨β, hβ, hroots (F β) (σ * β) ▸ Multiset.mem_map_of_mem _ hx⟩
    have hγ' : x - σ * β' ∈ R := Multiset.mem_bind.mpr
      ⟨β', hβ', hroots (F β') (σ * β') ▸ Multiset.mem_map_of_mem _ hx'⟩
    refine Finset.mem_image.mpr ⟨(β, β', x - σ * β, x - σ * β'), ?_, ?_⟩
    · simp only [Finset.mem_product, Multiset.mem_toFinset]
      exact ⟨hβ, hβ', hγ, hγ'⟩
    · rw [div_eq_iff (sub_ne_zero.mpr hne)]
      ring
  intro x hx
  refine (isUnit_map (algebraMap K Ω)).mp (hQsq _ ?_)
  rw [← Polynomial.map_mul, ← hQ]
  exact Polynomial.map_dvd _ hx

open scoped Classical in
/-- **Factorization from the norm, product**: if `N(f)` is squarefree with
irreducible factors `G₁, …, G_k` in `K[x]`, then `f = ∏ᵢ gcd(f, Gᵢ)` up to a constant factor,
the gcds taken in `K(α)[x]`. See Winkler, *Polynomial Algorithms in Computer Algebra*,
Theorem 5.4.5, p. 142. -/
theorem associated_prod_gcd_of_squarefree_adjoinRootNorm (hP : P.Monic)
    [Fact (Irreducible P)] {f : (AdjoinRoot P)[X]}
    (hN : Squarefree (adjoinRootNorm hP f)) :
    Associated f ((normalizedFactors (adjoinRootNorm hP f)).map
      fun G ↦ gcd f (G.map (algebraMap K (AdjoinRoot P)))).prod := by
  set N := adjoinRootNorm hP f
  have hN0 : N ≠ 0 := hN.ne_zero
  have hnd : (normalizedFactors N).Nodup := (squarefree_iff_nodup_normalizedFactors hN0).mp hN
  have hfin : ∀ φ : K[X] → (AdjoinRoot P)[X],
      ((normalizedFactors N).map φ).prod = ∏ G ∈ (normalizedFactors N).toFinset, φ G := fun φ ↦ by
    rw [Finset.prod_eq_multiset_prod, Multiset.toFinset_val, hnd.dedup]
  have hcop : ((normalizedFactors N).toFinset : Set K[X]).Pairwise
      (fun G G' ↦ IsCoprime (G.map (algebraMap K (AdjoinRoot P)))
        (G'.map (algebraMap K (AdjoinRoot P)))) := by
    intro G hG G' hG' hne
    rw [Finset.mem_coe, Multiset.mem_toFinset] at hG hG'
    refine isCoprime_map_of_irreducible (irreducible_of_normalized_factor _ hG)
      (irreducible_of_normalized_factor _ hG') fun hA ↦ hne ?_
    exact hA.eq_of_normalized (normalize_normalized_factor _ hG)
      (normalize_normalized_factor _ hG')
  rw [hfin]
  refine associated_of_dvd_dvd ?_ (Finset.prod_dvd_of_coprime ?_ fun G _ ↦ gcd_dvd_left _ _)
  · have h1 := dvd_map_adjoinRootNorm hP f
    have h2 : N.map (algebraMap K (AdjoinRoot P)) ∣
        ∏ G ∈ (normalizedFactors N).toFinset, G.map (algebraMap K (AdjoinRoot P)) := by
      rw [← hfin, ← Polynomial.map_multiset_prod]
      exact Polynomial.map_dvd _ (prod_normalizedFactors hN0).symm.dvd
    exact (dvd_gcd dvd_rfl (h1.trans h2)).trans (gcd_prod_dvd_prod_gcd _ _ _)
  · intro G hG G' hG' hne
    exact ((hcop hG hG' hne).of_isCoprime_of_dvd_left (gcd_dvd_right _ _)).of_isCoprime_of_dvd_right
      (gcd_dvd_right _ _)

open scoped Classical in
/-- **Factorization from the norm, irreducibility**: if `N(f)` is squarefree, then for each
irreducible factor `G` of `N(f)` in `K[x]` the gcd `gcd(f, G)` in `K(α)[x]` is irreducible.
(The hypothesis excludes `f = 0`, since `N(0) = 0` is not squarefree.) See Winkler, *Polynomial
Algorithms in Computer Algebra*, Theorem 5.4.5, p. 142. -/
theorem irreducible_gcd_of_squarefree_adjoinRootNorm (hP : P.Monic)
    [Fact (Irreducible P)] {f : (AdjoinRoot P)[X]}
    (hN : Squarefree (adjoinRootNorm hP f)) {G : K[X]}
    (hG : G ∈ normalizedFactors (adjoinRootNorm hP f)) :
    Irreducible (gcd f (G.map (algebraMap K (AdjoinRoot P)))) := by
  have hf : f ≠ 0 := by
    rintro rfl
    have h0 := adjoinRootNorm_map hP (0 : K[X])
    rw [Polynomial.map_zero, zero_pow (Fact.out : Irreducible P).natDegree_pos.ne'] at h0
    exact not_squarefree_zero (h0 ▸ hN)
  have hGirr := irreducible_of_normalized_factor G hG
  set H := gcd f (G.map (algebraMap K (AdjoinRoot P)))
  have hH0 : H ≠ 0 := fun h ↦ hf ((gcd_eq_zero_iff _ _).mp h).1
  have hHf : H ∣ f := gcd_dvd_left _ _
  have hHG : H ∣ G.map (algebraMap K (AdjoinRoot P)) := gcd_dvd_right _ _
  refine irreducible_iff.mpr ⟨fun hu ↦ ?_, fun a b hab ↦ ?_⟩
  · have hGN : G ∣ adjoinRootNorm hP (normalizedFactors f).prod :=
      (dvd_of_mem_normalizedFactors hG).trans
        (associated_adjoinRootNorm hP (prod_normalizedFactors hf)).symm.dvd
    rw [adjoinRootNorm_multiset_prod] at hGN
    obtain ⟨q, hq, hGq⟩ := hGirr.prime.exists_mem_multiset_map_dvd hGN
    have hqirr := irreducible_of_normalized_factor q hq
    have hqH : q ∣ H := dvd_gcd (dvd_of_mem_normalizedFactors hq)
      (dvd_map_of_dvd_adjoinRootNorm hP hqirr hGirr hGq)
    exact hqirr.not_isUnit (isUnit_of_dvd_unit hqH hu)
  · by_contra hcon
    rw [not_or] at hcon
    have ha0 : a ≠ 0 := by
      rintro rfl
      rw [zero_mul] at hab
      exact hH0 hab
    have hb0 : b ≠ 0 := by
      rintro rfl
      rw [mul_zero] at hab
      exact hH0 hab
    obtain ⟨q, hq, hqa⟩ := WfDvdMonoid.exists_irreducible_factor hcon.1 ha0
    obtain ⟨q', hq', hq'b⟩ := WfDvdMonoid.exists_irreducible_factor hcon.2 hb0
    have hqq' : q * q' ∣ H := hab ▸ mul_dvd_mul hqa hq'b
    have h1 := dvd_adjoinRootNorm_of_dvd_map hP hq hGirr
      (((dvd_mul_right q q').trans hqq').trans hHG)
    have h2 := dvd_adjoinRootNorm_of_dvd_map hP hq' hGirr
      (((dvd_mul_left q' q).trans hqq').trans hHG)
    have h3 := adjoinRootNorm_dvd hP (hqq'.trans hHf)
    rw [adjoinRootNorm_mul] at h3
    exact hGirr.not_isUnit (hN G ((mul_dvd_mul h1 h2).trans h3))

end Polynomial

end POLY
