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
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import POLY.FactorizationAlgorithms.Basic
public import POLY.FactorizationAlgorithms.ChineseRemainder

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
* `POLY.Polynomial.mk_mem_berlekampSubalgebra_iff`: `h` lies in `B` if and only if `h` is
  congruent to a constant modulo every prime power dividing `f`; for squarefree `f = f₁ ⋯ f_r`
  these are the `fᵢ`, and `B` corresponds to `𝔽_q^r` under the Chinese remainder isomorphism.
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

omit [Fintype K] in
/-- For distinct constants `c ≠ c'`, the polynomials `h - c` and `h - c'` are coprime. -/
theorem isCoprime_sub_C_sub_C (h : K[X]) {c c' : K} (hne : c ≠ c') :
    IsCoprime (h - C c) (h - C c') := by
  have hcc : c' - c ≠ 0 := sub_ne_zero.mpr (Ne.symm hne)
  refine ⟨C (c' - c)⁻¹, -C (c' - c)⁻¹, ?_⟩
  rw [neg_mul, ← sub_eq_add_neg, ← mul_sub, sub_sub_sub_cancel_left, ← C_sub, ← C_mul,
    inv_mul_cancel₀ hcc, C_1]

variable [DecidableEq K]

/-- If `h^q ≡ h (mod f)` for a monic `f ∈ 𝔽_q[x]`, then `f = ∏_{c ∈ 𝔽_q} gcd(f, h - c)`.
See Lidl–Niederreiter, *Finite Fields*, Theorem 4.1, p. 148. -/
theorem prod_gcd_sub_C_eq {f h : K[X]} (hf : f.Monic) (hh : f ∣ h ^ Fintype.card K - h) :
    ∏ c : K, gcd f (h - C c) = f := by
  have hcop : ((Finset.univ : Finset K) : Set K).Pairwise
      (Function.onFun IsCoprime fun c ↦ gcd f (h - C c)) := fun c _ c' _ hne ↦
    ((isCoprime_sub_C_sub_C h hne).of_isCoprime_of_dvd_left
      (gcd_dvd_right _ _)).of_isCoprime_of_dvd_right (gcd_dvd_right _ _)
  have h₁ : ∏ c : K, gcd f (h - C c) ∣ f :=
    Finset.prod_dvd_of_coprime hcop fun c _ ↦ gcd_dvd_left _ _
  have h₂ : f ∣ ∏ c : K, gcd f (h - C c) := by
    have key := gcd_prod_dvd_prod_gcd Finset.univ f fun c ↦ h - C c
    rwa [prod_sub_C_eq_pow_card_sub, gcd_eq_normalize (gcd_dvd_left _ _)
      (dvd_gcd dvd_rfl hh), hf.normalize_eq_self] at key
  refine (associated_of_dvd_dvd h₁ h₂).eq_of_normalized ?_ hf.normalize_eq_self
  rw [← coe_normalizeHom, map_prod, coe_normalizeHom]
  exact Finset.prod_congr rfl fun c _ ↦ normalize_gcd _ _

/-- If moreover `1 ≤ deg h < deg f`, the factorization `f = ∏_c gcd(f, h - c)` is nontrivial:
some `gcd(f, h - c)` is neither `1` nor `f`. See Lidl–Niederreiter, *Finite Fields*, Theorem 4.1,
p. 148, and the remark on p. 149. -/
theorem exists_gcd_sub_C_nontrivial {f h : K[X]} (hf : f.Monic)
    (hh : f ∣ h ^ Fintype.card K - h) (h1 : 1 ≤ h.natDegree) (hn : h.natDegree < f.natDegree) :
    ∃ c : K, gcd f (h - C c) ≠ 1 ∧ gcd f (h - C c) ≠ f := by
  have hne : ∀ c, gcd f (h - C c) ≠ f := fun c heq ↦ by
    have hd : f ∣ h - C c := heq ▸ gcd_dvd_right f (h - C c)
    have h0 : h - C c ≠ 0 := fun h0 ↦ by
      rw [sub_eq_zero.mp h0, natDegree_C] at h1
      omega
    have := natDegree_le_of_dvd hd h0
    rw [natDegree_sub_C] at this
    omega
  by_contra! hall
  have hprod := prod_gcd_sub_C_eq hf hh
  rw [Finset.prod_eq_one fun c _ ↦ by_contra fun h1 ↦ hne c (hall c h1)] at hprod
  rw [← hprod, natDegree_one] at hn
  omega

/-- An element of `K[X]/(f)`, `f` squarefree, lies in `B` if and only if each of its Chinese
remainder components lies in `K`. -/
theorem mem_berlekampSubalgebra_iff_crtAlgHom {f : K[X]} (hsq : Squarefree f) (x : AdjoinRoot f) :
    x ∈ berlekampSubalgebra f ↔
      ∀ g : (normalizedFactors f).toFinset,
        ∃ c : K, algebraMap K (AdjoinRoot (g : K[X])) c = crtAlgHom f x g := by
  rw [mem_berlekampSubalgebra, ← (crtAlgHom_injective hsq).eq_iff, map_pow, funext_iff]
  refine forall_congr' fun g ↦ ?_
  have := Fact.mk (irreducible_of_normalized_factor _ (Multiset.mem_toFinset.mp g.2))
  rw [Pi.pow_apply]
  refine ⟨exists_algebraMap_eq_of_pow_card_eq, ?_⟩
  rintro ⟨c, hc⟩
  rw [← hc, ← map_pow, FiniteField.pow_card]

omit [Fintype K] in
/-- If the Chinese remainder component of `h mod f` at `g` is the constant `c`, then
`g ∣ h - c`. -/
theorem dvd_sub_C_of_crtAlgHom_mk_eq {f h : K[X]} {g : (normalizedFactors f).toFinset} {c : K}
    (hc : crtAlgHom f (AdjoinRoot.mk f h) g = algebraMap K (AdjoinRoot (g : K[X])) c) :
    (g : K[X]) ∣ h - C c := by
  rwa [crtAlgHom_mk, AdjoinRoot.algebraMap_eq, ← AdjoinRoot.mk_C, AdjoinRoot.mk_eq_mk] at hc

/-- The `K`-linear map `K^r → K[X]/(f)` sending `(c_g)_g` to the class congruent to `c_g`
modulo each irreducible factor `g` of the monic squarefree `f`. Its range is `B`. -/
noncomputable def berlekampLinearMap {f : K[X]} (hf : f.Monic) (hsq : Squarefree f) :
    ((normalizedFactors f).toFinset → K) →ₗ[K] AdjoinRoot f :=
  (crtAlgEquiv hf hsq).symm.toLinearMap ∘ₗ
    LinearMap.pi fun g ↦ Algebra.linearMap K (AdjoinRoot (g : K[X])) ∘ₗ LinearMap.proj g

omit [Fintype K] in
/-- The Chinese remainder components of `berlekampLinearMap hf hsq c` are the constants `c`. -/
theorem crtAlgHom_berlekampLinearMap {f : K[X]} (hf : f.Monic) (hsq : Squarefree f)
    (c : (normalizedFactors f).toFinset → K) (g : (normalizedFactors f).toFinset) :
    crtAlgHom f (berlekampLinearMap hf hsq c) g = algebraMap K (AdjoinRoot (g : K[X])) (c g) := by
  rw [berlekampLinearMap, LinearMap.comp_apply, AlgEquiv.toLinearMap_apply,
    ← coe_crtAlgEquiv hf hsq, AlgEquiv.apply_symm_apply]
  rfl

omit [Fintype K] in
/-- `berlekampLinearMap` is injective. -/
theorem berlekampLinearMap_injective {f : K[X]} (hf : f.Monic) (hsq : Squarefree f) :
    Function.Injective (berlekampLinearMap hf hsq) := by
  intro c c' hcc
  funext g
  have := Fact.mk (irreducible_of_normalized_factor _ (Multiset.mem_toFinset.mp g.2))
  have := congrFun (congrArg (crtAlgHom f) hcc) g
  rw [crtAlgHom_berlekampLinearMap, crtAlgHom_berlekampLinearMap] at this
  exact (algebraMap K (AdjoinRoot (g : K[X]))).injective this

/-- The range of `berlekampLinearMap` is the Berlekamp subalgebra. -/
theorem range_berlekampLinearMap {f : K[X]} (hf : f.Monic) (hsq : Squarefree f) :
    LinearMap.range (berlekampLinearMap hf hsq) =
      Subalgebra.toSubmodule (berlekampSubalgebra f) := by
  ext x
  rw [Subalgebra.mem_toSubmodule, mem_berlekampSubalgebra_iff_crtAlgHom hsq, LinearMap.mem_range]
  constructor
  · rintro ⟨c, rfl⟩ g
    exact ⟨c g, (crtAlgHom_berlekampLinearMap hf hsq c g).symm⟩
  · intro hx
    choose c hc using hx
    refine ⟨c, crtAlgHom_injective hsq (funext fun g ↦ ?_)⟩
    rw [crtAlgHom_berlekampLinearMap, hc]

omit [Fintype K] [DecidableEq K] in
/-- The rank of `M - 1`, for `M` the matrix of an endomorphism `φ` in a basis `b`, is the rank of
`φ - id`. -/
theorem rank_toMatrix_sub_one {V : Type*} [AddCommGroup V] [Module K V] {ι : Type*} [Fintype ι]
    [DecidableEq ι] (b : Module.Basis ι K V) (φ : V →ₗ[K] V) :
    (LinearMap.toMatrix b b φ - 1).rank =
      Module.finrank K (LinearMap.range (φ - LinearMap.id)) := by
  rw [Matrix.rank_eq_finrank_range_toLin _ b b, map_sub, Matrix.toLin_toMatrix, Matrix.toLin_one]

omit [DecidableEq K] in
/-- The Berlekamp subalgebra is the kernel of `h ↦ h^q - h`. -/
theorem ker_frobenius_sub_id (f : K[X]) :
    LinearMap.ker ((FiniteField.frobeniusAlgHom K (AdjoinRoot f)).toLinearMap - LinearMap.id) =
      Subalgebra.toSubmodule (berlekampSubalgebra f) := by
  ext x
  rw [LinearMap.mem_ker, Subalgebra.mem_toSubmodule, mem_berlekampSubalgebra, LinearMap.sub_apply,
    AlgHom.toLinearMap_apply, FiniteField.frobeniusAlgHom_apply, LinearMap.id_apply, sub_eq_zero]

omit [DecidableEq K] in
/-- **Structure of the Berlekamp subalgebra**: for every `f ∈ K[X]`, the class of `h ∈ K[X]`
lies in `B` if and only if `h` is congruent to a constant modulo every power `g^e` of an
irreducible polynomial that divides `f`. For squarefree `f` these are the irreducible factors
of `f`, and under the Chinese remainder isomorphism `K[X]/(f) ≅ ∏ᵢ K[X]/(fᵢ)` this says that `B`
corresponds to `𝔽_q × ⋯ × 𝔽_q`. For `f = 0` the condition says that `h` is constant. See von zur
Gathen–Gerhard, *Modern Computer Algebra*, §14.8, p. 401, for squarefree `f`. -/
theorem mk_mem_berlekampSubalgebra_iff (f h : K[X]) :
    AdjoinRoot.mk f h ∈ berlekampSubalgebra f ↔
      ∀ g : K[X], Irreducible g → ∀ e : ℕ, g ^ e ∣ f → ∃ c : K, g ^ e ∣ h - C c := by
  classical
  rw [mem_berlekampSubalgebra, ← map_pow, ← sub_eq_zero, ← map_sub, AdjoinRoot.mk_eq_zero,
    ← prod_sub_C_eq_pow_card_sub]
  constructor
  · intro hf g hg e hge
    rcases Nat.eq_zero_or_pos e with rfl | he
    · exact ⟨0, by simp⟩
    have hdvd : g ^ e ∣ ∏ c : K, (h - C c) := hge.trans hf
    obtain ⟨c0, -, hc0⟩ :=
      Prime.exists_mem_finset_dvd hg.prime ((dvd_pow_self g he.ne').trans hdvd)
    refine ⟨c0, ?_⟩
    rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ c0)] at hdvd
    refine IsCoprime.dvd_of_dvd_mul_right ?_ hdvd
    refine IsCoprime.pow_left (IsCoprime.prod_right fun c hc ↦ ?_)
    refine (EuclideanDomain.dvd_or_coprime g _ hg).resolve_left fun hgc ↦ ?_
    have hne : c ≠ c0 := (Finset.mem_erase.mp hc).1
    have h5 : g ∣ C (c0 - c) := by
      have := dvd_sub hgc hc0
      have e : h - C c - (h - C c0) = C (c0 - c) := by
        rw [C_sub]
        ring
      rwa [e] at this
    exact hg.not_isUnit (isUnit_of_dvd_unit h5
      (isUnit_C.mpr (IsUnit.mk0 _ (sub_ne_zero.mpr hne.symm))))
  · intro H
    by_cases hf0 : f = 0
    · subst hf0
      obtain ⟨c, hc⟩ := H X irreducible_X (h.natDegree + 1) (dvd_zero _)
      have hz : h - C c = 0 := by
        by_contra hne
        have h1 := natDegree_le_of_dvd hc hne
        rw [natDegree_X_pow, natDegree_sub_C] at h1
        omega
      rw [zero_dvd_iff, Finset.prod_eq_zero_iff]
      exact ⟨c, Finset.mem_univ _, hz⟩
    · have hassoc := UniqueFactorizationMonoid.prod_normalizedFactors hf0
      refine hassoc.dvd_iff_dvd_left.mp ?_
      rw [Finset.prod_multiset_count]
      refine Finset.prod_dvd_of_coprime ?_ ?_
      · intro g1 hg1 g2 hg2 hne
        have hi1 := irreducible_of_normalized_factor g1 (Multiset.mem_toFinset.mp hg1)
        refine IsCoprime.pow ((EuclideanDomain.dvd_or_coprime g1 g2 hi1).resolve_left
          fun hd ↦ hne ?_)
        exact eq_of_mem_normalizedFactors_of_dvd (Multiset.mem_toFinset.mp hg1)
          (Multiset.mem_toFinset.mp hg2) hd
      · intro g hg
        have hgm := Multiset.mem_toFinset.mp hg
        have hpow : g ^ (normalizedFactors f).count g ∣ f := by
          have h1 : Multiset.replicate ((normalizedFactors f).count g) g ≤ normalizedFactors f :=
            Multiset.le_count_iff_replicate_le.mp le_rfl
          have h2 := Multiset.prod_dvd_prod_of_le h1
          rw [Multiset.prod_replicate] at h2
          exact h2.trans hassoc.dvd
        obtain ⟨c, hc⟩ := H g (irreducible_of_normalized_factor g hgm) _ hpow
        exact hc.trans (Finset.dvd_prod_of_mem _ (Finset.mem_univ c))

/-- **Dimension of the Berlekamp subalgebra**: for monic squarefree `f`, `dim B` is the number
`r` of irreducible factors of `f`. See Lidl–Niederreiter, *Finite Fields*, pp. 149–150. -/
theorem finrank_berlekampSubalgebra {f : K[X]} (hf : f.Monic) (hsq : Squarefree f) :
    Module.finrank K (berlekampSubalgebra f) = (normalizedFactors f).card := by
  rw [← Subalgebra.finrank_toSubmodule, ← range_berlekampLinearMap hf hsq,
    LinearMap.finrank_range_of_inj (berlekampLinearMap_injective hf hsq),
    Module.finrank_fintype_fun_eq_card, Fintype.card_coe,
    Multiset.toFinset_card_of_nodup ((squarefree_iff_nodup_normalizedFactors hsq.ne_zero).mp hsq)]

/-- **Rank formula**: for monic squarefree `f` of degree `n`, the number of irreducible factors
of `f` is `n - rank(Q - I)`. See Lidl–Niederreiter, *Finite Fields*, pp. 149–150, and von zur
Gathen–Gerhard, *Modern Computer Algebra*, §14.8, p. 402. -/
theorem card_normalizedFactors_eq_sub_rank {f : K[X]} (hf : f.Monic) (hsq : Squarefree f) :
    (normalizedFactors f).card = f.natDegree - (berlekampMatrix f hf - 1).rank := by
  have := (AdjoinRoot.powerBasis' hf).finite
  set b := (AdjoinRoot.powerBasis' hf).basis
  set φ := (FiniteField.frobeniusAlgHom K (AdjoinRoot f)).toLinearMap - LinearMap.id
  have hQ : (berlekampMatrix f hf - 1).rank = Module.finrank K (LinearMap.range φ) := by
    rw [berlekampMatrix_def]
    exact rank_toMatrix_sub_one b _
  have hrn := LinearMap.finrank_range_add_finrank_ker φ
  rw [ker_frobenius_sub_id, Subalgebra.finrank_toSubmodule, finrank_berlekampSubalgebra hf hsq,
    (AdjoinRoot.powerBasis' hf).finrank, AdjoinRoot.powerBasis'_dim] at hrn
  rw [hQ]
  omega

/-- **Irreducibility test**: a monic squarefree `f` of degree `n ≥ 1` is irreducible if and only
if `rank(Q - I) = n - 1`. See von zur Gathen–Gerhard, *Modern Computer Algebra*, §14.8,
p. 402. -/
theorem irreducible_iff_rank_berlekampMatrix_sub_one {f : K[X]} (hf : f.Monic)
    (hsq : Squarefree f) (hn : 1 ≤ f.natDegree) :
    Irreducible f ↔ (berlekampMatrix f hf - 1).rank = f.natDegree - 1 := by
  have hcard := card_normalizedFactors_eq_sub_rank hf hsq
  have hle : (berlekampMatrix f hf - 1).rank ≤ f.natDegree :=
    (Matrix.rank_le_card_width _).trans_eq (Fintype.card_fin _)
  have hirr : Irreducible f ↔ (normalizedFactors f).card = 1 := by
    refine ⟨fun hi ↦ by rw [normalizedFactors_irreducible hi, Multiset.card_singleton], fun h1 ↦ ?_⟩
    obtain ⟨g, hg⟩ := Multiset.card_eq_one.mp h1
    have hgf := prod_normalizedFactors hsq.ne_zero
    rw [hg, Multiset.prod_singleton] at hgf
    have hmem : g ∈ normalizedFactors f := by
      rw [hg]
      exact Multiset.mem_singleton_self g
    exact hgf.irreducible (irreducible_of_normalized_factor g hmem)
  rw [hirr]
  omega

/-- **Separation of the factors**: let `f` be monic and squarefree, and `b` a basis of `B`.
For any two distinct irreducible factors `g₁ ≠ g₂` of `f` there is a basis element `b j` whose
representatives `h` are congruent to different constants modulo `g₁` and `g₂`. See Mignotte,
*Mathematics for Computer Algebra*, Theorem 6.2(ii)–(iii), p. 251. -/
theorem exists_basis_separates {f : K[X]} (hf : f.Monic) (hsq : Squarefree f) {ι : Type*}
    (b : Module.Basis ι K (berlekampSubalgebra f)) {g₁ g₂ : K[X]}
    (hg₁ : g₁ ∈ normalizedFactors f) (hg₂ : g₂ ∈ normalizedFactors f) (hne : g₁ ≠ g₂) :
    ∃ j : ι, ∀ h : K[X], AdjoinRoot.mk f h = (b j : AdjoinRoot f) →
      ∃ c₁ c₂ : K, c₁ ≠ c₂ ∧ g₁ ∣ h - C c₁ ∧ g₂ ∣ h - C c₂ := by
  set γ₁ : (normalizedFactors f).toFinset := ⟨g₁, Multiset.mem_toFinset.mpr hg₁⟩
  set γ₂ : (normalizedFactors f).toFinset := ⟨g₂, Multiset.mem_toFinset.mpr hg₂⟩
  have hγ : γ₂ ≠ γ₁ := fun h ↦ hne (congrArg Subtype.val h).symm
  have := Fact.mk (irreducible_of_normalized_factor g₁ hg₁)
  have := Fact.mk (irreducible_of_normalized_factor g₂ hg₂)
  choose d hd using fun j ↦ (mem_berlekampSubalgebra_iff_crtAlgHom hsq _).mp (b j).2
  by_contra! H
  -- the constants of every basis vector at `g₁` and `g₂` agree
  have hd₁₂ : ∀ j, d j γ₁ = d j γ₂ := fun j ↦ by
    obtain ⟨h, hh, hno⟩ := H j
    by_contra hdne
    refine hno _ _ hdne (dvd_sub_C_of_crtAlgHom_mk_eq (g := γ₁) ?_)
      (dvd_sub_C_of_crtAlgHom_mk_eq (g := γ₂) ?_) <;> rw [hh, hd]
  -- the component maps `B → K[X]/(gᵢ)` factor through the coordinates in the basis `b`
  have hL : ∀ γ : (normalizedFactors f).toFinset,
      (LinearMap.proj γ ∘ₗ (crtAlgHom f).toLinearMap ∘ₗ (berlekampSubalgebra f).val.toLinearMap :
        berlekampSubalgebra f →ₗ[K] AdjoinRoot (γ : K[X])) =
        Algebra.linearMap K _ ∘ₗ Finsupp.linearCombination K (fun j ↦ d j γ) ∘ₗ
          b.repr.toLinearMap := fun γ ↦ b.ext fun j ↦ by
    simp only [LinearMap.comp_apply, LinearMap.proj_apply, AlgHom.toLinearMap_apply,
      Subalgebra.coe_val, LinearEquiv.coe_coe, Module.Basis.repr_self,
      Finsupp.linearCombination_single, one_smul, Algebra.linearMap_apply]
    exact (hd j γ).symm
  -- the element of `B` that is `1` modulo `g₁` and `0` modulo `g₂`
  have hx : berlekampLinearMap hf hsq (Pi.single γ₁ 1) ∈ berlekampSubalgebra f := by
    rw [← Subalgebra.mem_toSubmodule, ← range_berlekampLinearMap hf hsq]
    exact LinearMap.mem_range_self _ _
  have e₁ := LinearMap.congr_fun (hL γ₁) ⟨_, hx⟩
  have e₂ := LinearMap.congr_fun (hL γ₂) ⟨_, hx⟩
  simp only [LinearMap.comp_apply, LinearMap.proj_apply, AlgHom.toLinearMap_apply,
    Subalgebra.coe_val, crtAlgHom_berlekampLinearMap, Pi.single_eq_same,
    Pi.single_eq_of_ne hγ, Algebra.linearMap_apply, LinearEquiv.coe_coe] at e₁ e₂
  have h₁ := (algebraMap K (AdjoinRoot g₁)).injective e₁
  have h₂ := (algebraMap K (AdjoinRoot g₂)).injective e₂
  simp only [hd₁₂] at h₁
  rw [← h₁] at h₂
  exact zero_ne_one h₂

end Polynomial

end POLY
