/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import Mathlib.LinearAlgebra.Dimension.Constructions
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
public import Mathlib.RingTheory.MvPolynomial.Homogeneous
public import Mathlib.RingTheory.Polynomial.UniqueFactorization
import Mathlib.Algebra.MvPolynomial.NoZeroDivisors
import Mathlib.Data.Nat.Choose.Cast
import TauCeti.RingTheory.MvPolynomial.Finrank
import TauCeti.RingTheory.MvPolynomial.Homogeneous

/-!
# The quotient by two plane curves without a common component

If `f, g ∈ F[x, y]` have no common factor of positive degree, then `F[x, y]/(f, g)` is
finite-dimensional, of dimension at most `deg f · deg g`. Likewise, if `f, g ∈ F[x₀, x₁, x₂]`
are forms of degrees `m` and `n` without a common factor of positive degree, then in every
affine chart `xᵢ = 1` the quotient `F[x₀, x₁, x₂]/(f, g, xᵢ - 1)` is finite-dimensional, of
dimension at most `m n`; the same holds for the chart `u = 1` of any linear form `u`. Over an
algebraically closed field this bounds the number of common
zeros, and it makes the intersection multiplicities finite.

The proof is the dimension count behind Bézout's theorem. Let `V_d` be the polynomials of
degree at most `d` (respectively the forms of degree `d`), a space of dimension
`(d + 2 choose 2)`. For `d ≥ m + n`, the multiples `a f + b g` with `a ∈ V_{d-m}` and
`b ∈ V_{d-n}` form a subspace of `V_d` of dimension at least
`dim V_{d-m} + dim V_{d-n} - dim V_{d-m-n}`, since by unique factorization the relations
`a f + b g = 0` are `a = c g`, `b = -c f` with `c ∈ V_{d-m-n}`. So the image of `V_d` in the
quotient has dimension at most `mn`. These images increase with `d` and exhaust the quotient
(in the projective case because `xᵢ ≡ 1` there), so the quotient has dimension at most `mn`.

TauCeti provides the dimensions of the spaces `V_d` (`TauCeti.finrank_restrictTotalDegree`,
`TauCeti.finrank_homogeneousSubmodule_eq_multichoose`) and the homogeneity of a factor of a
form (`MvPolynomial.IsHomogeneous.of_mul_left`).

## Main results

* `POLY.finrank_map_mkₐ_add_le`: the dimension count, for a multiplicative family of
  subspaces of an algebra.
* `POLY.finite_and_finrank_le_of_monotone`: a module exhausted by subspaces of bounded
  dimension is finite-dimensional.
* `POLY.MvPolynomial.finite_quotient_span_pair_and_finrank_le`: the affine bound.
* `POLY.MvPolynomial.finite_quotient_sup_span_sub_one_and_finrank_le`: the bound in an affine
  chart `u = 1` of the projective plane, for a linear form `u`.

## References

* W. Fulton, *Algebraic Curves*, §5.3, proof of Bézout's theorem, Step 1, pp. 57–58.
* D. Cox, J. Little and D. O'Shea, *Ideals, Varieties, and Algorithms*, §8.7, Theorem 7, p. 456.
-/

public section

open Module

namespace POLY

variable {F S : Type*} [Field F] [CommRing S] [Algebra F S]

/-- Index shifts for a multiplicative filtration. -/
theorem mul_mem_of_add_eq {V : ℕ → Submodule F S}
    (hV : ∀ {i j : ℕ} {a b : S}, a ∈ V i → b ∈ V j → a * b ∈ V (i + j)) {i j k : ℕ}
    (hk : i + j = k) {a b : S} (ha : a ∈ V i) (hb : b ∈ V j) : a * b ∈ V k :=
  hk ▸ hV ha hb

/-- **The dimension count for two coprime curves.** Let `V i` be finite-dimensional subspaces
of an `F`-algebra `S` with `V i * V j ⊆ V (i + j)`, let `f ∈ V m` and `g ∈ V n`, and let
`d ≥ m + n`. Suppose that the only relations `a f + b g = 0` with `a ∈ V (d - m)` and
`b ∈ V (d - n)` are the trivial ones `a = c g`, `b = -c f` with `c ∈ V (d - m - n)`. Then for
every ideal `J` containing `f` and `g`, the image of `V d` in `S / J` has dimension at most
`dim V d - dim V (d - m) - dim V (d - n) + dim V (d - m - n)`. -/
theorem finrank_map_mkₐ_add_le (V : ℕ → Submodule F S) [∀ i, FiniteDimensional F (V i)]
    (hV : ∀ {i j : ℕ} {a b : S}, a ∈ V i → b ∈ V j → a * b ∈ V (i + j)) {f g : S}
    {m n d : ℕ} (hfV : f ∈ V m) (hgV : g ∈ V n) (hd : m + n ≤ d)
    (hker : ∀ a ∈ V (d - m), ∀ b ∈ V (d - n), a * f + b * g = 0 →
      ∃ c ∈ V (d - m - n), a = c * g ∧ b = -(c * f))
    (J : Ideal S) (hfJ : f ∈ J) (hgJ : g ∈ J) :
    finrank F ((V d).map (Ideal.Quotient.mkₐ F J).toLinearMap) + finrank F (V (d - m)) +
        finrank F (V (d - n)) ≤ finrank F (V d) + finrank F (V (d - m - n)) := by
  let φ : (V (d - m) × V (d - n)) →ₗ[F] S :=
    ((LinearMap.mulRight F f).comp (V (d - m)).subtype).coprod
      ((LinearMap.mulRight F g).comp (V (d - n)).subtype)
  have hφ : ∀ x, φ x = (x.1 : S) * f + (x.2 : S) * g := fun x ↦ rfl
  let ψ : V (d - m - n) →ₗ[F] (V (d - m) × V (d - n)) :=
    LinearMap.prod
      (LinearMap.codRestrict (V (d - m)) ((LinearMap.mulRight F g).comp (V (d - m - n)).subtype)
        fun c ↦ mul_mem_of_add_eq hV (by omega) c.2 hgV)
      (LinearMap.codRestrict (V (d - n))
        (-(LinearMap.mulRight F f).comp (V (d - m - n)).subtype)
        fun c ↦ (V (d - n)).neg_mem (mul_mem_of_add_eq hV (by omega) c.2 hfV))
  have hkerψ : LinearMap.ker φ ≤ LinearMap.range ψ := by
    rintro ⟨a, b⟩ hab
    rw [LinearMap.mem_ker, hφ] at hab
    obtain ⟨c, hc, hca, hcb⟩ := hker a a.2 b b.2 hab
    exact ⟨⟨c, hc⟩, Prod.ext (Subtype.ext hca.symm) (Subtype.ext hcb.symm)⟩
  have hrange : LinearMap.range φ ≤ V d := by
    rintro _ ⟨x, rfl⟩
    rw [hφ]
    exact add_mem (mul_mem_of_add_eq hV (by omega) x.1.2 hfV)
      (mul_mem_of_add_eq hV (by omega) x.2.2 hgV)
  let μ : V d →ₗ[F] S ⧸ J := (Ideal.Quotient.mkₐ F J).toLinearMap ∘ₗ (V d).subtype
  have hμ : LinearMap.range μ = (V d).map (Ideal.Quotient.mkₐ F J).toLinearMap := by
    rw [LinearMap.range_comp, Submodule.range_subtype]
  have hkerμ : (LinearMap.range φ).comap (V d).subtype ≤ LinearMap.ker μ := by
    rintro x ⟨y, hy⟩
    rw [LinearMap.mem_ker]
    simp only [μ, LinearMap.coe_comp, Function.comp_apply, Submodule.coe_subtype,
      AlgHom.toLinearMap_apply, Ideal.Quotient.mkₐ_eq_mk, Ideal.Quotient.eq_zero_iff_mem]
    rw [← Submodule.coe_subtype, ← hy, hφ]
    exact J.add_mem (J.mul_mem_left _ hfJ) (J.mul_mem_left _ hgJ)
  have h₁ := LinearMap.finrank_range_add_finrank_ker φ
  have h₂ := LinearMap.finrank_range_add_finrank_ker μ
  have h₃ : finrank F (LinearMap.ker φ) ≤ finrank F (V (d - m - n)) :=
    (Submodule.finrank_mono hkerψ).trans (LinearMap.finrank_range_le ψ)
  have h₄ : finrank F (LinearMap.range φ) ≤ finrank F (LinearMap.ker μ) := by
    rw [← (Submodule.comapSubtypeEquivOfLe hrange).finrank_eq]
    exact Submodule.finrank_mono hkerμ
  rw [Module.finrank_prod] at h₁
  rw [hμ] at h₂
  omega

/-- **The exact dimension count for two coprime curves.** In the situation of
`POLY.finrank_map_mkₐ_add_le`, suppose moreover that `c ↦ c g` is injective on
`V (d - m - n)` and that the members of `J` in `V d` are the combinations `a f + b g` with
`a ∈ V (d - m)` and `b ∈ V (d - n)`. Then the image of `V d` in `S / J` has dimension exactly
`dim V d - dim V (d - m) - dim V (d - n) + dim V (d - m - n)`. -/
theorem finrank_map_mkₐ_add_eq (V : ℕ → Submodule F S) [∀ i, FiniteDimensional F (V i)]
    (hV : ∀ {i j : ℕ} {a b : S}, a ∈ V i → b ∈ V j → a * b ∈ V (i + j)) {f g : S}
    {m n d : ℕ} (hfV : f ∈ V m) (hgV : g ∈ V n) (hd : m + n ≤ d)
    (hker : ∀ a ∈ V (d - m), ∀ b ∈ V (d - n), a * f + b * g = 0 →
      ∃ c ∈ V (d - m - n), a = c * g ∧ b = -(c * f))
    (hinj : ∀ c ∈ V (d - m - n), c * g = 0 → c = 0) (J : Ideal S)
    (hJ : ∀ x ∈ V d, x ∈ J → ∃ a ∈ V (d - m), ∃ b ∈ V (d - n), x = a * f + b * g)
    (hfJ : f ∈ J) (hgJ : g ∈ J) :
    finrank F ((V d).map (Ideal.Quotient.mkₐ F J).toLinearMap) + finrank F (V (d - m)) +
        finrank F (V (d - n)) = finrank F (V d) + finrank F (V (d - m - n)) := by
  let φ : (V (d - m) × V (d - n)) →ₗ[F] S :=
    ((LinearMap.mulRight F f).comp (V (d - m)).subtype).coprod
      ((LinearMap.mulRight F g).comp (V (d - n)).subtype)
  have hφ : ∀ x, φ x = (x.1 : S) * f + (x.2 : S) * g := fun x ↦ rfl
  let ψ : V (d - m - n) →ₗ[F] (V (d - m) × V (d - n)) :=
    LinearMap.prod
      (LinearMap.codRestrict (V (d - m)) ((LinearMap.mulRight F g).comp (V (d - m - n)).subtype)
        fun c ↦ mul_mem_of_add_eq hV (by omega) c.2 hgV)
      (LinearMap.codRestrict (V (d - n))
        (-(LinearMap.mulRight F f).comp (V (d - m - n)).subtype)
        fun c ↦ (V (d - n)).neg_mem (mul_mem_of_add_eq hV (by omega) c.2 hfV))
  have hkerψ : LinearMap.ker φ = LinearMap.range ψ := by
    refine le_antisymm ?_ ?_
    · rintro ⟨a, b⟩ hab
      rw [LinearMap.mem_ker, hφ] at hab
      obtain ⟨c, hc, hca, hcb⟩ := hker a a.2 b b.2 hab
      exact ⟨⟨c, hc⟩, Prod.ext (Subtype.ext hca.symm) (Subtype.ext hcb.symm)⟩
    · rintro _ ⟨c, rfl⟩
      have h₁ : ((ψ c).1 : S) = c * g := rfl
      have h₂ : ((ψ c).2 : S) = -(c * f) := rfl
      rw [LinearMap.mem_ker, hφ, h₁, h₂]
      ring
  have hψinj : Function.Injective ψ := by
    rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
    intro c hc
    have := congrArg (fun x ↦ (x.1 : S)) hc
    exact Subtype.ext (hinj c c.2 this)
  have hrange : LinearMap.range φ ≤ V d := by
    rintro _ ⟨x, rfl⟩
    rw [hφ]
    exact add_mem (mul_mem_of_add_eq hV (by omega) x.1.2 hfV)
      (mul_mem_of_add_eq hV (by omega) x.2.2 hgV)
  let μ : V d →ₗ[F] S ⧸ J := (Ideal.Quotient.mkₐ F J).toLinearMap ∘ₗ (V d).subtype
  have hμ : LinearMap.range μ = (V d).map (Ideal.Quotient.mkₐ F J).toLinearMap := by
    rw [LinearMap.range_comp, Submodule.range_subtype]
  have hkerμ : LinearMap.ker μ = (LinearMap.range φ).comap (V d).subtype := by
    refine le_antisymm (fun x hx ↦ ?_) ?_
    · rw [LinearMap.mem_ker] at hx
      simp only [μ, LinearMap.coe_comp, Function.comp_apply, Submodule.coe_subtype,
        AlgHom.toLinearMap_apply, Ideal.Quotient.mkₐ_eq_mk, Ideal.Quotient.eq_zero_iff_mem] at hx
      obtain ⟨a, ha, b, hb, hab⟩ := hJ x x.2 hx
      exact ⟨(⟨a, ha⟩, ⟨b, hb⟩), hab.symm⟩
    · rintro x ⟨y, hy⟩
      rw [LinearMap.mem_ker]
      simp only [μ, LinearMap.coe_comp, Function.comp_apply, Submodule.coe_subtype,
        AlgHom.toLinearMap_apply, Ideal.Quotient.mkₐ_eq_mk, Ideal.Quotient.eq_zero_iff_mem]
      rw [← Submodule.coe_subtype, ← hy, hφ]
      exact J.add_mem (J.mul_mem_left _ hfJ) (J.mul_mem_left _ hgJ)
  have h₁ := LinearMap.finrank_range_add_finrank_ker φ
  have h₂ := LinearMap.finrank_range_add_finrank_ker μ
  rw [Module.finrank_prod, hkerψ, LinearMap.finrank_range_of_inj hψinj] at h₁
  rw [hμ, hkerμ, (Submodule.comapSubtypeEquivOfLe hrange).finrank_eq] at h₂
  omega

/-- A module exhausted by an increasing sequence of finite-dimensional subspaces whose
dimensions are eventually at most `B` is finite-dimensional, of dimension at most `B`. -/
theorem finite_and_finrank_le_of_monotone {M : Type*} [AddCommGroup M] [Module F M]
    (W : ℕ → Submodule F M) [∀ d, FiniteDimensional F (W d)] (hW : Monotone W)
    (hcover : ∀ x, ∃ d, x ∈ W d) {B d₁ : ℕ} (hB : ∀ d, d₁ ≤ d → finrank F (W d) ≤ B) :
    Module.Finite F M ∧ finrank F M ≤ B := by
  have hr : Module.rank F M ≤ B := rank_le fun s hs ↦ by
    choose e he using hcover
    set D := max d₁ (s.sup e)
    have hsD : Submodule.span F (s : Set M) ≤ W D :=
      Submodule.span_le.mpr fun x hx ↦
        hW ((Finset.le_sup (f := e) hx).trans (le_max_right _ _)) (he x)
    rw [← finrank_span_finset_eq_card hs]
    exact (Submodule.finrank_mono hsD).trans (hB D (le_max_left _ _))
  exact ⟨Module.rank_lt_aleph0_iff.mp (hr.trans_lt Cardinal.natCast_lt_aleph0),
    Module.finrank_le_of_rank_le hr⟩

/-- The count behind Bézout's bound: for `d ≥ m + n`,
`(d+2 choose 2) + (d-m-n+2 choose 2) = (d-m+2 choose 2) + (d-n+2 choose 2) + m n`. -/
theorem choose_two_add_choose_two {m n d : ℕ} (h : m + n ≤ d) :
    (d + 2).choose 2 + (d - m - n + 2).choose 2 =
      (d - m + 2).choose 2 + (d - n + 2).choose 2 + m * n := by
  obtain ⟨e, rfl⟩ := Nat.exists_eq_add_of_le h
  rw [show m + n + e - m - n = e by omega, show m + n + e - m = n + e by omega,
    show m + n + e - n = m + e by omega]
  apply Nat.cast_injective (R := ℚ)
  push_cast [Nat.cast_choose_two]
  ring

namespace MvPolynomial

open _root_.MvPolynomial

/-- A polynomial in finitely many variables with no factor of positive degree in common with a
nonzero polynomial is relatively prime to it. -/
theorem isRelPrime_of_forall_dvd {σ : Type*} {f g : MvPolynomial σ F} (hf : f ≠ 0)
    (hfg : ∀ h, h ∣ f → h ∣ g → h.totalDegree = 0) : IsRelPrime f g := by
  intro h hhf hhg
  have hc := totalDegree_eq_zero_iff_eq_C.mp (hfg h hhf hhg)
  rw [hc]
  refine (isUnit_iff_ne_zero.mpr fun h0 ↦ hf ?_).map C
  rwa [hc, h0, C_0, zero_dvd_iff] at hhf

/-- If `0` and `g` have no common factor of positive degree, then `g` is a unit. -/
theorem isUnit_of_forall_dvd_zero {σ : Type*} [Nonempty σ] {g : MvPolynomial σ F}
    (hfg : ∀ h, h ∣ 0 → h ∣ g → h.totalDegree = 0) : IsUnit g := by
  have hc := totalDegree_eq_zero_iff_eq_C.mp (hfg g (dvd_zero g) dvd_rfl)
  rw [hc]
  refine (isUnit_iff_ne_zero.mpr fun h0 ↦ ?_).map C
  obtain ⟨i⟩ := ‹Nonempty σ›
  have := hfg (X i) (dvd_zero _) (by rw [hc, h0, C_0]; exact dvd_zero _)
  rw [totalDegree_X] at this
  exact one_ne_zero this

/-- The relation lemma behind Bézout's bound: if `f, g` are relatively prime and nonzero, and
`a f + b g = 0`, then `a = c g` and `b = -c f`, and the degree of `c` is that of `a` minus that
of `g`. -/
theorem exists_eq_mul_of_mul_add_mul_eq_zero {σ : Type*} {f g a b : MvPolynomial σ F}
    (hfg : IsRelPrime f g) (hg : g ≠ 0) (h : a * f + b * g = 0) :
    ∃ c, a = c * g ∧ b = -(c * f) := by
  obtain ⟨c, hc⟩ := hfg.symm.dvd_of_dvd_mul_right (x := g) (y := a) (z := f)
    ⟨-b, by rw [← sub_eq_zero, mul_neg, sub_neg_eq_add, mul_comm g b, h]⟩
  refine ⟨c, by rw [hc, mul_comm], ?_⟩
  have : (b + c * f) * g = 0 := by rw [← h, hc]; ring
  rw [eq_neg_iff_add_eq_zero]
  exact (mul_eq_zero.mp this).resolve_right hg

/-- The quotient by an ideal containing a unit is the zero module. -/
theorem finite_and_finrank_le_of_isUnit_mem {σ : Type*} {J : Ideal (MvPolynomial σ F)}
    {u : MvPolynomial σ F} (hu : IsUnit u) (huJ : u ∈ J) (B : ℕ) :
    Module.Finite F (MvPolynomial σ F ⧸ J) ∧ finrank F (MvPolynomial σ F ⧸ J) ≤ B := by
  have : Subsingleton (MvPolynomial σ F ⧸ J) :=
    Ideal.Quotient.subsingleton_iff.mpr (J.eq_top_of_isUnit_mem huJ hu)
  exact ⟨inferInstance, by rw [Module.finrank_zero_of_subsingleton]; exact Nat.zero_le B⟩

/-- **Bézout's bound for affine plane curves.** If `f, g ∈ F[x, y]` have no common factor of
positive degree, then `F[x, y]/(f, g)` is finite-dimensional, of dimension at most
`deg f · deg g`. -/
theorem finite_quotient_span_pair_and_finrank_le {f g : MvPolynomial (Fin 2) F}
    (hfg : ∀ h, h ∣ f → h ∣ g → h.totalDegree = 0) :
    Module.Finite F (MvPolynomial (Fin 2) F ⧸ Ideal.span {f, g}) ∧
      finrank F (MvPolynomial (Fin 2) F ⧸ Ideal.span {f, g}) ≤ f.totalDegree * g.totalDegree := by
  by_cases hf : f = 0
  · subst hf
    exact finite_and_finrank_le_of_isUnit_mem (isUnit_of_forall_dvd_zero hfg)
      (Ideal.subset_span (by simp)) _
  by_cases hg : g = 0
  · subst hg
    exact finite_and_finrank_le_of_isUnit_mem
      (isUnit_of_forall_dvd_zero fun h h0 hf' ↦ hfg h hf' h0) (Ideal.subset_span (by simp)) _
  set J := Ideal.span {f, g}
  let V : ℕ → Submodule F (MvPolynomial (Fin 2) F) := fun a ↦ restrictTotalDegree (Fin 2) F a
  have hmem : ∀ {p : MvPolynomial (Fin 2) F} {a : ℕ}, p ∈ V a ↔ p.totalDegree ≤ a :=
    fun {p a} ↦ mem_restrictTotalDegree (Fin 2) a p
  have hV : ∀ {i j : ℕ} {a b : MvPolynomial (Fin 2) F}, a ∈ V i → b ∈ V j → a * b ∈ V (i + j) :=
    fun ha hb ↦ hmem.mpr ((totalDegree_mul _ _).trans (add_le_add (hmem.mp ha) (hmem.mp hb)))
  have hrel := isRelPrime_of_forall_dvd hf hfg
  refine finite_and_finrank_le_of_monotone (fun d ↦ (V d).map (Ideal.Quotient.mkₐ F J).toLinearMap)
    (fun a b hab ↦ Submodule.map_mono fun p hp ↦ hmem.mpr ((hmem.mp hp).trans hab))
    (fun x ↦ ?_) (d₁ := f.totalDegree + g.totalDegree) fun d hd ↦ ?_
  · obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective x
    exact ⟨p.totalDegree, p, hmem.mpr le_rfl, rfl⟩
  have key := finrank_map_mkₐ_add_le V hV (hmem.mpr le_rfl) (hmem.mpr le_rfl) hd
    (fun a ha b hb hab ↦ ?_) J (Ideal.subset_span (by simp)) (Ideal.subset_span (by simp))
  · simp only [V, TauCeti.finrank_restrictTotalDegree, Fintype.card_fin] at key ⊢
    have := choose_two_add_choose_two hd
    omega
  obtain ⟨c, rfl, rfl⟩ := exists_eq_mul_of_mul_add_mul_eq_zero hrel hg hab
  refine ⟨c, hmem.mpr ?_, rfl, rfl⟩
  by_cases hc : c = 0
  · simp [hc]
  have := hmem.mp ha
  rw [totalDegree_mul_of_isDomain hc hg] at this
  omega

/-- The forms of degree `a` in three variables form a space of dimension `(a + 2 choose 2)`. -/
theorem finrank_homogeneousSubmodule_fin_three (a : ℕ) :
    finrank F (homogeneousSubmodule (Fin 3) F a) = (a + 2).choose 2 := by
  rw [TauCeti.finrank_homogeneousSubmodule_eq_multichoose, Fintype.card_fin, Nat.multichoose_eq,
    show 3 + a - 1 = a + 2 by omega, Nat.choose_symm_add]

/-- In a quotient by an ideal containing `u - 1`, for a linear form `u`, the images of the
forms of degree `d` increase with `d`: multiplication by `u` is the identity there. -/
theorem monotone_map_homogeneousSubmodule {σ : Type*} {u : MvPolynomial σ F}
    (hu : u.IsHomogeneous 1) {J : Ideal (MvPolynomial σ F)} (huJ : u - 1 ∈ J) :
    Monotone fun d ↦ (homogeneousSubmodule σ F d).map (Ideal.Quotient.mkₐ F J).toLinearMap := by
  refine monotone_nat_of_le_succ fun d ↦ ?_
  rintro _ ⟨h, hh, rfl⟩
  refine ⟨u * h, by rw [add_comm]; exact hu.mul hh, ?_⟩
  simp only [AlgHom.toLinearMap_apply, Ideal.Quotient.mkₐ_eq_mk, Ideal.Quotient.eq]
  rw [show u * h - h = (u - 1) * h by ring]
  exact Ideal.mul_mem_right _ _ huJ

/-- In a quotient by an ideal containing `u - 1`, for a linear form `u`, the class of a
polynomial is the class of a form of degree its total degree. -/
theorem mk_mem_map_homogeneousSubmodule {σ : Type*} {u : MvPolynomial σ F}
    (hu : u.IsHomogeneous 1) {J : Ideal (MvPolynomial σ F)} (huJ : u - 1 ∈ J)
    (p : MvPolynomial σ F) :
    Ideal.Quotient.mk J p ∈
      (homogeneousSubmodule σ F p.totalDegree).map (Ideal.Quotient.mkₐ F J).toLinearMap := by
  have h := Submodule.sum_mem _ fun c (hc : c ∈ p.support) ↦
    monotone_map_homogeneousSubmodule hu huJ (le_totalDegree hc)
      (Submodule.mem_map_of_mem (isHomogeneous_monomial (p.coeff c) rfl))
  rwa [← map_sum, ← p.as_sum] at h

/-- The relations between two relatively prime forms: if `a f + b g = 0` with `a` a form of
degree `d - m`, then `a = c g` and `b = -c f` for a form `c` of degree `d - m - n`. -/
theorem exists_isHomogeneous_of_mul_add_mul_eq_zero {σ : Type*} {f g a b : MvPolynomial σ F}
    {m n d : ℕ} (hg : g.IsHomogeneous n) (hg0 : g ≠ 0) (hfg : IsRelPrime f g)
    (ha : a.IsHomogeneous (d - m)) (hab : a * f + b * g = 0) :
    ∃ c, c.IsHomogeneous (d - m - n) ∧ a = c * g ∧ b = -(c * f) := by
  obtain ⟨c, rfl, rfl⟩ := exists_eq_mul_of_mul_add_mul_eq_zero hfg hg0 hab
  refine ⟨c, ?_, rfl, rfl⟩
  by_cases hc : c = 0
  · simp [hc, isHomogeneous_zero]
  have hdeg := ha.totalDegree (mul_ne_zero hc hg0)
  rw [totalDegree_mul_of_isDomain hc hg0, hg.totalDegree hg0] at hdeg
  have := IsHomogeneous.of_mul_left ha hg0
  rwa [show c.totalDegree = d - m - n by omega] at this

/-- **Bézout's bound in an affine chart of the projective plane.** If the forms
`f, g ∈ F[x₀, x₁, x₂]` of degrees `m` and `n` have no common factor of positive degree, then for
every linear form `u` the quotient `F[x₀, x₁, x₂]/(f, g, u - 1)` of the chart `u = 1` is
finite-dimensional, of dimension at most `m n`. -/
theorem finite_quotient_sup_span_sub_one_and_finrank_le {f g : MvPolynomial (Fin 3) F}
    {m n : ℕ} (hf : f.IsHomogeneous m) (hg : g.IsHomogeneous n)
    (hfg : ∀ h, h ∣ f → h ∣ g → h.totalDegree = 0) {u : MvPolynomial (Fin 3) F}
    (hu : u.IsHomogeneous 1) :
    Module.Finite F (MvPolynomial (Fin 3) F ⧸ (Ideal.span {f, g} ⊔ Ideal.span {u - 1})) ∧
      finrank F (MvPolynomial (Fin 3) F ⧸ (Ideal.span {f, g} ⊔ Ideal.span {u - 1})) ≤
        m * n := by
  set J := Ideal.span {f, g} ⊔ Ideal.span {u - 1}
  have hfJ : f ∈ J := Ideal.mem_sup_left (Ideal.subset_span (by simp))
  have hgJ : g ∈ J := Ideal.mem_sup_left (Ideal.subset_span (by simp))
  by_cases hf0 : f = 0
  · subst hf0
    exact finite_and_finrank_le_of_isUnit_mem (isUnit_of_forall_dvd_zero hfg) hgJ _
  by_cases hg0 : g = 0
  · subst hg0
    exact finite_and_finrank_le_of_isUnit_mem
      (isUnit_of_forall_dvd_zero fun h h0 hf' ↦ hfg h hf' h0) hfJ _
  let V : ℕ → Submodule F (MvPolynomial (Fin 3) F) := fun a ↦ homogeneousSubmodule (Fin 3) F a
  have hV : ∀ {i j : ℕ} {a b : MvPolynomial (Fin 3) F}, a ∈ V i → b ∈ V j → a * b ∈ V (i + j) :=
    fun ha hb ↦ IsHomogeneous.mul ha hb
  have huJ : u - 1 ∈ J := Ideal.mem_sup_right (Ideal.subset_span rfl)
  refine finite_and_finrank_le_of_monotone _ (monotone_map_homogeneousSubmodule hu huJ)
    (fun x ↦ ?_) (d₁ := m + n) fun d hd ↦ ?_
  · obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective x
    exact ⟨p.totalDegree, mk_mem_map_homogeneousSubmodule hu huJ p⟩
  have key := finrank_map_mkₐ_add_le V hV hf hg hd (fun a ha b _ hab ↦
    exists_isHomogeneous_of_mul_add_mul_eq_zero hg hg0 (isRelPrime_of_forall_dvd hf0 hfg) ha
      hab) J hfJ hgJ
  simp only [V, finrank_homogeneousSubmodule_fin_three] at key
  have := choose_two_add_choose_two hd
  omega

/-- **Bézout's bound in a coordinate chart of the projective plane.** If the forms
`f, g ∈ F[x₀, x₁, x₂]` of degrees `m` and `n` have no common factor of positive degree, then for
every chart `xᵢ = 1` the quotient `F[x₀, x₁, x₂]/(f, g, xᵢ - 1)` is finite-dimensional, of
dimension at most `m n`. -/
theorem finite_quotient_sup_span_X_sub_one_and_finrank_le {f g : MvPolynomial (Fin 3) F}
    {m n : ℕ} (hf : f.IsHomogeneous m) (hg : g.IsHomogeneous n)
    (hfg : ∀ h, h ∣ f → h ∣ g → h.totalDegree = 0) (i : Fin 3) :
    Module.Finite F (MvPolynomial (Fin 3) F ⧸ (Ideal.span {f, g} ⊔ Ideal.span {X i - 1})) ∧
      finrank F (MvPolynomial (Fin 3) F ⧸ (Ideal.span {f, g} ⊔ Ideal.span {X i - 1})) ≤
        m * n :=
  finite_quotient_sup_span_sub_one_and_finrank_le hf hg hfg (isHomogeneous_X F i)

end MvPolynomial

end POLY
