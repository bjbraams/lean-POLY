/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import Mathlib.Analysis.Complex.Polynomial.Basic
public import Mathlib.Data.Nat.Prime.Factorial
public import Mathlib.FieldTheory.PrimitiveElement
public import Mathlib.RingTheory.Localization.Integral
public import Mathlib.NumberTheory.LegendreSymbol.Basic
public import Mathlib.NumberTheory.Real.Irrational
public import Mathlib.RingTheory.Polynomial.ScaleRoots
public import POLY.IntegerPolynomial.IntegerValued

/-!
# Prime divisors of the values of a polynomial (Schur)

A prime `p` is a **prime divisor** of a polynomial `f ∈ ℚ[X]` if `p ∣ f(n)` for some `n ∈ ℤ`
with `f(n)` a nonzero integer; for integer-valued `f` this is the usual notion. This file states
Schur's theorem and its companions (synopsis item 16.2):

* every nonconstant integer-valued polynomial has infinitely many prime divisors;
* nonconstant `f₁, …, fₖ ∈ ℤ[X]` have infinitely many common prime divisors;
* a nonzero `f ∈ ℤ[X]` with a rational root has all but finitely many primes as prime divisors;
* the converse fails: every prime is a prime divisor of `(X² - 2)(X² - 3)(X² - 6)`, which has no
  rational root.

## Main definitions

* `POLY.Polynomial.primeDivisors f`: the set of prime divisors of `f`.

## Main results

* `POLY.Polynomial.IsIntegerValued.infinite_primeDivisors`: Schur's theorem.
* `POLY.Polynomial.infinite_setOf_forall_mem_primeDivisors`: common prime divisors.
* `POLY.Polynomial.finite_setOf_not_mem_primeDivisors`: polynomials with a rational root.
* `POLY.Polynomial.mem_primeDivisors_schurExample`: every prime divides a value of
  `(X² - 2)(X² - 3)(X² - 6)`.

## References

* G. Pólya, G. Szegő, *Problems and Theorems in Analysis II*, Part VIII, Problems 101–102 and
  108, p. 131.
* V. V. Prasolov, *Polynomials*, Theorem 5.1.6, pp. 190–191.
-/

public section

open Polynomial

namespace POLY

namespace Polynomial

/-- The **prime divisors** of `f ∈ ℚ[X]`: the primes `p` dividing some nonzero integer value
`f(n)`, `n ∈ ℤ`. -/
def primeDivisors (f : ℚ[X]) : Set ℕ :=
  {p | p.Prime ∧ ∃ n z : ℤ, f.eval (n : ℚ) = z ∧ z ≠ 0 ∧ (p : ℤ) ∣ z}

/-- Membership in the set of prime divisors. -/
theorem mem_primeDivisors {f : ℚ[X]} {p : ℕ} :
    p ∈ primeDivisors f ↔ p.Prime ∧ ∃ n z : ℤ, f.eval (n : ℚ) = z ∧ z ≠ 0 ∧ (p : ℤ) ∣ z :=
  Iff.rfl

/-- For `f ∈ ℤ[X]`, a prime `p` is a prime divisor of `f` if and only if `p ∣ f(n)` for some
`n ∈ ℤ` with `f(n) ≠ 0`. -/
theorem mem_primeDivisors_map_iff {f : ℤ[X]} {p : ℕ} :
    p ∈ primeDivisors (f.map (Int.castRingHom ℚ)) ↔
      p.Prime ∧ ∃ n : ℤ, f.eval n ≠ 0 ∧ (p : ℤ) ∣ f.eval n := by
  rw [mem_primeDivisors]
  refine and_congr_right fun _ ↦ ⟨?_, ?_⟩
  · rintro ⟨n, z, hz, hz0, hp⟩
    refine ⟨n, ?_⟩
    have : f.eval n = z := by
      exact_mod_cast (by simpa [eval_map] using hz : ((f.eval n : ℤ) : ℚ) = z)
    exact this ▸ ⟨hz0, hp⟩
  · rintro ⟨n, hn, hp⟩
    exact ⟨n, f.eval n, by simp [eval_map], hn, hp⟩

/-- A nonzero integer polynomial vanishes at only finitely many integers. -/
theorem finite_setOf_eval_eq_zero {g : ℤ[X]} (hg : g ≠ 0) : {n : ℤ | g.eval n = 0}.Finite :=
  (g.roots.toFinset.finite_toSet).subset fun n hn ↦ by simpa [mem_roots hg] using hn

/-- A nonzero integer polynomial does not vanish at some integer `n ≡ a (mod q)`, `q ≠ 0`. -/
theorem exists_eval_ne_zero_of_modEq {g : ℤ[X]} (hg : g ≠ 0) (a q : ℤ) (hq : q ≠ 0) :
    ∃ n : ℤ, n ≡ a [ZMOD q] ∧ g.eval n ≠ 0 := by
  have hinf : (Set.range fun k : ℕ ↦ a + q * k).Infinite :=
    Set.infinite_range_of_injective fun k l hkl ↦ by
      simpa [hq] using hkl
  obtain ⟨n, ⟨k, rfl⟩, hn⟩ := (hinf.sdiff (finite_setOf_eval_eq_zero hg)).nonempty
  refine ⟨a + q * k, ?_, hn⟩
  exact (Int.modEq_iff_dvd.mpr ⟨-k, by ring⟩)

/-- A nonconstant integer polynomial has a prime divisor larger than any given bound. -/
theorem exists_prime_dvd_eval_gt {g : ℤ[X]} (hg : 0 < g.natDegree) (N : ℕ) :
    ∃ p : ℕ, N < p ∧ p.Prime ∧ ∃ n : ℤ, g.eval n ≠ 0 ∧ (p : ℤ) ∣ g.eval n := by
  have hg0 : g ≠ 0 := ne_zero_of_natDegree_gt hg
  set c := g.eval 0 with hc
  set M : ℤ := (N.factorial : ℤ) with hM
  have hM0 : M ≠ 0 := by simp [hM, Nat.factorial_ne_zero]
  rcases eq_or_ne c 0 with hc0 | hc0
  · -- `g(0) = 0`: a large prime `p` with `g(p) ≠ 0` divides `g(p)`.
    obtain ⟨B, hB⟩ := (finite_setOf_eval_eq_zero hg0).bddAbove
    obtain ⟨p, hpN, hp⟩ := Nat.exists_infinite_primes (N + B.toNat + 1)
    refine ⟨p, by omega, hp, p, fun h ↦ ?_, ?_⟩
    · have := hB h
      omega
    · have := sub_dvd_eval_sub (p : ℤ) 0 g
      rwa [sub_zero, ← hc, hc0, sub_zero] at this
  · -- `g(0) = c ≠ 0`: the values `g(c M t) = c (1 + M t w)` with `M = N!`.
    set G := g.comp (C (c * M) * X) with hG
    have hGdeg : G.natDegree = g.natDegree := by
      rw [hG, natDegree_comp, natDegree_C_mul_X _ (mul_ne_zero hc0 hM0), mul_one]
    have hfin : {t : ℤ | |G.eval t| ≤ |c|}.Finite := by
      refine (Set.Finite.biUnion (Finset.Icc (-|c|) |c|).finite_toSet
        fun k _ ↦ finite_setOf_eval_eq_zero (g := G - C k) ?_).subset ?_
      · intro h
        have := congrArg natDegree h
        rw [natDegree_sub_C, hGdeg, natDegree_zero] at this
        omega
      · intro t ht
        simp only [Set.mem_ofPred_eq, abs_le] at ht
        simp only [Set.mem_iUnion, Finset.coe_Icc, Set.mem_Icc, eval_sub, eval_C,
          Set.mem_ofPred_eq, sub_eq_zero]
        exact ⟨G.eval t, ht, rfl⟩
    obtain ⟨t, ht⟩ := hfin.infinite_compl.nonempty
    simp only [Set.mem_compl_iff, Set.mem_ofPred_eq, not_le] at ht
    obtain ⟨w, hw⟩ := sub_dvd_eval_sub (c * M * t) 0 g
    rw [sub_zero, ← hc] at hw
    have hGt : G.eval t = c * (1 + M * t * w) := by
      rw [hG, eval_comp]
      simp only [eval_mul, eval_C, eval_X]
      rw [eq_add_of_sub_eq hw]
      ring
    set u := 1 + M * t * w with hu
    have hu1 : u.natAbs ≠ 1 := by
      intro h
      rw [hGt, abs_mul, ← Int.natCast_natAbs u, h] at ht
      simp at ht
    obtain ⟨p, hp, hpu⟩ := Nat.exists_prime_and_dvd hu1
    refine ⟨p, ?_, hp, c * M * t, ?_, ?_⟩
    · by_contra hpN
      have hpM : (p : ℤ) ∣ M := by
        rw [hM]
        exact_mod_cast Nat.dvd_factorial hp.pos (not_lt.mp hpN)
      have h1 : (p : ℤ) ∣ 1 := by
        have := Int.natCast_dvd.mpr hpu
        rw [hu] at this
        have h2 : (p : ℤ) ∣ M * t * w := (hpM.mul_right t).mul_right w
        simpa using (Int.dvd_add_left h2).mp this
      exact hp.one_lt.ne' (by exact_mod_cast Int.eq_one_of_dvd_one (by positivity) h1)
    · intro h
      have : G.eval t = 0 := by rw [hG, eval_comp]; simpa [mul_assoc] using h
      rw [this] at ht
      simp at ht
      exact absurd ht (not_lt.mpr (abs_nonneg c))
    · have : g.eval (c * M * t) = G.eval t := by rw [hG, eval_comp]; simp [mul_assoc]
      rw [this, hGt]
      exact (Int.natCast_dvd.mpr hpu).mul_left c

/-- **Schur's theorem.** A nonconstant integer-valued polynomial has infinitely many prime
divisors. (Pólya–Szegő, Part VIII, Problem 108, p. 131; Prasolov, Theorem 5.1.6, p. 190, case
`n = 1`.) -/
theorem IsIntegerValued.infinite_primeDivisors {f : ℚ[X]} (hf : IsIntegerValued f)
    (hdeg : 0 < f.natDegree) : (primeDivisors f).Infinite := by
  obtain ⟨g, hg⟩ := hf.exists_map_eq_factorial_smul
  have hgdeg : g.natDegree = f.natDegree := by
    rw [← natDegree_map_eq_of_injective (RingHom.injective_int (Int.castRingHom ℚ)) g, hg,
      natDegree_smul _ (by exact_mod_cast Nat.factorial_ne_zero _)]
  refine Set.infinite_of_forall_exists_gt fun K ↦ ?_
  obtain ⟨p, hpN, hp, n, hn0, hpn⟩ := exists_prime_dvd_eval_gt (hgdeg ▸ hdeg) (K + f.natDegree)
  obtain ⟨z, hz⟩ := isIntegerValued_iff.mp hf n
  have hgn : g.eval n = f.natDegree.factorial * z := by
    have := congrArg (eval (n : ℚ)) hg
    rw [eval_map, eval₂_at_intCast, eval_smul, hz, smul_eq_mul, eq_intCast] at this
    exact_mod_cast this
  refine ⟨p, ⟨hp, n, z, hz, fun h ↦ hn0 (by rw [hgn, h, mul_zero]), ?_⟩, by omega⟩
  rw [hgn] at hpn
  refine ((Nat.prime_iff_prime_int.mp hp).dvd_or_dvd hpn).resolve_left fun h ↦ ?_
  have := (Nat.Prime.dvd_factorial hp).mp (by exact_mod_cast h)
  omega

/-- Clearing denominators: for `h ∈ ℚ[X]` there are a nonzero integer `D` and `A ∈ ℤ[X]` whose
image in `ℚ[X]` is `D h`. -/
theorem exists_map_eq_intCast_smul (h : ℚ[X]) :
    ∃ D : ℤ, D ≠ 0 ∧ ∃ A : ℤ[X], A.map (Int.castRingHom ℚ) = (D : ℚ) • h := by
  obtain ⟨b, hb, hA⟩ := IsLocalization.integerNormalization_spec (nonZeroDivisors ℤ) h
  exact ⟨b, nonZeroDivisors.ne_zero hb, _, by rw [← algebraMap_int_eq, hA, Int.cast_smul_eq_zsmul]⟩

/-- If a prime `p` divides some value `f(n)` of a nonzero `f ∈ ℤ[X]`, then `p` is a prime divisor
of `f`. -/
theorem mem_primeDivisors_of_dvd_eval {f : ℤ[X]} (hf : f ≠ 0) {p : ℕ} (hp : p.Prime) {n : ℤ}
    (hn : (p : ℤ) ∣ f.eval n) : p ∈ primeDivisors (f.map (Int.castRingHom ℚ)) := by
  rw [mem_primeDivisors_map_iff]
  obtain ⟨m, hm, hm0⟩ := exists_eval_ne_zero_of_modEq hf n p (by exact_mod_cast hp.ne_zero)
  refine ⟨hp, m, hm0, ?_⟩
  have h2 := (Int.ModEq.dvd hm.symm).trans (sub_dvd_eval_sub m n f)
  simpa using dvd_add h2 hn

/-- A root of `f ∈ ℤ[X]` modulo a prime `p` makes `p` a prime divisor of `f`. -/
theorem mem_primeDivisors_of_eval₂_eq_zero {f : ℤ[X]} (hf : f ≠ 0) {p : ℕ} [hp : Fact p.Prime]
    {u : ZMod p} (hu : f.eval₂ (Int.castRingHom (ZMod p)) u = 0) :
    p ∈ primeDivisors (f.map (Int.castRingHom ℚ)) := by
  refine mem_primeDivisors_of_dvd_eval hf hp.out (n := u.val) ?_
  rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
  have := eval₂_at_intCast (Int.castRingHom (ZMod p)) (u.val : ℤ) (p := f)
  rw [eq_intCast, Int.cast_id] at this
  rw [← this]
  simpa using hu

/-- For an element `θ` algebraic over `ℚ` there is a nonconstant `g ∈ ℤ[X]` such that every
`E ∈ ℤ[X]` vanishing at `θ` satisfies `N E = g H` for some nonzero integer `N` and `H ∈ ℤ[X]`. -/
theorem exists_dvd_of_aeval_eq_zero {K : Type*} [Field K] [Algebra ℚ K] {θ : K}
    (hθ : IsIntegral ℚ θ) : ∃ g : ℤ[X], 0 < g.natDegree ∧ ∀ E : ℤ[X], aeval θ E = 0 →
      ∃ N : ℤ, N ≠ 0 ∧ ∃ H : ℤ[X], C N * E = g * H := by
  obtain ⟨b, hb, g, hg⟩ := exists_map_eq_intCast_smul (minpoly ℚ θ)
  have hbq : (b : ℚ) ≠ 0 := by exact_mod_cast hb
  refine ⟨g, ?_, fun E hE ↦ ?_⟩
  · rw [← natDegree_map_eq_of_injective (RingHom.injective_int (Int.castRingHom ℚ)), hg,
      natDegree_smul _ hbq]
    exact minpoly.natDegree_pos hθ
  have hEθ : aeval θ (E.map (Int.castRingHom ℚ)) = 0 := by
    rw [← algebraMap_int_eq, aeval_map_algebraMap, hE]
  obtain ⟨Q, hQ⟩ := minpoly.dvd ℚ θ hEθ
  obtain ⟨c, hc, H, hH⟩ := exists_map_eq_intCast_smul ((b : ℚ)⁻¹ • Q)
  refine ⟨c, hc, H, Polynomial.map_injective _ (RingHom.injective_int (Int.castRingHom ℚ)) ?_⟩
  rw [Polynomial.map_mul, Polynomial.map_mul, hH, hg, map_C, hQ]
  have hbb : C (b : ℚ) * C ((b : ℚ)⁻¹) = 1 := by rw [← C_mul, mul_inv_cancel₀ hbq, C_1]
  simp only [smul_eq_C_mul, eq_intCast]
  linear_combination (-(C (c : ℚ) * minpoly ℚ θ * Q)) * hbb


/-- Let `g ∈ ℤ[X]` be attached to `θ` as in `exists_dvd_of_aeval_eq_zero`, and let `f ∈ ℤ[X]` be
nonzero with a root `h(θ)`, `h ∈ ℚ[X]`. Then every sufficiently large prime dividing a value of
`g` is a prime divisor of `f`. -/
theorem exists_forall_mem_primeDivisors_of_dvd_eval {K : Type*} [Field K] [Algebra ℚ K] {θ : K}
    {g : ℤ[X]} (hg : ∀ E : ℤ[X], aeval θ E = 0 → ∃ N : ℤ, N ≠ 0 ∧ ∃ H : ℤ[X], C N * E = g * H)
    {f : ℤ[X]} (hf : f ≠ 0) {h : ℚ[X]} (hroot : aeval (aeval θ h) f = 0) :
    ∃ B : ℕ, ∀ p : ℕ, p.Prime → B < p → ∀ n : ℤ, (p : ℤ) ∣ g.eval n →
      p ∈ primeDivisors (f.map (Int.castRingHom ℚ)) := by
  obtain ⟨D, hD, A, hA⟩ := exists_map_eq_intCast_smul h
  set E := (scaleRoots f D).comp A with hE
  have hAθ : aeval θ A = algebraMap ℤ K D * aeval θ h := by
    rw [← aeval_map_algebraMap ℚ θ A, algebraMap_int_eq, hA, map_smul, Algebra.smul_def,
      eq_ratCast, Rat.cast_intCast, eq_intCast]
  have hEθ : aeval θ E = 0 := by
    rw [hE, aeval_comp, hAθ, aeval_def, scaleRoots_eval₂_mul, ← aeval_def, hroot, mul_zero]
  obtain ⟨N, hN, H, hNH⟩ := hg E hEθ
  refine ⟨N.natAbs + D.natAbs, fun p hp hpB n hpn ↦ ?_⟩
  have : Fact p.Prime := ⟨hp⟩
  have hndvd : ∀ z : ℤ, z ≠ 0 → z.natAbs < p → ¬ (p : ℤ) ∣ z := fun z hz hzp hpz ↦ by
    have := Nat.le_of_dvd (Int.natAbs_pos.mpr hz) (Int.natAbs_dvd_natAbs.mpr hpz)
    simp only [Int.natAbs_natCast] at this
    omega
  have hpE : (p : ℤ) ∣ E.eval n := by
    have h1 := congrArg (eval n) hNH
    rw [eval_mul, eval_C, eval_mul] at h1
    have h2 : (p : ℤ) ∣ N * E.eval n := h1 ▸ hpn.mul_right _
    exact ((Nat.prime_iff_prime_int.mp hp).dvd_or_dvd h2).resolve_left
      (hndvd N hN (by omega))
  have hφD : Int.castRingHom (ZMod p) D ≠ 0 := by
    rw [eq_intCast, ne_eq, ZMod.intCast_zmod_eq_zero_iff_dvd]
    exact hndvd D hD (by omega)
  refine mem_primeDivisors_of_eval₂_eq_zero hf
    (u := (Int.castRingHom (ZMod p) D)⁻¹ * Int.castRingHom (ZMod p) (A.eval n)) ?_
  have h1 := scaleRoots_eval₂_mul (p := f) (Int.castRingHom (ZMod p))
    ((Int.castRingHom (ZMod p) D)⁻¹ * Int.castRingHom (ZMod p) (A.eval n)) D
  rw [← mul_assoc, mul_inv_cancel₀ hφD, one_mul, eq_intCast (Int.castRingHom (ZMod p)) (A.eval n),
    eval₂_at_intCast, Int.cast_id, ← eval_comp, ← hE, eq_intCast,
    (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mpr hpE] at h1
  exact (mul_eq_zero.mp h1.symm).resolve_left (pow_ne_zero _ hφD)

/-- **Common prime divisors.** Finitely many nonconstant polynomials `fᵢ ∈ ℤ[X]`, `i ∈ s`, have
infinitely many common prime divisors. (Prasolov, Theorem 5.1.6, pp. 190–191, where the
conclusion is printed with a union but the proof gives the intersection.) -/
theorem infinite_setOf_forall_mem_primeDivisors {ι : Type*} (s : Finset ι) (f : ι → ℤ[X])
    (hf : ∀ i ∈ s, 0 < (f i).natDegree) :
    {p : ℕ | p.Prime ∧ ∀ i ∈ s, p ∈ primeDivisors ((f i).map (Int.castRingHom ℚ))}.Infinite := by
  classical
  have hf0 : ∀ i ∈ s, f i ≠ 0 := fun i hi ↦ ne_zero_of_natDegree_gt (hf i hi)
  -- a complex root `α i` of each `f i`
  have hroot : ∀ i ∈ s, ∃ α : ℂ, aeval α (f i) = 0 := fun i hi ↦
    IsAlgClosed.exists_aeval_eq_zero ℂ (f i) (by
      rw [degree_eq_natDegree (hf0 i hi)]; exact_mod_cast (hf i hi).ne')
  choose! α hα using hroot
  -- the number field `K = ℚ(α i : i ∈ s)` and a primitive element `θ`
  set K := IntermediateField.adjoin ℚ ((s.image α : Finset ℂ) : Set ℂ) with hK
  have hint : ∀ i ∈ s, IsIntegral ℚ (α i) := fun i hi ↦
    (IsAlgebraic.isIntegral ⟨(f i).map (Int.castRingHom ℚ),
      (Polynomial.map_ne_zero_iff (RingHom.injective_int _)).mpr (hf0 i hi), by
        rw [← algebraMap_int_eq, aeval_map_algebraMap, hα i hi]⟩)
  have : FiniteDimensional ℚ K := IntermediateField.finiteDimensional_adjoin fun x hx ↦ by
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hx
    exact hint i hi
  set pb := Field.powerBasisOfFiniteOfSeparable ℚ K
  obtain ⟨g, hg, hgE⟩ := exists_dvd_of_aeval_eq_zero (Algebra.IsIntegral.isIntegral pb.gen)
  have key : ∀ i ∈ s, ∃ B : ℕ, ∀ p : ℕ, p.Prime → B < p → ∀ n : ℤ, (p : ℤ) ∣ g.eval n →
      p ∈ primeDivisors ((f i).map (Int.castRingHom ℚ)) := fun i hi ↦ by
    let a : K := ⟨α i, IntermediateField.subset_adjoin _ _
      (Finset.mem_coe.mpr (Finset.mem_image_of_mem α hi))⟩
    obtain ⟨h, hh⟩ := pb.exists_eq_aeval' a
    refine exists_forall_mem_primeDivisors_of_dvd_eval hgE (hf0 i hi) (h := h) ?_
    rw [← hh]
    apply Subtype.val_injective
    rw [IntermediateField.coe_zero, ← hα i hi]
    exact (aeval_algHom_apply (RingHom.toIntAlgHom (K.val : K →+* ℂ)) a (f i)).symm
  choose! B hB using key
  refine Set.infinite_of_forall_exists_gt fun m ↦ ?_
  obtain ⟨p, hpgt, hp, n, -, hpn⟩ := exists_prime_dvd_eval_gt hg (m + ∑ i ∈ s, B i)
  refine ⟨p, ⟨hp, fun i hi ↦ hB i hi p hp ?_ n hpn⟩, by omega⟩
  have := Finset.single_le_sum (fun j _ ↦ Nat.zero_le (B j)) hi
  omega

/-- If a nonzero `f ∈ ℤ[X]` has the rational root `r`, then every prime `p` not dividing the
denominator of `r` is a prime divisor of `f`. -/
theorem mem_primeDivisors_of_isRoot {f : ℤ[X]} (hf : f ≠ 0) {r : ℚ}
    (hr : (f.map (Int.castRingHom ℚ)).IsRoot r) {p : ℕ} (hp : p.Prime) (hpr : ¬ p ∣ r.den) :
    p ∈ primeDivisors (f.map (Int.castRingHom ℚ)) := by
  have := Fact.mk hp
  have h1 : (scaleRoots f r.den).eval r.num = 0 := by
    have := scaleRoots_eval₂_mul (p := f) (Int.castRingHom ℚ) r (r.den : ℤ)
    rw [IsRoot, eval_map] at hr
    rw [hr, mul_zero] at this
    have hnum : (Int.castRingHom ℚ) (r.den : ℤ) * r = (r.num : ℚ) := by
      simp [Rat.den_mul_eq_num]
    rw [hnum, eval₂_at_intCast, eq_intCast] at this
    exact_mod_cast this
  have hden : (Int.castRingHom (ZMod p)) r.den ≠ 0 := by
    simpa [ZMod.natCast_eq_zero_iff] using hpr
  set u : ZMod p := ((Int.castRingHom (ZMod p)) r.den)⁻¹ * (r.num : ZMod p) with hu
  have h2 : f.eval₂ (Int.castRingHom (ZMod p)) u = 0 := by
    have := scaleRoots_eval₂_mul (p := f) (Int.castRingHom (ZMod p)) u (r.den : ℤ)
    rw [hu, ← mul_assoc, mul_inv_cancel₀ hden, one_mul, eval₂_at_intCast, Int.cast_id, h1,
      map_zero] at this
    exact (mul_eq_zero.mp this.symm).resolve_left (pow_ne_zero _ hden)
  exact mem_primeDivisors_of_eval₂_eq_zero hf h2

/-- If a nonzero `f ∈ ℤ[X]` has a rational root, then all but finitely many primes are prime
divisors of `f`. -/
theorem finite_setOf_not_mem_primeDivisors {f : ℤ[X]} (hf : f ≠ 0) {r : ℚ}
    (hr : (f.map (Int.castRingHom ℚ)).IsRoot r) :
    {p : ℕ | p.Prime ∧ p ∉ primeDivisors (f.map (Int.castRingHom ℚ))}.Finite := by
  refine (Nat.divisors r.den).finite_toSet.subset fun p ⟨hp, hpf⟩ ↦ ?_
  simp only [Finset.mem_coe, Nat.mem_divisors]
  exact ⟨not_not.mp fun h ↦ hpf (mem_primeDivisors_of_isRoot hf hr hp h), r.den_ne_zero⟩

/-- The polynomial `(X² - 2)(X² - 3)(X² - 6) = X⁶ - 11X⁴ + 36X² - 36`. -/
noncomputable def schurExample : ℤ[X] := (X ^ 2 - 2) * (X ^ 2 - 3) * (X ^ 2 - 6)

/-- Unfolding `schurExample`. -/
theorem schurExample_def : schurExample = (X ^ 2 - 2) * (X ^ 2 - 3) * (X ^ 2 - 6) := by
  rw [schurExample]

/-- The polynomial `(X² - 2)(X² - 3)(X² - 6)` has no rational root. -/
theorem not_isRoot_schurExample (r : ℚ) : ¬ (schurExample.map (Int.castRingHom ℚ)).IsRoot r := by
  intro h
  simp only [schurExample, IsRoot, Polynomial.map_mul, Polynomial.map_sub, Polynomial.map_pow,
    map_X, Polynomial.map_ofNat, eval_mul, eval_sub, eval_pow, eval_X, eval_ofNat, mul_eq_zero,
    sub_eq_zero] at h
  have key : ∀ n : ℕ, (∀ k ≤ n, k * k ≠ n) → r ^ 2 ≠ n := fun n hn hr ↦ by
    obtain ⟨k, hk⟩ := Rat.isSquare_natCast_iff.mp ⟨r, by rw [← hr]; ring⟩
    exact hn k (by nlinarith) hk.symm
  rcases h with (h | h) | h
  · exact key 2 (by decide) (by exact_mod_cast h)
  · exact key 3 (by decide) (by exact_mod_cast h)
  · exact key 6 (by decide) (by exact_mod_cast h)

/-- Every prime is a prime divisor of `(X² - 2)(X² - 3)(X² - 6)`, although this polynomial has
no rational root. (Pólya–Szegő, Part VIII, Problems 101–102, p. 131.) -/
theorem mem_primeDivisors_schurExample {p : ℕ} (hp : p.Prime) :
    p ∈ primeDivisors (schurExample.map (Int.castRingHom ℚ)) := by
  have := Fact.mk hp
  rw [mem_primeDivisors_map_iff]
  refine ⟨hp, ?_⟩
  have hne : ∀ n : ℤ, schurExample.eval n ≠ 0 := fun n h ↦
    not_isRoot_schurExample n (by rw [IsRoot, eval_map, eval₂_at_intCast, Int.cast_id, h, map_zero])
  have heval : ∀ n : ℤ, schurExample.eval n = (n ^ 2 - 2) * (n ^ 2 - 3) * (n ^ 2 - 6) := by
    simp [schurExample]
  have key : ∀ a : ℤ, IsSquare (a : ZMod p) → ∃ n : ℤ, (p : ℤ) ∣ n ^ 2 - a := by
    rintro a ⟨x, hx⟩
    refine ⟨x.val, ?_⟩
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
    push_cast
    rw [ZMod.natCast_zmod_val, hx]
    ring
  by_cases h6 : (p : ℤ) ∣ 6
  · refine ⟨0, hne 0, ?_⟩
    rw [heval]
    exact Dvd.dvd.trans h6 ⟨-6, by norm_num⟩
  have hnz : ∀ a : ℤ, a ∣ 6 → ((a : ℤ) : ZMod p) ≠ 0 := fun a ha h ↦
    h6 (((ZMod.intCast_zmod_eq_zero_iff_dvd a p).mp h).trans ha)
  have hsq : IsSquare ((2 : ℤ) : ZMod p) ∨ IsSquare ((3 : ℤ) : ZMod p) ∨
      IsSquare ((6 : ℤ) : ZMod p) := by
    by_contra! h
    obtain ⟨h2, h3, h6'⟩ := h
    rw [← legendreSym.eq_neg_one_iff] at h2 h3
    have : legendreSym p 6 = 1 := by
      rw [show (6 : ℤ) = 2 * 3 by norm_num, legendreSym.mul, h2, h3]
      norm_num
    exact h6' ((legendreSym.eq_one_iff p (hnz 6 dvd_rfl)).mp this)
  rcases hsq with h | h | h
  · obtain ⟨n, hn⟩ := key 2 h
    exact ⟨n, hne n, by rw [heval]; exact (hn.mul_right _).mul_right _⟩
  · obtain ⟨n, hn⟩ := key 3 h
    exact ⟨n, hne n, by rw [heval]; exact (hn.mul_left _).mul_right _⟩
  · obtain ⟨n, hn⟩ := key 6 h
    exact ⟨n, hne n, by rw [heval]; exact hn.mul_left _⟩

end Polynomial

end POLY
