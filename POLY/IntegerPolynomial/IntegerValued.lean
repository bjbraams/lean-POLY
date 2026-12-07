/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import Mathlib.Algebra.Group.ForwardDiff
public import Mathlib.FieldTheory.RatFunc.AsPolynomial
public import Mathlib.Analysis.Polynomial.Basic
public import Mathlib.RingTheory.Polynomial.Content
public import TauCeti.RingTheory.Binomial
public import TauCeti.RingTheory.Polynomial.Binomial.Basis

/-!
# Integer-valued polynomials (Pólya)

A polynomial `f ∈ ℚ[X]` is **integer-valued** if `f(n) ∈ ℤ` for every `n ∈ ℤ`. Each binomial
polynomial `(X choose k) = X (X - 1) ⋯ (X - k + 1) / k!` (Mathlib's `Ring.choose X k`) is
integer-valued. This file states Pólya's description of integer-valued polynomials (synopsis
item 16.1): for `f` of degree `m`, the following are equivalent:

1. `f` is integer-valued;
2. `f(n) ∈ ℤ` for `m + 1` consecutive integers `n`;
3. `f = ∑_{k ≤ m} cₖ (X choose k)` with `cₖ ∈ ℤ`.

The coefficients are `cₖ = (Δᵏ f)(0)`, where `Δ` is the forward difference (Mathlib's
`fwdDiff 1`). The integer-valued polynomials form a subring whose additive group is TauCeti's
integral span `TauCeti.ringChooseSpan X` of the binomial polynomials, hence a free `ℤ`-module
with basis `(X choose k)`. Moreover `m! f ∈ ℤ[X]`, a rational function with integer values at
all integers is an integer-valued polynomial, the fixed divisor `gcd_{n ∈ ℤ} f(n)` equals
`gcd(c₀, …, cₘ)`, and the fixed divisor of a primitive `f ∈ ℤ[X]` of degree `m` divides `m!`.

The fixed divisor is expressed through its common divisors: an integer `d` divides every value
`f(n)` if and only if it divides every `cₖ`. A rational function `φ` is evaluated by
`RatFunc.eval`, which gives `0` at the poles of `φ`; this does not weaken the statement.

## Main definitions

* `POLY.Polynomial.IsIntegerValued f`: `f(n) ∈ ℤ` for all `n ∈ ℤ`.
* `POLY.Polynomial.integerValuedSubring`: the subring of integer-valued polynomials.

## Main results

* `POLY.Polynomial.isIntegerValued_ringChoose_X`: `(X choose k)` is integer-valued.
* `POLY.Polynomial.isIntegerValued_tfae`: Pólya's equivalence (1) ⇔ (2) ⇔ (3).
* `POLY.Polynomial.eq_sum_fwdDiff_iterate_mul_ringChoose`: `f = ∑ (Δᵏ f)(0) (X choose k)`.
* `POLY.Polynomial.toAddSubgroup_integerValuedSubring`: the integer-valued polynomials are the
  integral span of the binomial polynomials.
* `POLY.Polynomial.exists_basis_integerValuedSubring`: they form a free `ℤ`-module with basis
  `(X choose k)`.
* `POLY.Polynomial.IsIntegerValued.exists_map_eq_factorial_smul`: `m! f ∈ ℤ[X]`.
* `POLY.Polynomial.exists_eq_of_ratFunc_eval_mem`: integer-valued rational functions.
* `POLY.Polynomial.dvd_values_iff_dvd_coeffs`: the fixed divisor is `gcd(c₀, …, cₘ)`.
* `POLY.Polynomial.IsPrimitive.dvd_factorial_of_forall_dvd_eval`: the fixed divisor of a
  primitive integer polynomial divides `m!`.

The proofs use TauCeti's binomial-polynomial library (`TauCeti.ringChooseSpan`,
`TauCeti.ringChooseSpanBasisX`, `TauCeti.factorial_smul_ringChoose_X_eq_descPochhammer`) and
Mathlib's Newton formulae for forward differences (`shift_eq_sum_fwdDiff_iter`,
`fwdDiff_iter_eq_sum_shift`).

## References

* G. Pólya, G. Szegő, *Problems and Theorems in Analysis II*, Part VIII, Problems 84–87, p. 129.
* V. V. Prasolov, *Polynomials*, Theorem 3.2.1, p. 85, and Theorem 3.2.2, p. 86.
-/

public section

open Polynomial

namespace POLY

namespace Polynomial

attribute [local instance] TauCeti.moduleNNRat

/-- A polynomial `f ∈ ℚ[X]` is **integer-valued** if `f(n)` is an integer for every
integer `n`. -/
def IsIntegerValued (f : ℚ[X]) : Prop :=
  ∀ n : ℤ, ∃ m : ℤ, f.eval (n : ℚ) = m

/-- Unfolding `IsIntegerValued`. -/
theorem isIntegerValued_iff {f : ℚ[X]} :
    IsIntegerValued f ↔ ∀ n : ℤ, ∃ m : ℤ, f.eval (n : ℚ) = m :=
  Iff.rfl

/-- The **subring of integer-valued polynomials** in `ℚ[X]`. -/
def integerValuedSubring : Subring ℚ[X] where
  carrier := {f | IsIntegerValued f}
  mul_mem' {f g} hf hg n := by
    obtain ⟨a, ha⟩ := hf n
    obtain ⟨b, hb⟩ := hg n
    exact ⟨a * b, by simp [ha, hb]⟩
  one_mem' n := ⟨1, by simp⟩
  add_mem' {f g} hf hg n := by
    obtain ⟨a, ha⟩ := hf n
    obtain ⟨b, hb⟩ := hg n
    exact ⟨a + b, by simp [ha, hb]⟩
  zero_mem' n := ⟨0, by simp⟩
  neg_mem' {f} hf n := by
    obtain ⟨a, ha⟩ := hf n
    exact ⟨-a, by simp [ha]⟩

/-- Membership in the subring of integer-valued polynomials. -/
@[simp]
theorem mem_integerValuedSubring {f : ℚ[X]} : f ∈ integerValuedSubring ↔ IsIntegerValued f :=
  Iff.rfl

/-- Polynomials with integer coefficients are integer-valued. -/
theorem isIntegerValued_map_intCast (g : ℤ[X]) : IsIntegerValued (g.map (Int.castRingHom ℚ)) :=
  fun n ↦ ⟨g.eval n, by simp [eval_map]⟩

/-- The value of the binomial polynomial `(X choose k)` at `x` is `Ring.choose x k`. -/
theorem eval_ringChoose_X (x : ℚ) (k : ℕ) :
    (Ring.choose (X : ℚ[X]) k).eval x = Ring.choose x k := by
  simpa using Ring.map_choose (evalRingHom x) (X : ℚ[X]) k

/-- Each binomial polynomial `(X choose k) = X (X - 1) ⋯ (X - k + 1) / k!` is integer-valued.
(Pólya–Szegő, Part VIII, Problem 84, p. 129.) -/
theorem isIntegerValued_ringChoose_X (k : ℕ) : IsIntegerValued (Ring.choose (X : ℚ[X]) k) := by
  intro n
  exact ⟨Ring.choose n k, by
    rw [eval_ringChoose_X]; exact (Ring.map_choose (Int.castRingHom ℚ) n k).symm⟩

/-- The iterated forward differences at `0` of a function `ℚ → ℚ` depend only on its values at
the natural numbers. -/
theorem fwdDiff_iterate_comp_natCast (g : ℚ → ℚ) (k : ℕ) :
    (fwdDiff 1)^[k] g 0 = (fwdDiff 1)^[k] (fun n : ℕ ↦ g n) 0 := by
  simp [fwdDiff_iter_eq_sum_shift]

/-- The iterated forward differences at `0` of the binomial polynomial `(X choose j)`:
`(Δᵏ (X choose j))(0) = δ_{kj}`. -/
theorem fwdDiff_iterate_eval_ringChoose_X (j k : ℕ) :
    (fwdDiff 1)^[k] (fun x : ℚ ↦ (Ring.choose (X : ℚ[X]) j).eval x) 0 =
      if k = j then 1 else 0 := by
  rw [fwdDiff_iterate_comp_natCast]
  simp_rw [eval_ringChoose_X, Ring.choose_natCast]
  exact fwdDiff_iter_choose_zero j k

/-- **Newton's forward-difference expansion.** Every `f ∈ ℚ[X]` of degree `m` is
`f = ∑_{k ≤ m} (Δᵏ f)(0) (X choose k)`, where `Δ` is the forward difference
`(Δ f)(x) = f(x + 1) - f(x)`. (Pólya–Szegő, Part VIII, Problem 85, p. 129.) -/
theorem eq_sum_fwdDiff_iterate_mul_ringChoose (f : ℚ[X]) :
    f = ∑ k ∈ Finset.range (f.natDegree + 1),
      C ((fwdDiff 1)^[k] (fun x : ℚ ↦ f.eval x) 0) * Ring.choose (X : ℚ[X]) k := by
  have hDz : ∀ k, f.natDegree < k → (fwdDiff 1)^[k] (fun x : ℚ ↦ f.eval x) 0 = 0 :=
    fun k hk ↦ by simp [Polynomial.fwdDiff_iter_eq_zero_of_degree_lt hk]
  refine Polynomial.eq_of_infinite_eval_eq _ _ (Set.infinite_of_injective_forall_mem
    Nat.cast_injective (fun n : ℕ ↦ ?_))
  have h1 := shift_eq_sum_fwdDiff_iter (1 : ℚ) (fun x : ℚ ↦ f.eval x) n 0
  simp only [zero_add, nsmul_eq_mul, mul_one] at h1
  simp only [Set.mem_ofPred_eq, h1, eval_finsetSum, eval_mul, eval_C, eval_ringChoose_X,
    Ring.choose_natCast]
  have hsub : ∀ m, m ≤ n + f.natDegree →
      Finset.range (m + 1) ⊆ Finset.range (n + f.natDegree + 1) := fun m hm ↦ by
    intro x; simp only [Finset.mem_range]; omega
  rw [Finset.sum_subset (hsub n (by omega)), Finset.sum_subset (hsub f.natDegree (by omega))]
  · exact Finset.sum_congr rfl fun k _ ↦ mul_comm _ _
  · intro k _ hk
    simp only [Finset.mem_range, not_lt] at hk
    simp [-Function.iterate_succ, hDz k (by omega)]
  · intro k _ hk
    simp only [Finset.mem_range, not_lt] at hk
    simp [Nat.choose_eq_zero_of_lt (by omega : n < k)]

/-- If `f(a + j) ∈ ℤ` for `0 ≤ j ≤ deg f`, then every iterated forward difference `(Δᵏ f)(a)` is
an integer. -/
theorem fwdDiff_iterate_mem_range_of_consecutive {f : ℚ[X]} {a : ℤ}
    (h : ∀ j ≤ f.natDegree, ∃ m : ℤ, f.eval ((a + j : ℤ) : ℚ) = m) (k : ℕ) :
    (fwdDiff 1)^[k] (fun x : ℚ ↦ f.eval x) a ∈ (Int.castRingHom ℚ).range := by
  rcases le_or_gt k f.natDegree with hk | hk
  · rw [fwdDiff_iter_eq_sum_shift]
    refine Subring.sum_mem _ fun j hj ↦ Subring.zsmul_mem _ ?_ _
    obtain ⟨m, hm⟩ := h j (by simp only [Finset.mem_range] at hj; omega)
    exact ⟨m, by simpa using hm.symm⟩
  · rw [Polynomial.fwdDiff_iter_eq_zero_of_degree_lt hk]
    exact Subring.zero_mem _

/-- If `f(a + j) ∈ ℤ` for `0 ≤ j ≤ deg f`, then `f(a + n) ∈ ℤ` for every `n ∈ ℕ`. -/
theorem eval_add_natCast_mem_range_of_consecutive {f : ℚ[X]} {a : ℤ}
    (h : ∀ j ≤ f.natDegree, ∃ m : ℤ, f.eval ((a + j : ℤ) : ℚ) = m) (n : ℕ) :
    f.eval ((a : ℚ) + n) ∈ (Int.castRingHom ℚ).range := by
  have h1 := shift_eq_sum_fwdDiff_iter (1 : ℚ) (fun x : ℚ ↦ f.eval x) n a
  simp only [nsmul_eq_mul, mul_one] at h1
  rw [h1]
  exact Subring.sum_mem _ fun k _ ↦
    nsmul_mem (fwdDiff_iterate_mem_range_of_consecutive h k) _

/-- A polynomial taking integer values at `deg f + 1` consecutive integers is integer-valued.
(Pólya–Szegő, Part VIII, Problem 85, p. 129.) -/
theorem isIntegerValued_of_consecutive {f : ℚ[X]} {a : ℤ}
    (h : ∀ j ≤ f.natDegree, ∃ m : ℤ, f.eval ((a + j : ℤ) : ℚ) = m) : IsIntegerValued f := by
  intro z
  rcases le_or_gt a z with hz | hz
  · obtain ⟨m, hm⟩ := eval_add_natCast_mem_range_of_consecutive h (z - a).toNat
    have hc : (((z - a).toNat : ℕ) : ℚ) = ((z - a : ℤ) : ℚ) := by
      exact_mod_cast Int.toNat_of_nonneg (sub_nonneg.mpr hz)
    rw [hc] at hm
    push_cast at hm
    exact ⟨m, by simpa using hm.symm⟩
  · set g := f.comp (-X) with hg
    have hdeg : g.natDegree = f.natDegree := by simp [hg, natDegree_comp]
    have h' : ∀ j ≤ g.natDegree, ∃ m : ℤ, g.eval ((-(a + f.natDegree) + j : ℤ) : ℚ) = m := by
      intro j hj
      obtain ⟨m, hm⟩ := h (f.natDegree - j) (by omega)
      refine ⟨m, ?_⟩
      rw [← hm, hg, eval_comp]
      push_cast [Nat.cast_sub (hdeg ▸ hj : j ≤ f.natDegree)]
      simp only [eval_neg, eval_X]
      ring_nf
    obtain ⟨m, hm⟩ := eval_add_natCast_mem_range_of_consecutive h' (a + f.natDegree - z).toNat
    have hc : (((a + f.natDegree - z).toNat : ℕ) : ℚ) = ((a + f.natDegree - z : ℤ) : ℚ) := by
      exact_mod_cast Int.toNat_of_nonneg (by omega)
    rw [hc, hg, eval_comp] at hm
    simp only [eq_intCast, eval_neg, eval_X] at hm
    push_cast at hm
    exact ⟨m, by rw [hm]; congr 1; ring⟩

/-- The coefficients of an integer-valued polynomial in the binomial basis are the integers
`(Δᵏ f)(0)`. (Pólya–Szegő, Part VIII, Problem 85, p. 129.) -/
theorem IsIntegerValued.exists_fwdDiff_iterate_eq {f : ℚ[X]} (hf : IsIntegerValued f) (k : ℕ) :
    ∃ c : ℤ, (fwdDiff 1)^[k] (fun x : ℚ ↦ f.eval x) 0 = c := by
  obtain ⟨c, hc⟩ := fwdDiff_iterate_mem_range_of_consecutive (a := 0) (fun j _ ↦ hf _) k
  exact ⟨c, by simpa using hc.symm⟩

/-- An integral combination of binomial polynomials is integer-valued. -/
theorem isIntegerValued_sum_zsmul_ringChoose (c : ℕ → ℤ) (s : Finset ℕ) :
    IsIntegerValued (∑ k ∈ s, c k • Ring.choose (X : ℚ[X]) k) :=
  mem_integerValuedSubring.mp
    (Subring.sum_mem _ fun k _ ↦ zsmul_mem (isIntegerValued_ringChoose_X k) _)

/-- An integer-valued polynomial is the integral combination
`f = ∑_{k ≤ deg f} cₖ (X choose k)` with `cₖ = (Δᵏ f)(0)`. -/
theorem IsIntegerValued.exists_eq_sum_zsmul {f : ℚ[X]} (hf : IsIntegerValued f) :
    ∃ c : ℕ → ℤ, (∀ k, (fwdDiff 1)^[k] (fun x : ℚ ↦ f.eval x) 0 = c k) ∧
      f = ∑ k ∈ Finset.range (f.natDegree + 1), c k • Ring.choose (X : ℚ[X]) k := by
  choose c hc using hf.exists_fwdDiff_iterate_eq
  refine ⟨c, hc, ?_⟩
  conv_lhs => rw [eq_sum_fwdDiff_iterate_mul_ringChoose f]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [hc, ← Int.cast_smul_eq_zsmul ℚ, smul_eq_C_mul]

/-- **Pólya's theorem on integer-valued polynomials.** For `f ∈ ℚ[X]` of degree `m`, the
following are equivalent: `f` is integer-valued; `f` takes integer values at the `m + 1`
consecutive integers `a, a + 1, …, a + m` for some `a ∈ ℤ`; `f = ∑_{k ≤ m} cₖ (X choose k)` with
`cₖ ∈ ℤ`. (Pólya–Szegő, Part VIII, Problems 85–87, p. 129; Prasolov, Theorem 3.2.1, p. 85.) -/
theorem isIntegerValued_tfae (f : ℚ[X]) :
    List.TFAE
      [IsIntegerValued f,
        ∃ a : ℤ, ∀ j ≤ f.natDegree, ∃ m : ℤ, f.eval ((a + j : ℤ) : ℚ) = m,
        ∃ c : ℕ → ℤ, f = ∑ k ∈ Finset.range (f.natDegree + 1), c k • Ring.choose (X : ℚ[X]) k] := by
  tfae_have 1 → 2 := fun hf ↦ ⟨0, fun _ _ ↦ hf _⟩
  tfae_have 2 → 1 := fun ⟨_, ha⟩ ↦ isIntegerValued_of_consecutive ha
  tfae_have 1 → 3 := fun hf ↦
    let ⟨c, _, hc⟩ := hf.exists_eq_sum_zsmul
    ⟨c, hc⟩
  tfae_have 3 → 1 := fun ⟨c, hc⟩ ↦ by
    rw [hc]
    exact isIntegerValued_sum_zsmul_ringChoose c _
  tfae_finish

/-- The additive group of integer-valued polynomials is the integral span of the binomial
polynomials `(X choose k)`, `k ∈ ℕ` (TauCeti's `ringChooseSpan X`). (Pólya–Szegő, Part VIII,
Problem 85, p. 129.) -/
theorem toAddSubgroup_integerValuedSubring :
    integerValuedSubring.toAddSubgroup = TauCeti.ringChooseSpan (X : ℚ[X]) := by
  refine le_antisymm (fun f hf ↦ ?_) (TauCeti.ringChooseSpan_le_iff.mpr
    fun k ↦ isIntegerValued_ringChoose_X k)
  obtain ⟨c, -, hc⟩ := IsIntegerValued.exists_eq_sum_zsmul hf
  rw [hc]
  exact AddSubgroup.sum_mem _ fun k _ ↦
    AddSubgroup.zsmul_mem _ (TauCeti.ringChoose_mem_ringChooseSpan _ k) _

/-- The integer-valued polynomials form a free `ℤ`-module with basis `(X choose k)`, `k ∈ ℕ`.
This follows from `toAddSubgroup_integerValuedSubring` and TauCeti's integral basis
`TauCeti.ringChooseSpanBasisX`. (Pólya–Szegő, Part VIII, Problem 85, p. 129.) -/
theorem exists_basis_integerValuedSubring :
    ∃ b : Module.Basis ℕ ℤ integerValuedSubring,
      ∀ k, (b k : ℚ[X]) = Ring.choose (X : ℚ[X]) k := by
  have hmem : ∀ x, x ∈ TauCeti.ringChooseSpan (X : ℚ[X]) ↔ x ∈ integerValuedSubring :=
    fun x ↦ by rw [← toAddSubgroup_integerValuedSubring]; rfl
  let e : (TauCeti.ringChooseSpan (X : ℚ[X])).toIntSubmodule ≃ₗ[ℤ] integerValuedSubring :=
    AddEquiv.toIntLinearEquiv
      { toFun := fun x ↦ ⟨x.1, (hmem _).mp x.2⟩
        invFun := fun x ↦ ⟨x.1, (hmem _).mpr x.2⟩
        left_inv := fun _ ↦ rfl
        right_inv := fun _ ↦ rfl
        map_add' := fun _ _ ↦ rfl }
  exact ⟨(TauCeti.ringChooseSpanBasisX ℚ).map e, fun k ↦
    TauCeti.coe_ringChooseSpanBasisX_apply ℚ k⟩

/-- Clearing denominators in the binomial basis: for `c : ℕ → ℤ`, the polynomial
`m! ∑_{k ≤ m} cₖ (X choose k)` is the image of the integer polynomial
`∑_{k ≤ m} cₖ (m! / k!) X (X - 1) ⋯ (X - k + 1)`. -/
theorem map_sum_descPochhammer_eq_factorial_smul (c : ℕ → ℤ) (m : ℕ) :
    (∑ k ∈ Finset.range (m + 1),
        (c k * (m.factorial / k.factorial : ℕ)) • descPochhammer ℤ k).map (Int.castRingHom ℚ) =
      (m.factorial : ℚ) • ∑ k ∈ Finset.range (m + 1), c k • Ring.choose (X : ℚ[X]) k := by
  rw [Polynomial.map_sum, Finset.smul_sum]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  have hkm : k.factorial ∣ m.factorial :=
    Nat.factorial_dvd_factorial (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk))
  rw [smul_eq_C_mul, Polynomial.map_mul, map_C, descPochhammer_map,
    ← TauCeti.factorial_smul_ringChoose_X_eq_descPochhammer, ← Int.cast_smul_eq_zsmul ℚ (c k),
    smul_smul, smul_eq_C_mul, smul_eq_C_mul, ← mul_assoc, ← C_mul]
  have hq : ((m.factorial / k.factorial : ℕ) : ℚ) * k.factorial = m.factorial := by
    exact_mod_cast Nat.div_mul_cancel hkm
  simp only [eq_intCast, Int.cast_mul, Int.cast_natCast]
  congr 2
  rw [← hq]
  ring

/-- If `f` is integer-valued of degree `m`, then `m! f` has integer coefficients.
(Pólya–Szegő, Part VIII, Problem 86, p. 129.) -/
theorem IsIntegerValued.exists_map_eq_factorial_smul {f : ℚ[X]} (hf : IsIntegerValued f) :
    ∃ g : ℤ[X], g.map (Int.castRingHom ℚ) = (f.natDegree.factorial : ℚ) • f := by
  obtain ⟨c, -, hc⟩ := hf.exists_eq_sum_zsmul
  exact ⟨_, (map_sum_descPochhammer_eq_factorial_smul c f.natDegree).trans (by rw [← hc])⟩

/-- The iterated forward differences at `0` of `∑_{j ≤ m} cⱼ (X choose j)` recover the
coefficients: `(Δᵏ f)(0) = cₖ` for `k ≤ m`. -/
theorem fwdDiff_iterate_eval_sum_zsmul_ringChoose (c : ℕ → ℤ) {m k : ℕ} (hk : k ≤ m) :
    (fwdDiff 1)^[k] (fun x : ℚ ↦
      (∑ j ∈ Finset.range (m + 1), c j • Ring.choose (X : ℚ[X]) j).eval x) 0 = c k := by
  have h : (fun x : ℚ ↦ (∑ j ∈ Finset.range (m + 1), c j • Ring.choose (X : ℚ[X]) j).eval x) =
      ∑ j ∈ Finset.range (m + 1), (c j : ℚ) • fun x : ℚ ↦ (Ring.choose (X : ℚ[X]) j).eval x := by
    ext x
    simp [eval_finsetSum, Finset.sum_apply]
  rw [h, fwdDiff_iter_finsetSum, Finset.sum_apply]
  simp_rw [fwdDiff_iter_const_smul, Pi.smul_apply, fwdDiff_iterate_eval_ringChoose_X]
  simp [Finset.mem_range, Nat.lt_succ_iff.mpr hk]

/-- **The fixed divisor.** Let `f = ∑_{k ≤ m} cₖ (X choose k)` with `cₖ ∈ ℤ`. An integer `d`
divides every value `f(n)`, `n ∈ ℤ`, if and only if `d` divides every `cₖ`; that is, the fixed
divisor `gcd_{n ∈ ℤ} f(n)` equals `gcd(c₀, …, cₘ)`. -/
theorem dvd_values_iff_dvd_coeffs {f : ℚ[X]} {m : ℕ} {c : ℕ → ℤ}
    (hc : f = ∑ k ∈ Finset.range (m + 1), c k • Ring.choose (X : ℚ[X]) k) (d : ℤ) :
    (∀ n : ℤ, ∃ z : ℤ, f.eval (n : ℚ) = d * z) ↔ ∀ k ≤ m, d ∣ c k := by
  constructor
  · intro h k hk
    choose z hz using h
    have h1 := fwdDiff_iterate_eval_sum_zsmul_ringChoose c hk
    rw [← hc, fwdDiff_iter_eq_sum_shift] at h1
    refine ⟨∑ i ∈ Finset.range (k + 1), (-1) ^ (k - i) * k.choose i * z i, ?_⟩
    have h2 : (c k : ℚ) = ((d * ∑ i ∈ Finset.range (k + 1),
        (-1) ^ (k - i) * k.choose i * z i : ℤ) : ℚ) := by
      rw [← h1]
      push_cast
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      have := hz i
      push_cast at this
      rw [zsmul_eq_mul, zero_add, nsmul_eq_mul, mul_one, this]
      push_cast
      ring
    exact_mod_cast h2
  · intro h n
    have hd : d ∣ ∑ k ∈ Finset.range (m + 1), c k * Ring.choose n k :=
      Finset.dvd_sum fun k hk ↦
        (h k (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk))).mul_right _
    obtain ⟨z, hz⟩ := hd
    refine ⟨z, ?_⟩
    have := congrArg (Int.cast : ℤ → ℚ) hz
    push_cast at this
    rw [← this, hc]
    simp only [eval_finsetSum, zsmul_eq_mul, eval_mul, eval_intCast, eval_ringChoose_X]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    congr 1
    exact (Ring.map_choose (Int.castRingHom ℚ) n k).symm

/-- The fixed divisor of a primitive `f ∈ ℤ[X]` of degree `m` divides `m!`: an integer dividing
every value `f(n)`, `n ∈ ℤ`, divides `m!`. -/
theorem IsPrimitive.dvd_factorial_of_forall_dvd_eval {f : ℤ[X]} (hf : f.IsPrimitive) {d : ℤ}
    (hd : ∀ n : ℤ, d ∣ f.eval n) : d ∣ (f.natDegree.factorial : ℤ) := by
  set F := f.map (Int.castRingHom ℚ) with hF
  have hdeg : F.natDegree = f.natDegree := natDegree_map_eq_of_injective Int.cast_injective f
  obtain ⟨c, -, hc⟩ := (isIntegerValued_map_intCast f).exists_eq_sum_zsmul
  rw [← hF] at hc
  have hdc : ∀ k ≤ F.natDegree, d ∣ c k := (dvd_values_iff_dvd_coeffs hc d).mp fun n ↦ by
    obtain ⟨z, hz⟩ := hd n
    exact ⟨z, by rw [hF, eval_map, eval₂_at_intCast, Int.cast_id, hz]; simp⟩
  have hmap := map_sum_descPochhammer_eq_factorial_smul c F.natDegree
  rw [← hc, hdeg, hF, smul_eq_C_mul, ← Int.cast_natCast, ← eq_intCast (Int.castRingHom ℚ),
    ← map_C, ← Polynomial.map_mul] at hmap
  have hg := Polynomial.map_injective _ Int.cast_injective hmap
  have hC : C d ∣ C (f.natDegree.factorial : ℤ) * f := by
    rw [← hg, C_dvd_iff_dvd_coeff]
    intro i
    rw [finsetSum_coeff]
    refine Finset.dvd_sum fun k hk ↦ ?_
    rw [smul_eq_C_mul, coeff_C_mul, mul_assoc]
    exact (hdc k (hdeg ▸ Nat.lt_succ_iff.mp (Finset.mem_range.mp hk))).mul_right _
  rw [← dvd_content_iff_C_dvd, content_C_mul, hf.content_eq_one, mul_one] at hC
  exact hC.trans (normalize_associated _).dvd

/-- A polynomial `S ∈ ℚ[X]` has a positive integer multiple `N S` taking integer values at all
integers; one may take for `N` the product of the denominators of the coefficients. -/
theorem exists_mul_eval_mem_range (S : ℚ[X]) :
    ∃ N : ℕ, 0 < N ∧ ∀ n : ℤ, (N : ℚ) * S.eval (n : ℚ) ∈ (Int.castRingHom ℚ).range := by
  refine ⟨∏ i ∈ Finset.range (S.natDegree + 1), (S.coeff i).den,
    Finset.prod_pos fun i _ ↦ (S.coeff i).den_pos, fun n ↦ ?_⟩
  rw [eval_eq_sum_range, Finset.mul_sum]
  refine Subring.sum_mem _ fun i hi ↦ ?_
  obtain ⟨M, hM⟩ := Finset.dvd_prod_of_mem (fun i ↦ (S.coeff i).den) hi
  refine ⟨M * (S.coeff i).num * n ^ i, ?_⟩
  rw [hM, eq_intCast]
  push_cast
  rw [← Rat.den_mul_eq_num]
  ring

/-- A nonzero polynomial over `ℚ` is nonzero at all sufficiently large natural numbers. -/
theorem eventually_eval_natCast_ne_zero {p : ℚ[X]} (hp : p ≠ 0) :
    ∀ᶠ n : ℕ in Filter.atTop, p.eval (n : ℚ) ≠ 0 := by
  rw [← Nat.cofinite_eq_atTop]
  refine (((p.roots.toFinset.finite_toSet).preimage Nat.cast_injective.injOn).subset ?_)
  intro n hn
  simpa [mem_roots hp] using hn

/-- A rational function `φ ∈ ℚ(X)` that takes integer values at all integers is an
integer-valued polynomial. (Prasolov, Theorem 3.2.2, p. 86.) -/
theorem exists_eq_of_ratFunc_eval_mem {φ : RatFunc ℚ}
    (hφ : ∀ n : ℤ, ∃ m : ℤ, φ.eval (RingHom.id ℚ) (n : ℚ) = m) :
    ∃ f : ℚ[X], IsIntegerValued f ∧ φ = algebraMap ℚ[X] (RatFunc ℚ) f := by
  have hQm : φ.denom.Monic := RatFunc.monic_denom φ
  set S := φ.num /ₘ φ.denom with hS
  set R := φ.num %ₘ φ.denom with hR
  have hPQ : R + φ.denom * S = φ.num := modByMonic_add_div _ _
  have hR0 : R = 0 := by
    by_contra hR0
    have hdeg : R.degree < φ.denom.degree := degree_modByMonic_lt _ hQm
    obtain ⟨N, hN, hNS⟩ := exists_mul_eval_mem_range S
    have ht : Filter.Tendsto (fun n : ℕ ↦ (N : ℚ) * (R.eval (n : ℚ) / φ.denom.eval (n : ℚ)))
        Filter.atTop (nhds 0) := by
      simpa using ((Polynomial.div_tendsto_atTop_zero_of_degree_lt hdeg).comp
        tendsto_natCast_atTop_atTop).const_mul (N : ℚ)
    obtain ⟨n, hn1, hnR, hnQ⟩ := ((ht.eventually (Ioo_mem_nhds (by norm_num : (-1 : ℚ) < 0)
      (by norm_num : (0 : ℚ) < 1))).and ((eventually_eval_natCast_ne_zero hR0).and
        (eventually_eval_natCast_ne_zero (RatFunc.denom_ne_zero φ)))).exists
    obtain ⟨m, hm⟩ := hφ n
    obtain ⟨k, hk⟩ := hNS n
    have hval : (N : ℚ) * (R.eval (n : ℚ) / φ.denom.eval (n : ℚ)) = ((N * m - k : ℤ) : ℚ) := by
      rw [eq_intCast, Int.cast_natCast] at hk
      rw [RatFunc.eval, ← hPQ] at hm
      simp only [eval₂_id, eval_add, eval_mul, Int.cast_natCast] at hm
      push_cast
      rw [hk, ← hm]
      field_simp
      ring
    rw [hval] at hn1
    have hz : N * m - k = 0 := by
      rw [← Int.abs_lt_one_iff, abs_lt]
      exact ⟨by exact_mod_cast hn1.1, by exact_mod_cast hn1.2⟩
    rw [hz, Int.cast_zero, mul_eq_zero, div_eq_zero_iff] at hval
    exact hval.elim (fun h ↦ hN.ne' (by exact_mod_cast h)) (·.elim hnR hnQ)
  have hφS : φ = algebraMap ℚ[X] (RatFunc ℚ) S := by
    rw [← RatFunc.num_div_denom φ, ← hPQ, hR0, zero_add, map_mul,
      mul_div_cancel_left₀ _ ((map_ne_zero_iff _ (IsFractionRing.injective ℚ[X] (RatFunc ℚ))).mpr
        (RatFunc.denom_ne_zero φ))]
  refine ⟨S, fun n ↦ ?_, hφS⟩
  obtain ⟨m, hm⟩ := hφ n
  exact ⟨m, by rw [← hm, hφS, RatFunc.eval_algebraMap]; simp⟩

end Polynomial

end POLY
