/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import Mathlib.FieldTheory.IsAlgClosed.Basic
public import Mathlib.RingTheory.Polynomial.Dickson

import Mathlib.Data.Nat.Prime.Factorial
import POLY.Composition.DicksonPell

/-!
# Polynomials whose critical fibres have one simple point

Let `L` be algebraically closed and `f ∈ L[x]` of degree `n ≥ 3`, with `char L = 0` or
`char L > n`. Suppose that whenever `f - c` has a multiple root, it has exactly one simple root
and all its multiple roots have the same multiplicity. Then `n` is odd and `f` is a Dickson
polynomial `Dₙ(x, a)` up to linear changes of the variable and the value (Schinzel, §1.5,
Lemma 3).

The proof counts the zeros of `f'`. Every root of `f'` is a multiple root of `f - c` for its
critical value `c`, and a root of `f - c` of multiplicity `r` is a root of `f'` of multiplicity
`r - 1`. If the critical value `c` has `k` multiple roots, of common multiplicity `r`, then
`n = 1 + k r` and the fibre over `c` contributes `k (r - 1) = n - 1 - k ≥ (n - 1) / 2` zeros of
`f'`, which has `n - 1` zeros in all. Hence there are exactly two critical values `c₁, c₂`, both
with `r = 2`, so `f - cᵢ = α (x - ηᵢ) Gᵢ²`, and the polynomial Pell equation
(`POLY.Polynomial.exists_dickson_of_sub_C_eq`) gives the Dickson form.

## Main results

* `POLY.card_eq_two_of_sum_eq`: the counting step, in a purely arithmetic form.
* `POLY.Polynomial.eq_C_mul_X_sub_C_mul_sq`: the factorization `F = α (x - η) G²` from the root
  multiplicities.
* `POLY.Polynomial.rootMultiplicity_derivative_of_ringChar`: a root of `f - c` of multiplicity
  `r` is a root of `f'` of multiplicity `r - 1`.
* `POLY.Polynomial.exists_sub_C_eq_mul_sq`: exactly two critical values, with
  `f - cᵢ = α (x - ηᵢ) Gᵢ²`.
* `POLY.Polynomial.exists_dickson_of_rootMultiplicity`: Schinzel's Lemma 3.

## References

* A. Schinzel, *Polynomials with Special Regard to Reducibility*, Cambridge University Press
  (2000), §1.5, Lemma 3, p. 54.
-/

public section

open Polynomial

namespace POLY

/-- **The counting step of Schinzel's Lemma 3.** If finitely many pairs of natural numbers
`(a_c, k_c)` satisfy `a_c + k_c = N > 0` and `1 ≤ k_c ≤ a_c`, and the `a_c` add up to `N`, then
there are exactly two pairs, and `a_c = k_c` for both. -/
theorem card_eq_two_of_sum_eq {ι : Type*} {V : Finset ι} {a k : ι → ℕ} {N : ℕ} (hN : 0 < N)
    (hak : ∀ c ∈ V, a c + k c = N) (hk : ∀ c ∈ V, 0 < k c ∧ k c ≤ a c)
    (hsum : ∑ c ∈ V, a c = N) : V.card = 2 ∧ ∀ c ∈ V, a c = k c := by
  classical
  have h2a : ∀ c ∈ V, N ≤ 2 * a c := fun c hc ↦ by
    have := hak c hc
    have := hk c hc
    omega
  obtain ⟨c₀, hc₀⟩ : V.Nonempty := Finset.nonempty_iff_ne_empty.2 fun h ↦ by
    rw [h, Finset.sum_empty] at hsum
    omega
  have hs0 := Finset.add_sum_erase V a hc₀
  obtain ⟨c₁, hc₁⟩ : (V.erase c₀).Nonempty := Finset.nonempty_iff_ne_empty.2 fun h ↦ by
    rw [h, Finset.sum_empty, add_zero] at hs0
    have := hak c₀ hc₀
    have := hk c₀ hc₀
    omega
  have hs1 := Finset.add_sum_erase _ a hc₁
  have hc₁V := Finset.mem_of_mem_erase hc₁
  have h0 := h2a c₀ hc₀
  have h1 := h2a c₁ hc₁V
  have hrest : ∑ c ∈ (V.erase c₀).erase c₁, a c = 0 := by omega
  have hempty : (V.erase c₀).erase c₁ = ∅ := by
    rw [Finset.sum_eq_zero_iff] at hrest
    refine Finset.eq_empty_of_forall_notMem fun c hc ↦ ?_
    have := hrest c hc
    have := hk c (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hc))
    omega
  refine ⟨?_, fun c hc ↦ ?_⟩
  · have e1 := Finset.card_erase_of_mem hc₁
    have e0 := Finset.card_erase_of_mem hc₀
    have p1 := Finset.card_pos.2 ⟨c₁, hc₁⟩
    rw [hempty, Finset.card_empty] at e1
    omega
  · by_cases hc0 : c = c₀
    · subst hc0
      have := hak c hc
      omega
    by_cases hc1 : c = c₁
    · subst hc1
      have := hak c hc
      omega
    have : c ∈ (V.erase c₀).erase c₁ := Finset.mem_erase.2 ⟨hc1, Finset.mem_erase.2 ⟨hc0, hc⟩⟩
    rw [hempty] at this
    exact absurd this (Finset.notMem_empty c)

namespace Polynomial

variable {L : Type*} [Field L]

/-- Over an algebraically closed field, the multiplicities of the roots of `F ≠ 0` add up to its
degree. -/
theorem sum_rootMultiplicity_eq_natDegree [IsAlgClosed L] [DecidableEq L] (F : L[X]) :
    ∑ ξ ∈ F.roots.toFinset, F.rootMultiplicity ξ = F.natDegree := by
  simp only [← count_roots]
  rw [Multiset.toFinset_sum_count_eq, IsAlgClosed.card_roots_eq_natDegree]

/-- Under `char L = 0` or `char L > n`, the factorial `n!` is nonzero in `L`. -/
theorem factorial_ne_zero_of_ringChar {n : ℕ} (hchar : ringChar L = 0 ∨ n < ringChar L) :
    (n.factorial : L) ≠ 0 := by
  rw [Ne, ringChar.spec]
  intro hdvd
  rcases hchar with h0 | hlt
  · rw [h0, zero_dvd_iff] at hdvd
    exact Nat.factorial_ne_zero n hdvd
  · rcases CharP.char_is_prime_or_zero L (ringChar L) with hp | hp
    · exact absurd ((Nat.Prime.dvd_factorial hp).1 hdvd) (by omega)
    · rw [hp, zero_dvd_iff] at hdvd
      exact Nat.factorial_ne_zero n hdvd

/-- Over an algebraically closed field, a polynomial with one simple root `η` whose other roots,
those in `M`, are all double is `α (x - η) G²` with `G = ∏_{ξ ∈ M} (x - ξ)`. -/
theorem eq_C_mul_X_sub_C_mul_sq [IsAlgClosed L] [DecidableEq L] {F : L[X]} {η : L}
    {M : Finset L} (hT : F.roots.toFinset = insert η M) (hη : η ∉ M)
    (h1 : F.rootMultiplicity η = 1) (h2 : ∀ ξ ∈ M, F.rootMultiplicity ξ = 2) :
    F = C F.leadingCoeff * (X - C η) * (∏ ξ ∈ M, (X - C ξ)) ^ 2 := by
  conv_lhs => rw [← C_leadingCoeff_mul_prod_multiset_X_sub_C
    (IsAlgClosed.card_roots_eq_natDegree (p := F))]
  rw [prod_multiset_root_eq_finset_root, hT, Finset.prod_insert hη, h1, pow_one, mul_assoc,
    ← Finset.prod_pow]
  congr 2
  exact Finset.prod_congr rfl fun ξ hξ ↦ by rw [h2 ξ hξ]

/-- Under the hypothesis `char L = 0` or `char L > n`, the integers `1, …, n` are nonzero in
`L`. -/
theorem natCast_ne_zero_of_ringChar {k n : ℕ} (hchar : ringChar L = 0 ∨ n < ringChar L)
    (hk : 0 < k) (hkn : k ≤ n) : (k : L) ≠ 0 := by
  rw [Ne, ringChar.spec]
  intro hdvd
  rcases hchar with h0 | hlt
  · rw [h0, zero_dvd_iff] at hdvd
    omega
  · exact absurd (Nat.le_of_dvd hk hdvd) (by omega)

/-- The leading coefficient of `f - c` is that of `f`, for `f` nonconstant. -/
theorem leadingCoeff_sub_C_of_pos {f : L[X]} (hf : 0 < f.natDegree) (c : L) :
    (f - C c).leadingCoeff = f.leadingCoeff :=
  leadingCoeff_sub_of_degree_lt (degree_C_le.trans_lt (by
    rw [degree_eq_natDegree (ne_zero_of_natDegree_gt hf)]
    exact_mod_cast hf))

/-- Under `char L = 0` or `char L > n`, the derivative of `f` of degree `n ≥ 1` has degree
`n - 1`. -/
theorem natDegree_derivative_of_ringChar {f : L[X]} (hf : 0 < f.natDegree)
    (hchar : ringChar L = 0 ∨ f.natDegree < ringChar L) :
    (derivative f).natDegree = f.natDegree - 1 := by
  have hlc : f.coeff f.natDegree ≠ 0 := leadingCoeff_ne_zero.2 (ne_zero_of_natDegree_gt hf)
  refine natDegree_eq_of_le_of_coeff_ne_zero (natDegree_derivative_le f) ?_
  rw [coeff_derivative, Nat.sub_add_cancel hf, Nat.cast_sub hf, Nat.cast_one, sub_add_cancel]
  exact mul_ne_zero hlc (natCast_ne_zero_of_ringChar hchar hf le_rfl)

/-- Under `char L = 0` or `char L > n`, a root of `f - c` of multiplicity `r` is a root of `f'` of
multiplicity `r - 1`. -/
theorem rootMultiplicity_derivative_of_ringChar {f : L[X]} (hf : 0 < f.natDegree)
    (hchar : ringChar L = 0 ∨ f.natDegree < ringChar L) {c ξ : L} (hξ : (f - C c).IsRoot ξ) :
    (derivative f).rootMultiplicity ξ = (f - C c).rootMultiplicity ξ - 1 := by
  classical
  have hF0 : f - C c ≠ 0 := ne_zero_of_natDegree_gt (n := 0) (by rwa [natDegree_sub_C])
  have hle : (f - C c).rootMultiplicity ξ ≤ f.natDegree := by
    rw [← count_roots]
    exact (Multiset.count_le_card _ _).trans ((card_roots' _).trans natDegree_sub_C.le)
  have hFd : derivative (f - C c) = derivative f := by
    rw [derivative_sub, derivative_C, sub_zero]
  rw [← hFd]
  exact derivative_rootMultiplicity_of_root_of_mem_nonZeroDivisors hξ
    (mem_nonZeroDivisors_of_ne_zero
      (natCast_ne_zero_of_ringChar hchar ((rootMultiplicity_pos hF0).2 hξ) hle))

/-- The multiple roots of `f - c` are the roots of `f'` at which `f` takes the value `c`. -/
theorem one_lt_rootMultiplicity_sub_C_iff [DecidableEq L] {f : L[X]} (hf : 0 < f.natDegree)
    (hd : derivative f ≠ 0) {c ξ : L} :
    1 < (f - C c).rootMultiplicity ξ ↔
      ξ ∈ (derivative f).roots.toFinset.filter (f.eval · = c) := by
  rw [one_lt_rootMultiplicity_iff_isRoot (ne_zero_of_natDegree_gt (n := 0)
    (by rwa [natDegree_sub_C])), derivative_sub, derivative_C, sub_zero, Finset.mem_filter,
    Multiset.mem_toFinset, mem_roots hd, IsRoot.def, IsRoot.def, eval_sub, eval_C, sub_eq_zero,
    and_comm]

/-- **The fibre over a critical value.** If `f - c` has a multiple root `ξ`, exactly one simple
root `η`, and all its multiple roots of the same multiplicity, then its roots are `η` and the
roots of `f'` in the fibre `f = c`, all of multiplicity that of `ξ`. -/
theorem exists_roots_toFinset_eq_insert [DecidableEq L] {f : L[X]} (hf : 0 < f.natDegree)
    (hd : derivative f ≠ 0) {c ξ : L} (hξ : 1 < (f - C c).rootMultiplicity ξ)
    (h : (∃! ξ, (f - C c).rootMultiplicity ξ = 1) ∧
        ∀ ξ₁ ξ₂, 1 < (f - C c).rootMultiplicity ξ₁ → 1 < (f - C c).rootMultiplicity ξ₂ →
          (f - C c).rootMultiplicity ξ₁ = (f - C c).rootMultiplicity ξ₂) :
    ∃ η, (f - C c).rootMultiplicity η = 1 ∧
      (∀ ζ ∈ (derivative f).roots.toFinset.filter (f.eval · = c),
        (f - C c).rootMultiplicity ζ = (f - C c).rootMultiplicity ξ) ∧
      (f - C c).roots.toFinset = insert η ((derivative f).roots.toFinset.filter (f.eval · = c)) ∧
      η ∉ (derivative f).roots.toFinset.filter (f.eval · = c) := by
  have hF0 : f - C c ≠ 0 := ne_zero_of_natDegree_gt (n := 0) (by rwa [natDegree_sub_C])
  obtain ⟨⟨η, hη1, huniq⟩, hall⟩ := h
  have hfib := fun ζ ↦ (one_lt_rootMultiplicity_sub_C_iff hf hd (c := c) (ξ := ζ)).symm
  refine ⟨η, hη1, fun ζ hζ ↦ hall ζ ξ ((hfib ζ).1 hζ) hξ, ?_,
    fun hη ↦ by have := (hfib η).1 hη; omega⟩
  ext ζ
  rw [Multiset.mem_toFinset, mem_roots hF0, ← rootMultiplicity_pos hF0, Finset.mem_insert, hfib]
  constructor
  · intro hζ
    by_cases h1 : (f - C c).rootMultiplicity ζ = 1
    · exact Or.inl (huniq ζ h1)
    · exact Or.inr (by omega)
  · rintro (rfl | hζ) <;> omega

/-- **The count of critical values** (Schinzel, §1.5, proof of Lemma 3). Under the hypotheses
of Schinzel's Lemma 3, `f` has exactly two critical values `c₁ ≠ c₂`, and
`f - cᵢ = α (x - ηᵢ) Gᵢ²` with `α` the leading coefficient of `f` and `2 deg Gᵢ + 1 = n`. -/
theorem exists_sub_C_eq_mul_sq [IsAlgClosed L] {f : L[X]} (hn : 3 ≤ f.natDegree)
    (hchar : ringChar L = 0 ∨ f.natDegree < ringChar L)
    (h : ∀ c : L, (∃ ξ, 1 < (f - C c).rootMultiplicity ξ) →
      (∃! ξ, (f - C c).rootMultiplicity ξ = 1) ∧
        ∀ ξ₁ ξ₂, 1 < (f - C c).rootMultiplicity ξ₁ → 1 < (f - C c).rootMultiplicity ξ₂ →
          (f - C c).rootMultiplicity ξ₁ = (f - C c).rootMultiplicity ξ₂) :
    ∃ c₁ c₂ η₁ η₂ : L, ∃ M₁ M₂ : Finset L, c₁ ≠ c₂ ∧
      f - C c₁ = C f.leadingCoeff * (X - C η₁) * (∏ ξ ∈ M₁, (X - C ξ)) ^ 2 ∧
      f - C c₂ = C f.leadingCoeff * (X - C η₂) * (∏ ξ ∈ M₂, (X - C ξ)) ^ 2 ∧
      f.natDegree = 1 + M₁.card * 2 ∧ f.natDegree = 1 + M₂.card * 2 := by
  classical
  have hf : 0 < f.natDegree := by omega
  have hd' := natDegree_derivative_of_ringChar hf hchar
  have hd0 : derivative f ≠ 0 := ne_zero_of_natDegree_gt (n := 0) (by omega)
  set V := (derivative f).roots.toFinset.image f.eval
  have hV : ∀ c ∈ V, ∃ ξ, 1 < (f - C c).rootMultiplicity ξ := fun c hc ↦ by
    obtain ⟨ξ, hξS, hξc⟩ := Finset.mem_image.1 hc
    exact ⟨ξ, (one_lt_rootMultiplicity_sub_C_iff hf hd0).2 (Finset.mem_filter.2 ⟨hξS, hξc⟩)⟩
  choose! ξ hξ using hV
  choose! η hη hfib hT hηT using fun c hc ↦
    exists_roots_toFinset_eq_insert hf hd0 (hξ c hc) (h c ⟨_, hξ c hc⟩)
  set S := (derivative f).roots.toFinset
  set fib : L → Finset L := fun c ↦ S.filter (f.eval · = c)
  set r : L → ℕ := fun c ↦ (f - C c).rootMultiplicity (ξ c)
  replace hξ : ∀ c ∈ V, 1 < r c := hξ
  replace hfib : ∀ c ∈ V, ∀ ζ ∈ fib c, (f - C c).rootMultiplicity ζ = r c := hfib
  replace hT : ∀ c ∈ V, (f - C c).roots.toFinset = insert (η c) (fib c) := hT
  replace hηT : ∀ c ∈ V, η c ∉ fib c := hηT
  have hnc : ∀ c ∈ V, f.natDegree = 1 + (fib c).card * r c := fun c hc ↦ by
    have := sum_rootMultiplicity_eq_natDegree (f - C c)
    rw [hT c hc, Finset.sum_insert (hηT c hc), hη c hc, Finset.sum_congr rfl (hfib c hc),
      Finset.sum_const, smul_eq_mul, natDegree_sub_C] at this
    omega
  have hfd : ∀ c ∈ V, ∑ ζ ∈ fib c, (derivative f).rootMultiplicity ζ =
      (fib c).card * (r c - 1) := fun c hc ↦ by
    have hm : ∀ ζ ∈ fib c, (derivative f).rootMultiplicity ζ = r c - 1 := fun ζ hζ ↦ by
      have h1 := hfib c hc ζ hζ
      have h2 := hξ c hc
      rw [rootMultiplicity_derivative_of_ringChar hf hchar (c := c)
        ((rootMultiplicity_pos (ne_zero_of_natDegree_gt (n := 0) (by rwa [natDegree_sub_C]))).1
          (by omega)), h1]
    rw [Finset.sum_congr rfl hm, Finset.sum_const, smul_eq_mul]
  have htot : ∑ c ∈ V, (fib c).card * (r c - 1) = f.natDegree - 1 := by
    rw [← Finset.sum_congr rfl hfd, ← hd']
    exact (Finset.sum_fiberwise_of_maps_to (fun ξ hξ ↦ Finset.mem_image_of_mem _ hξ) _).trans
      (sum_rootMultiplicity_eq_natDegree _)
  have hpos : ∀ c ∈ V, 0 < (fib c).card := fun c hc ↦
    Finset.card_pos.2 ⟨ξ c, (one_lt_rootMultiplicity_sub_C_iff hf hd0).1 (hξ c hc)⟩
  obtain ⟨hV2, hak⟩ := card_eq_two_of_sum_eq (a := fun c ↦ (fib c).card * (r c - 1))
    (k := fun c ↦ (fib c).card) (by omega)
    (fun c hc ↦ by
      have := hnc c hc
      have := hξ c hc
      rw [← Nat.mul_succ, Nat.succ_eq_add_one, Nat.sub_add_cancel (by omega)]
      omega)
    (fun c hc ↦ ⟨hpos c hc, Nat.le_mul_of_pos_right _ (by have := hξ c hc; omega)⟩) htot
  have hr2 : ∀ c ∈ V, r c = 2 := fun c hc ↦ by
    have h1 : (fib c).card * (r c - 1) = (fib c).card * 1 := by rw [mul_one]; exact hak c hc
    have := Nat.eq_of_mul_eq_mul_left (hpos c hc) h1
    have := hξ c hc
    omega
  have hfac : ∀ c ∈ V, f - C c =
      C f.leadingCoeff * (X - C (η c)) * (∏ ξ ∈ fib c, (X - C ξ)) ^ 2 := fun c hc ↦ by
    rw [← leadingCoeff_sub_C_of_pos hf c]
    exact eq_C_mul_X_sub_C_mul_sq (hT c hc) (hηT c hc) (hη c hc)
      fun ζ hζ ↦ (hfib c hc ζ hζ).trans (hr2 c hc)
  obtain ⟨c₁, c₂, hc, hV12⟩ := Finset.card_eq_two.1 hV2
  have hc₁ : c₁ ∈ V := by rw [hV12]; exact Finset.mem_insert_self _ _
  have hc₂ : c₂ ∈ V := by rw [hV12]; exact Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
  exact ⟨c₁, c₂, η c₁, η c₂, fib c₁, fib c₂, hc, hfac c₁ hc₁, hfac c₂ hc₂,
    (hnc c₁ hc₁).trans (by rw [hr2 c₁ hc₁]), (hnc c₂ hc₂).trans (by rw [hr2 c₂ hc₂])⟩

/-- **Schinzel's Lemma 3** (p. 54). Let `f` over an algebraically closed field `L` have degree
`n ≥ 3`, with `char L = 0` or `char L > n`, and suppose that whenever `f - c` has a multiple root,
it has exactly one simple root and all its multiple roots have the same multiplicity. Then `n`
is odd and `f = α Dₙ(x + b, a) + c` with `α ≠ 0`.

Schinzel's proof counts the zeros of `f'`: every critical value `c` accounts for
`(n - 1)(r - 1) / r` of them, `r` the common multiplicity, which forces exactly two critical
values, both with `r = 2` (`POLY.Polynomial.exists_sub_C_eq_mul_sq`). Then
`(f - c₁)(f - c₂) = α² (x - η₁)(x - η₂) G²`, and the solutions of this polynomial Pell equation
are the Dickson polynomials (`POLY.Polynomial.exists_dickson_of_sub_C_eq`; Schinzel, §1.4,
Lemma 4). -/
theorem exists_dickson_of_rootMultiplicity [IsAlgClosed L] {f : L[X]} (hn : 3 ≤ f.natDegree)
    (hchar : ringChar L = 0 ∨ f.natDegree < ringChar L)
    (h : ∀ c : L, (∃ ξ, 1 < (f - C c).rootMultiplicity ξ) →
      (∃! ξ, (f - C c).rootMultiplicity ξ = 1) ∧
        ∀ ξ₁ ξ₂, 1 < (f - C c).rootMultiplicity ξ₁ → 1 < (f - C c).rootMultiplicity ξ₂ →
          (f - C c).rootMultiplicity ξ₁ = (f - C c).rootMultiplicity ξ₂) :
    Odd f.natDegree ∧ ∃ α a b c : L, α ≠ 0 ∧
      f = C α * (dickson 1 a f.natDegree).comp (X + C b) + C c := by
  obtain ⟨c₁, c₂, η₁, η₂, M₁, M₂, hc, h₁, h₂, hn₁, hn₂⟩ := exists_sub_C_eq_mul_sq hn hchar h
  have hG : ∀ M : Finset L, (∏ ξ ∈ M, (X - C ξ)).natDegree = M.card := fun M ↦ by
    rw [natDegree_prod_of_monic _ _ fun ξ _ ↦ monic_X_sub_C ξ]
    simp only [natDegree_X_sub_C, Finset.sum_const, smul_eq_mul, mul_one]
  have h2 : (2 : L) ≠ 0 := by
    exact_mod_cast natCast_ne_zero_of_ringChar (k := 2) hchar two_pos (by omega)
  refine ⟨⟨M₁.card, by omega⟩, exists_dickson_of_sub_C_eq h2 hn hc h₁ h₂ ?_⟩
  rw [natDegree_mul (monic_prod_of_monic _ _ fun ξ _ ↦ monic_X_sub_C ξ).ne_zero
    (monic_prod_of_monic _ _ fun ξ _ ↦ monic_X_sub_C ξ).ne_zero, hG, hG]
  omega

end Polynomial

end POLY
