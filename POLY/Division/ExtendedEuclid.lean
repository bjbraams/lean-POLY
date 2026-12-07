/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import Mathlib.RingTheory.Polynomial.Content

/-!
# The extended Euclidean algorithm for polynomials over a field

Let `F` be a field and `f, g ∈ F[X]`. The extended Euclidean algorithm produces the remainders
`r₀ = f`, `r₁ = g`, `rᵢ₊₁ = rᵢ₋₁ mod rᵢ`, the quotients `qᵢ = rᵢ₋₁ div rᵢ`, and the cofactors
`(s₀, t₀) = (1, 0)`, `(s₁, t₁) = (0, 1)`, `sᵢ₊₁ = sᵢ₋₁ - qᵢ sᵢ`, `tᵢ₊₁ = tᵢ₋₁ - qᵢ tᵢ`.
The index `ℓ` with `r_ℓ ≠ 0 = r_ℓ₊₁` is its length (`POLY.Polynomial.IsXgcdLength`). This
file states the invariants of synopsis item 2.6: for `f, g ≠ 0` with `deg f = n ≥ m = deg g` and
`nᵢ = deg rᵢ`,

* `n₁ > n₂ > ⋯ > n_ℓ`, so `ℓ ≤ m + 1`;
* `r_ℓ` is a nonzero scalar multiple of `gcd(f, g)`, and `gcd(rᵢ, rᵢ₊₁) = gcd(f, g)`;
* `sᵢ f + tᵢ g = rᵢ` and `sᵢ tᵢ₊₁ - tᵢ sᵢ₊₁ = (-1)ⁱ`;
* `deg sᵢ = m - nᵢ₋₁` for `2 ≤ i ≤ ℓ + 1` and `deg tᵢ = n - nᵢ₋₁` for `1 ≤ i ≤ ℓ + 1`;
* `∑_{i=1}^{ℓ} (deg qᵢ + 1) = n - n_ℓ + ℓ ≤ n + m + 1`.

The last identity is the combinatorial part of the operation count `O(nm)`; arithmetic costs are
not formalized. Here `gcd` is the normalized (monic) gcd of `F[X]`. Beyond the length `ℓ` the
sequences continue with Lean's conventions `p / 0 = 0` and `p % 0 = p`; the statements that need
it restrict the index.

## Main definitions

* `POLY.Polynomial.xgcdRemainder f g i`, `POLY.Polynomial.xgcdCofactorLeft f g i`,
  `POLY.Polynomial.xgcdCofactorRight f g i`, `POLY.Polynomial.xgcdQuotient f g i`: the sequences
  `rᵢ`, `sᵢ`, `tᵢ`, `qᵢ`.
* `POLY.Polynomial.IsXgcdLength f g ℓ`: `rᵢ ≠ 0` for `i ≤ ℓ` and `r_ℓ₊₁ = 0`.

## Main results

* `POLY.Polynomial.xgcdCofactorLeft_mul_add_xgcdCofactorRight_mul`: `sᵢ f + tᵢ g = rᵢ`.
* `POLY.Polynomial.xgcdCofactor_det`: `sᵢ tᵢ₊₁ - tᵢ sᵢ₊₁ = (-1)ⁱ`.
* `POLY.Polynomial.natDegree_xgcdRemainder_lt`, `POLY.Polynomial.IsXgcdLength.le`: the degrees
  decrease and `ℓ ≤ m + 1`.
* `POLY.Polynomial.gcd_xgcdRemainder`, `POLY.Polynomial.IsXgcdLength.xgcdRemainder_eq`: the gcd
  invariants.
* `POLY.Polynomial.IsXgcdLength.degree_xgcdCofactorLeft`,
  `POLY.Polynomial.IsXgcdLength.degree_xgcdCofactorRight`: the cofactor degrees.
* `POLY.Polynomial.IsXgcdLength.sum_natDegree_xgcdQuotient`: the sum of the quotient degrees.

## References

* J. von zur Gathen, J. Gerhard, *Modern Computer Algebra*, 3rd ed., Algorithm 3.6, p. 48,
  Lemma 3.8, p. 49, Corollary 3.9, p. 51, Lemma 3.10 and Theorem 3.11, p. 52.
* V. V. Prasolov, *Polynomials*, §2.1.1, p. 47.
-/

public section

open Polynomial

namespace POLY

namespace Polynomial

variable {F : Type*} [Field F]

/-- The state of the extended Euclidean algorithm at index `i`: the pair of triples
`((rᵢ, sᵢ, tᵢ), (rᵢ₊₁, sᵢ₊₁, tᵢ₊₁))`. -/
noncomputable def xgcdState (f g : F[X]) :
    ℕ → (F[X] × F[X] × F[X]) × (F[X] × F[X] × F[X])
  | 0 => ((f, 1, 0), (g, 0, 1))
  | i + 1 =>
    let p := xgcdState f g i
    (p.2, (p.1.1 % p.2.1, p.1.2.1 - p.1.1 / p.2.1 * p.2.2.1, p.1.2.2 - p.1.1 / p.2.1 * p.2.2.2))

/-- The remainder `rᵢ` of the Euclidean algorithm: `r₀ = f`, `r₁ = g`, `rᵢ₊₂ = rᵢ mod rᵢ₊₁`. -/
noncomputable def xgcdRemainder (f g : F[X]) (i : ℕ) : F[X] := (xgcdState f g i).1.1

/-- The cofactor `sᵢ` of `f`: `s₀ = 1`, `s₁ = 0`, `sᵢ₊₂ = sᵢ - qᵢ₊₁ sᵢ₊₁`. -/
noncomputable def xgcdCofactorLeft (f g : F[X]) (i : ℕ) : F[X] := (xgcdState f g i).1.2.1

/-- The cofactor `tᵢ` of `g`: `t₀ = 0`, `t₁ = 1`, `tᵢ₊₂ = tᵢ - qᵢ₊₁ tᵢ₊₁`. -/
noncomputable def xgcdCofactorRight (f g : F[X]) (i : ℕ) : F[X] := (xgcdState f g i).1.2.2

/-- The quotient `qᵢ = rᵢ₋₁ div rᵢ` (meaningful for `i ≥ 1`). -/
noncomputable def xgcdQuotient (f g : F[X]) (i : ℕ) : F[X] :=
  xgcdRemainder f g (i - 1) / xgcdRemainder f g i

/-- `ℓ` is the length of the Euclidean remainder sequence of `f` and `g`: the remainders
`r₀, …, r_ℓ` are nonzero and `r_ℓ₊₁ = 0`. -/
def IsXgcdLength (f g : F[X]) (ℓ : ℕ) : Prop :=
  (∀ i ≤ ℓ, xgcdRemainder f g i ≠ 0) ∧ xgcdRemainder f g (ℓ + 1) = 0

/-- Unfolding `IsXgcdLength`. -/
theorem isXgcdLength_iff {f g : F[X]} {ℓ : ℕ} :
    IsXgcdLength f g ℓ ↔ (∀ i ≤ ℓ, xgcdRemainder f g i ≠ 0) ∧ xgcdRemainder f g (ℓ + 1) = 0 :=
  Iff.rfl

/-- The state at index `i + 1` begins with the second triple of the state at index `i`. -/
theorem xgcdState_succ_fst (f g : F[X]) (i : ℕ) :
    (xgcdState f g (i + 1)).1 = (xgcdState f g i).2 := by
  rw [xgcdState]

/-- `r₀ = f`. -/
@[simp]
theorem xgcdRemainder_zero (f g : F[X]) : xgcdRemainder f g 0 = f := by
  rw [xgcdRemainder, xgcdState]

/-- `r₁ = g`. -/
@[simp]
theorem xgcdRemainder_one (f g : F[X]) : xgcdRemainder f g 1 = g := by
  rw [xgcdRemainder, xgcdState_succ_fst, xgcdState]

/-- `s₀ = 1`. -/
@[simp]
theorem xgcdCofactorLeft_zero (f g : F[X]) : xgcdCofactorLeft f g 0 = 1 := by
  rw [xgcdCofactorLeft, xgcdState]

/-- `s₁ = 0`. -/
@[simp]
theorem xgcdCofactorLeft_one (f g : F[X]) : xgcdCofactorLeft f g 1 = 0 := by
  rw [xgcdCofactorLeft, xgcdState_succ_fst, xgcdState]

/-- `t₀ = 0`. -/
@[simp]
theorem xgcdCofactorRight_zero (f g : F[X]) : xgcdCofactorRight f g 0 = 0 := by
  rw [xgcdCofactorRight, xgcdState]

/-- `t₁ = 1`. -/
@[simp]
theorem xgcdCofactorRight_one (f g : F[X]) : xgcdCofactorRight f g 1 = 1 := by
  rw [xgcdCofactorRight, xgcdState_succ_fst, xgcdState]

/-- The second triple of the state at index `i` is `(rᵢ₊₁, sᵢ₊₁, tᵢ₊₁)`. -/
theorem xgcdState_snd (f g : F[X]) (i : ℕ) :
    (xgcdState f g i).2 =
      (xgcdRemainder f g (i + 1), xgcdCofactorLeft f g (i + 1), xgcdCofactorRight f g (i + 1)) :=
  by rw [xgcdRemainder, xgcdCofactorLeft, xgcdCofactorRight, xgcdState_succ_fst]

/-- The first triple of the state at index `i` is `(rᵢ, sᵢ, tᵢ)`. -/
theorem xgcdState_fst (f g : F[X]) (i : ℕ) :
    (xgcdState f g i).1 = (xgcdRemainder f g i, xgcdCofactorLeft f g i, xgcdCofactorRight f g i) :=
  by rw [xgcdRemainder, xgcdCofactorLeft, xgcdCofactorRight]

/-- `qᵢ₊₁ = rᵢ div rᵢ₊₁`. -/
theorem xgcdQuotient_succ (f g : F[X]) (i : ℕ) :
    xgcdQuotient f g (i + 1) = xgcdRemainder f g i / xgcdRemainder f g (i + 1) := by
  rw [xgcdQuotient, Nat.add_sub_cancel]

/-- The remainder recursion `rᵢ₊₂ = rᵢ mod rᵢ₊₁`. -/
theorem xgcdRemainder_add_two (f g : F[X]) (i : ℕ) :
    xgcdRemainder f g (i + 2) = xgcdRemainder f g i % xgcdRemainder f g (i + 1) := by
  rw [xgcdRemainder, xgcdState_succ_fst, xgcdState, xgcdState_fst, xgcdState_snd]

/-- The cofactor recursion `sᵢ₊₂ = sᵢ - qᵢ₊₁ sᵢ₊₁`. -/
theorem xgcdCofactorLeft_add_two (f g : F[X]) (i : ℕ) :
    xgcdCofactorLeft f g (i + 2) =
      xgcdCofactorLeft f g i - xgcdQuotient f g (i + 1) * xgcdCofactorLeft f g (i + 1) := by
  rw [xgcdCofactorLeft, xgcdState_succ_fst, xgcdState, xgcdState_fst, xgcdState_snd,
    xgcdQuotient_succ]

/-- The cofactor recursion `tᵢ₊₂ = tᵢ - qᵢ₊₁ tᵢ₊₁`. -/
theorem xgcdCofactorRight_add_two (f g : F[X]) (i : ℕ) :
    xgcdCofactorRight f g (i + 2) =
      xgcdCofactorRight f g i - xgcdQuotient f g (i + 1) * xgcdCofactorRight f g (i + 1) := by
  rw [xgcdCofactorRight, xgcdState_succ_fst, xgcdState, xgcdState_fst, xgcdState_snd,
    xgcdQuotient_succ]

/-- The division step `rᵢ = qᵢ₊₁ rᵢ₊₁ + rᵢ₊₂`. -/
theorem xgcdRemainder_eq_add (f g : F[X]) (i : ℕ) :
    xgcdRemainder f g i =
      xgcdQuotient f g (i + 1) * xgcdRemainder f g (i + 1) + xgcdRemainder f g (i + 2) := by
  rw [xgcdRemainder_add_two, xgcdQuotient_succ, mul_comm, EuclideanDomain.div_add_mod]

/-- **Bézout invariant.** For every index `i`, `sᵢ f + tᵢ g = rᵢ`. (von zur Gathen–Gerhard,
Lemma 3.8, p. 49.) -/
theorem xgcdCofactorLeft_mul_add_xgcdCofactorRight_mul (f g : F[X]) (i : ℕ) :
    xgcdCofactorLeft f g i * f + xgcdCofactorRight f g i * g = xgcdRemainder f g i := by
  induction i using Nat.strong_induction_on with
  | _ i ih =>
    match i, ih with
    | 0, _ => simp
    | 1, _ => simp
    | i + 2, ih =>
      rw [xgcdCofactorLeft_add_two, xgcdCofactorRight_add_two, xgcdRemainder_add_two,
        EuclideanDomain.mod_eq_sub_mul_div, ← xgcdQuotient_succ, ← ih i (by omega),
        ← ih (i + 1) (by omega)]
      ring

/-- **Determinant invariant.** For every index `i`, `sᵢ tᵢ₊₁ - tᵢ sᵢ₊₁ = (-1)ⁱ`.
(von zur Gathen–Gerhard, Lemma 3.8, p. 49.) -/
theorem xgcdCofactor_det (f g : F[X]) (i : ℕ) :
    xgcdCofactorLeft f g i * xgcdCofactorRight f g (i + 1) -
      xgcdCofactorRight f g i * xgcdCofactorLeft f g (i + 1) = (-1) ^ i := by
  induction i with
  | zero => simp
  | succ i ih =>
    rw [xgcdCofactorLeft_add_two, xgcdCofactorRight_add_two, pow_succ, ← ih]
    ring

/-- **Decreasing degrees.** For `i ≥ 1`, if `rᵢ` and `rᵢ₊₁` are nonzero then
`deg rᵢ₊₁ < deg rᵢ`. (von zur Gathen–Gerhard, Algorithm 3.6, p. 48.) -/
theorem natDegree_xgcdRemainder_lt (f g : F[X]) {i : ℕ} (hi : 1 ≤ i)
    (h : xgcdRemainder f g i ≠ 0) (h' : xgcdRemainder f g (i + 1) ≠ 0) :
    (xgcdRemainder f g (i + 1)).natDegree < (xgcdRemainder f g i).natDegree := by
  obtain ⟨j, rfl⟩ : ∃ j, i = j + 1 := ⟨i - 1, by omega⟩
  rw [xgcdRemainder_add_two] at h' ⊢
  exact natDegree_lt_natDegree h' (degree_mod_lt _ h)

/-- **Gcd invariant.** For every index `i`, `gcd(rᵢ, rᵢ₊₁) = gcd(f, g)`, with the normalized gcd.
(von zur Gathen–Gerhard, Lemma 3.8, p. 49.) -/
theorem gcd_xgcdRemainder [DecidableEq F] (f g : F[X]) (i : ℕ) :
    gcd (xgcdRemainder f g i) (xgcdRemainder f g (i + 1)) = gcd f g := by
  induction i with
  | zero => simp
  | succ i ih =>
    rw [← ih, xgcdRemainder_add_two, gcd_comm (xgcdRemainder f g i)]
    refine gcd_eq_of_dvd_sub_right ⟨-(xgcdRemainder f g i / xgcdRemainder f g (i + 1)), ?_⟩
    rw [EuclideanDomain.mod_eq_sub_mul_div]
    ring

/-- If the remainders `r₁, …, r_k` (with `k ≥ 1`) are nonzero, then
`deg r_k + (k - 1) ≤ deg g`. -/
theorem natDegree_xgcdRemainder_add_le (f g : F[X]) {k : ℕ} (hk : 1 ≤ k)
    (h : ∀ i, 1 ≤ i → i ≤ k → xgcdRemainder f g i ≠ 0) :
    (xgcdRemainder f g k).natDegree + (k - 1) ≤ g.natDegree := by
  induction k with
  | zero => omega
  | succ k ih =>
    rcases Nat.eq_zero_or_pos k with rfl | hk0
    · simp
    have h1 := ih hk0 fun i hi hik ↦ h i hi (by omega)
    have h2 := natDegree_xgcdRemainder_lt f g hk0 (h k hk0 (by omega)) (h (k + 1) hk le_rfl)
    omega

/-- The Euclidean remainder sequence of `f ≠ 0` and `g` terminates: it has a length `ℓ`.
(von zur Gathen–Gerhard, Corollary 3.9, p. 51.) -/
theorem exists_isXgcdLength {f : F[X]} (hf : f ≠ 0) (g : F[X]) : ∃ ℓ, IsXgcdLength f g ℓ := by
  classical
  have hex : ∃ i, xgcdRemainder f g (i + 1) = 0 := by
    by_contra! hne
    have := natDegree_xgcdRemainder_add_le f g (k := g.natDegree + 2) (by omega)
      fun i hi _ ↦ by simpa [Nat.sub_add_cancel hi] using hne (i - 1)
    omega
  refine ⟨Nat.find hex, fun i hi ↦ ?_, Nat.find_spec hex⟩
  rcases i with _ | i
  · simpa using hf
  · exact Nat.find_min hex (by omega)

/-- The length of the Euclidean remainder sequence is unique. -/
theorem IsXgcdLength.unique {f g : F[X]} {ℓ ℓ' : ℕ} (h : IsXgcdLength f g ℓ)
    (h' : IsXgcdLength f g ℓ') : ℓ = ℓ' := by
  by_contra hne
  rcases Nat.lt_or_gt_of_ne hne with hlt | hlt
  · exact h'.1 (ℓ + 1) hlt h.2
  · exact h.1 (ℓ' + 1) hlt h'.2

/-- **Length bound.** If `ℓ` is the length of the Euclidean remainder sequence of `f`
and `g`, then `ℓ ≤ deg g + 1`. (von zur Gathen–Gerhard, Corollary 3.9, p. 51.) -/
theorem IsXgcdLength.le {f g : F[X]} {ℓ : ℕ} (h : IsXgcdLength f g ℓ) :
    ℓ ≤ g.natDegree + 1 := by
  rcases Nat.eq_zero_or_pos ℓ with rfl | hℓ
  · omega
  have := natDegree_xgcdRemainder_add_le f g hℓ fun i _ hi ↦ h.1 i hi
  omega

/-- Along the Euclidean remainder sequence, `deg rᵢ ≤ deg g` for `1 ≤ i ≤ ℓ`. -/
theorem IsXgcdLength.natDegree_xgcdRemainder_le {f g : F[X]} {ℓ : ℕ} (h : IsXgcdLength f g ℓ)
    {i : ℕ} (hi : 1 ≤ i) (hiℓ : i ≤ ℓ) : (xgcdRemainder f g i).natDegree ≤ g.natDegree := by
  have := natDegree_xgcdRemainder_add_le f g hi fun j _ hj ↦ h.1 j (by omega)
  omega

/-- Along the Euclidean remainder sequence, `deg rᵢ₊₁ < deg rᵢ` for `1 ≤ i < ℓ`. -/
theorem IsXgcdLength.natDegree_xgcdRemainder_lt {f g : F[X]} {ℓ : ℕ} (h : IsXgcdLength f g ℓ)
    {i : ℕ} (hi : 1 ≤ i) (hiℓ : i < ℓ) :
    (xgcdRemainder f g (i + 1)).natDegree < (xgcdRemainder f g i).natDegree :=
  Polynomial.natDegree_xgcdRemainder_lt f g hi (h.1 i hiℓ.le) (h.1 (i + 1) hiℓ)

/-- If `deg g ≤ deg f`, then `deg rᵢ₊₁ ≤ deg rᵢ` for `i < ℓ`. -/
theorem IsXgcdLength.natDegree_xgcdRemainder_succ_le {f g : F[X]} {ℓ : ℕ}
    (h : IsXgcdLength f g ℓ) (hfg : g.natDegree ≤ f.natDegree) {i : ℕ} (hiℓ : i + 1 ≤ ℓ) :
    (xgcdRemainder f g (i + 1)).natDegree ≤ (xgcdRemainder f g i).natDegree := by
  rcases i with _ | i
  · simpa using hfg
  exact (h.natDegree_xgcdRemainder_lt (by omega) (by omega)).le

/-- If `deg g ≤ deg f`, then `deg rᵢ ≤ deg f` for `i ≤ ℓ`. -/
theorem IsXgcdLength.natDegree_xgcdRemainder_le_left {f g : F[X]} {ℓ : ℕ}
    (h : IsXgcdLength f g ℓ) (hfg : g.natDegree ≤ f.natDegree) {i : ℕ} (hiℓ : i ≤ ℓ) :
    (xgcdRemainder f g i).natDegree ≤ f.natDegree := by
  rcases i with _ | i
  · simp
  exact (h.natDegree_xgcdRemainder_le (by omega) hiℓ).trans hfg

/-- **The last remainder.** If `ℓ` is the length of the Euclidean remainder sequence of `f` and
`g`, then `r_ℓ` is the nonzero scalar `lc(r_ℓ)` times the monic `gcd(f, g)`.
(von zur Gathen–Gerhard, Lemma 3.8, p. 49.) -/
theorem IsXgcdLength.xgcdRemainder_eq [DecidableEq F] {f g : F[X]} {ℓ : ℕ}
    (h : IsXgcdLength f g ℓ) :
    xgcdRemainder f g ℓ = C (xgcdRemainder f g ℓ).leadingCoeff * gcd f g := by
  rw [← gcd_xgcdRemainder f g ℓ, h.2, gcd_zero_right, leadingCoeff_mul_normalize]

/-- If `p, q ≠ 0` and `deg q ≤ deg p`, then the quotient `p / q` is nonzero of degree
`deg p - deg q`. -/
theorem natDegree_div_eq {p q : F[X]} (hp : p ≠ 0) (hq : q ≠ 0)
    (h : q.natDegree ≤ p.natDegree) :
    p / q ≠ 0 ∧ (p / q).natDegree = p.natDegree - q.natDegree := by
  have hdeg : q.degree ≤ p.degree := by
    rw [degree_eq_natDegree hp, degree_eq_natDegree hq]
    exact_mod_cast h
  have hne : p / q ≠ 0 := fun h0 ↦ ((Polynomial.div_eq_zero_iff hq).mp h0).not_ge hdeg
  refine ⟨hne, ?_⟩
  have h2 := degree_add_div hq hdeg
  rw [degree_eq_natDegree hp, degree_eq_natDegree hq, degree_eq_natDegree hne] at h2
  have h3 : q.natDegree + (p / q).natDegree = p.natDegree := by exact_mod_cast h2
  omega

/-- One step of the cofactor recursion: if `deg v = N - b`, `q ≠ 0` with `deg q = b - c`,
`c ≤ b ≤ N` and `deg u < N - c`, then `deg (u - q v) = N - c`. -/
theorem degree_sub_mul_eq {u v q : F[X]} {N b c : ℕ} (hv : v.degree = ((N - b : ℕ) : WithBot ℕ))
    (hq : q ≠ 0) (hqd : q.natDegree = b - c) (hcb : c ≤ b) (hbN : b ≤ N)
    (hu : u.degree < ((N - c : ℕ) : WithBot ℕ)) :
    (u - q * v).degree = ((N - c : ℕ) : WithBot ℕ) := by
  have hqv : (q * v).degree = ((N - c : ℕ) : WithBot ℕ) := by
    rw [degree_mul, hv, degree_eq_natDegree hq, hqd, ← Nat.cast_add]
    congr 1
    omega
  rw [degree_sub_eq_right_of_degree_lt (hqv ▸ hu), hqv]

/-- **Degrees of the cofactors `sᵢ`.** Let `ℓ` be the length of the Euclidean remainder sequence
of `f` and `g`. For `2 ≤ i ≤ ℓ + 1`, `deg sᵢ = deg g - deg rᵢ₋₁` (in particular `sᵢ ≠ 0`); here
`deg rᵢ₋₁ ≤ deg g`, and the hypothesis `deg g ≤ deg f` of the source is not needed.
(von zur Gathen–Gerhard, Lemma 3.10, p. 52.) -/
theorem IsXgcdLength.degree_xgcdCofactorLeft {f g : F[X]} {ℓ : ℕ} (h : IsXgcdLength f g ℓ)
    {i : ℕ} (hi : 2 ≤ i) (hiℓ : i ≤ ℓ + 1) :
    (xgcdCofactorLeft f g i).degree =
      ((g.natDegree - (xgcdRemainder f g (i - 1)).natDegree : ℕ) : WithBot ℕ) := by
  induction i using Nat.strong_induction_on with
  | _ i ih =>
    match i, ih with
    | 0, _ | 1, _ => omega
    | 2, _ => simp [xgcdCofactorLeft_add_two f g 0]
    | k + 3, ih =>
      have hk1 := h.1 (k + 1) (by omega)
      have hk2 := h.1 (k + 2) (by omega)
      have hlt := h.natDegree_xgcdRemainder_lt (i := k + 1) (by omega) (by omega)
      have hle := h.natDegree_xgcdRemainder_le (i := k + 1) (by omega) (by omega)
      obtain ⟨hq, hqd⟩ := natDegree_div_eq hk1 hk2 hlt.le
      rw [xgcdCofactorLeft_add_two, xgcdQuotient_succ]
      refine degree_sub_mul_eq (ih (k + 2) (by omega) (by omega) (by omega)) hq hqd hlt.le hle ?_
      rcases k with _ | k
      · simp
      have e1 : k + 2 - 1 = k + 1 := rfl
      have e2 : k + 1 + 3 - 1 = k + 1 + 1 + 1 := rfl
      have a1 := h.natDegree_xgcdRemainder_lt (i := k + 1) (by omega) (by omega)
      have a2 := h.natDegree_xgcdRemainder_le (i := k + 1) (by omega) (by omega)
      rw [ih (k + 2) (by omega) (by omega) (by omega), e1, e2]
      exact_mod_cast (by omega : g.natDegree - (xgcdRemainder f g (k + 1)).natDegree <
        g.natDegree - (xgcdRemainder f g (k + 1 + 1 + 1)).natDegree)

/-- **Degrees of the cofactors `tᵢ`.** Let `deg g ≤ deg f`, and let `ℓ` be
the length of their Euclidean remainder sequence. For `1 ≤ i ≤ ℓ + 1`,
`deg tᵢ = deg f - deg rᵢ₋₁` (in particular `tᵢ ≠ 0`). (von zur Gathen–Gerhard, Lemma 3.10,
p. 52.) -/
theorem IsXgcdLength.degree_xgcdCofactorRight {f g : F[X]} {ℓ : ℕ} (h : IsXgcdLength f g ℓ)
    (hfg : g.natDegree ≤ f.natDegree) {i : ℕ} (hi : 1 ≤ i) (hiℓ : i ≤ ℓ + 1) :
    (xgcdCofactorRight f g i).degree =
      ((f.natDegree - (xgcdRemainder f g (i - 1)).natDegree : ℕ) : WithBot ℕ) := by
  induction i using Nat.strong_induction_on with
  | _ i ih =>
    match i, ih with
    | 0, _ => omega
    | 1, _ => simp
    | k + 2, ih =>
      have hk0 := h.1 k (by omega)
      have hk1 := h.1 (k + 1) (by omega)
      have hdec := h.natDegree_xgcdRemainder_succ_le hfg (i := k) (by omega)
      have hkf := h.natDegree_xgcdRemainder_le_left hfg (i := k) (by omega)
      obtain ⟨hq, hqd⟩ := natDegree_div_eq hk0 hk1 hdec
      rw [xgcdCofactorRight_add_two, xgcdQuotient_succ]
      refine degree_sub_mul_eq (ih (k + 1) (by omega) (by omega) (by omega)) hq hqd hdec hkf ?_
      rcases k with _ | k
      · simp
      have e1 : k + 1 + 2 - 1 = k + 1 + 1 := rfl
      have a1 := h.natDegree_xgcdRemainder_lt (i := k + 1) (by omega) (by omega)
      have a2 := h.natDegree_xgcdRemainder_succ_le hfg (i := k) (by omega)
      have a3 := h.natDegree_xgcdRemainder_le_left hfg (i := k) (by omega)
      rw [ih (k + 1) (by omega) (by omega) (by omega), Nat.add_sub_cancel, e1]
      exact_mod_cast (by omega : f.natDegree - (xgcdRemainder f g k).natDegree <
        f.natDegree - (xgcdRemainder f g (k + 1 + 1)).natDegree)

/-- **Sum of the quotient degrees.** Let `deg g ≤ deg f`, and let `ℓ` be the
length of their Euclidean remainder sequence. Then
`∑_{i=1}^{ℓ} (deg qᵢ + 1) = deg f - deg r_ℓ + ℓ`, and this is at most `deg f + deg g + 1`; this is
the count underlying the bound `O(nm)` on the number of operations.
(von zur Gathen–Gerhard, Theorem 3.11, p. 52.) -/
theorem IsXgcdLength.sum_natDegree_xgcdQuotient {f g : F[X]} {ℓ : ℕ} (h : IsXgcdLength f g ℓ)
    (hfg : g.natDegree ≤ f.natDegree) :
    ∑ i ∈ Finset.Icc 1 ℓ, ((xgcdQuotient f g i).natDegree + 1) =
        f.natDegree - (xgcdRemainder f g ℓ).natDegree + ℓ ∧
      f.natDegree - (xgcdRemainder f g ℓ).natDegree + ℓ ≤ f.natDegree + g.natDegree + 1 := by
  refine ⟨?_, by have := h.le; omega⟩
  suffices ∀ L ≤ ℓ, ∑ i ∈ Finset.Icc 1 L, ((xgcdQuotient f g i).natDegree + 1) =
      f.natDegree - (xgcdRemainder f g L).natDegree + L ∧
        (xgcdRemainder f g L).natDegree ≤ f.natDegree from (this ℓ le_rfl).1
  intro L hL
  induction L with
  | zero => simp
  | succ L ih =>
    obtain ⟨ih1, ih2⟩ := ih (by omega)
    have hdec := h.natDegree_xgcdRemainder_succ_le hfg (i := L) hL
    obtain ⟨-, hqd⟩ := natDegree_div_eq (h.1 L (by omega)) (h.1 (L + 1) hL) hdec
    rw [Finset.sum_Icc_succ_top (by omega), ih1, xgcdQuotient_succ, hqd]
    omega

end Polynomial

end POLY
