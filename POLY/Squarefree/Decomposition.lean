/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import Mathlib.Algebra.Squarefree.Basic
public import Mathlib.RingTheory.Polynomial.Content

/-!
# Squarefree decomposition and Yun's algorithm

Let `F` be a field. Every monic `f ∈ F[X]` can be written uniquely as `f = g₁ g₂² ⋯ gₘᵐ` with
`g₁, …, gₘ` monic, squarefree and pairwise coprime and `gₘ ≠ 1`; here `gᵢ` is the product of the
monic irreducible factors of `f` of multiplicity exactly `i`. This file defines `gᵢ` as
`POLY.Polynomial.squarefreeFactor f i` and states (synopsis item 3.7):

* existence: `f = ∏_{1 ≤ i ≤ deg f} gᵢⁱ`, with `gᵢ` monic, squarefree, pairwise coprime, and
  `gᵢ = 1` for `i > deg f`;
* uniqueness: any decomposition with these properties consists of the `gᵢ`;
* in characteristic `0`: `gcd(f, f') = g₂ g₃² ⋯ gₘ^(m-1)` and `f / gcd(f, f') = g₁ ⋯ gₘ`;
* correctness of **Yun's algorithm**: with `u = gcd(f, f')`, `v₁ = f / u`, `w₁ = f' / u` and, for
  `i ≥ 1`, `gᵢ = gcd(vᵢ, wᵢ - vᵢ')`, `vᵢ₊₁ = vᵢ / gᵢ`, `wᵢ₊₁ = (wᵢ - vᵢ') / gᵢ`, the computed
  `gᵢ` are the squarefree factors, through the invariants `vᵢ = gᵢ ⋯ gₘ` and
  `wᵢ - vᵢ' = ∑_{j ≥ i} (j - i) gⱼ' ∏_{k ≥ i, k ≠ j} gₖ`.

The last invariant is the identity `wᵢ - vᵢ' = gᵢ (vᵢ / gᵢ) ∑_{j ≥ i} (j - i) gⱼ' / gⱼ` of the
synopsis with the denominators cleared. The number of operations is not formalized. Here `gcd`
is the normalized (monic) gcd of `F[X]` and `/` is polynomial division.

## Main definitions

* `POLY.Polynomial.squarefreeFactor f i`: the product of the monic irreducible factors of `f`
  of multiplicity exactly `i`.
* `POLY.Polynomial.yunState`, `POLY.Polynomial.yunV`, `POLY.Polynomial.yunW`,
  `POLY.Polynomial.yunFactor`: the sequences `vᵢ`, `wᵢ`, `gᵢ` of Yun's algorithm.

## Main results

* `POLY.Polynomial.prod_squarefreeFactor_pow`: `f = ∏ gᵢⁱ` for monic `f`.
* `POLY.Polynomial.squarefreeFactor_eq_of_prod_pow_eq`: uniqueness of the decomposition.
* `POLY.Polynomial.gcd_derivative_eq_prod_squarefreeFactor_pow`: `gcd(f, f') = ∏ gᵢ^(i-1)`.
* `POLY.Polynomial.div_gcd_derivative_eq_prod_squarefreeFactor`: `f / gcd(f, f') = ∏ gᵢ`.
* `POLY.Polynomial.yunFactor_eq_squarefreeFactor`: Yun's algorithm computes the `gᵢ`.

## References

* J. von zur Gathen, J. Gerhard, *Modern Computer Algebra*, 3rd ed., Algorithm 14.19 and
  Theorem 14.20, p. 394, Algorithm 14.21 and Lemma 14.22, p. 395, Theorem 14.23, p. 396.
* F. Winkler, *Polynomial Algorithms in Computer Algebra*, §4.4, p. 102.
* M. Mignotte, *Mathematics for Computer Algebra*, Ch. 6, §3, pp. 245–246.
-/

public section

open Polynomial UniqueFactorizationMonoid

namespace POLY

namespace Polynomial

variable {F : Type*} [Field F] [DecidableEq F]

/-- The `i`-th **squarefree factor** of `f`: the product of the distinct monic irreducible
factors of `f` whose multiplicity in `f` is exactly `i`. It is `1` for `i = 0` and for `i` larger
than every multiplicity. -/
noncomputable def squarefreeFactor (f : F[X]) (i : ℕ) : F[X] :=
  ∏ p ∈ (normalizedFactors f).toFinset with (normalizedFactors f).count p = i, p

/-- Unfolding `squarefreeFactor`. -/
theorem squarefreeFactor_def (f : F[X]) (i : ℕ) :
    squarefreeFactor f i =
      ∏ p ∈ (normalizedFactors f).toFinset with (normalizedFactors f).count p = i, p := by
  rw [squarefreeFactor]

/-- The squarefree factor of index `0` is `1`. -/
@[simp]
theorem squarefreeFactor_zero (f : F[X]) : squarefreeFactor f 0 = 1 := by
  rw [squarefreeFactor_def, Finset.prod_eq_one]
  intro p hp
  simp only [Finset.mem_filter, Multiset.mem_toFinset] at hp
  exact absurd hp.2 (Multiset.count_ne_zero.mpr hp.1)

/-- Each squarefree factor is monic. (von zur Gathen–Gerhard, Theorem 14.23, p. 396.) -/
theorem monic_squarefreeFactor (f : F[X]) (i : ℕ) : (squarefreeFactor f i).Monic := by
  rcases eq_or_ne f 0 with rfl | hf
  · simp [squarefreeFactor_def]
  rw [squarefreeFactor_def]
  refine monic_prod_of_monic _ _ fun p hp ↦ ?_
  simp only [Finset.mem_filter, Multiset.mem_toFinset] at hp
  exact ((Polynomial.mem_normalizedFactors_iff hf).mp hp.1).2.1

/-- Each squarefree factor is squarefree. (von zur Gathen–Gerhard, Theorem 14.23, p. 396.) -/
theorem squarefree_squarefreeFactor (f : F[X]) (i : ℕ) : Squarefree (squarefreeFactor f i) := by
  sorry

/-- Squarefree factors of distinct indices are coprime. (von zur Gathen–Gerhard, Theorem 14.23,
p. 396.) -/
theorem isCoprime_squarefreeFactor (f : F[X]) {i j : ℕ} (hij : i ≠ j) :
    IsCoprime (squarefreeFactor f i) (squarefreeFactor f j) := by
  sorry

/-- The squarefree factors of `f` of index larger than `deg f` are `1`. -/
theorem squarefreeFactor_eq_one_of_natDegree_lt {f : F[X]} {i : ℕ}
    (hi : f.natDegree < i) : squarefreeFactor f i = 1 := by
  sorry

/-- **Existence of the squarefree decomposition.** A monic polynomial `f` over a field is
`f = ∏_{1 ≤ i ≤ deg f} gᵢⁱ` with `gᵢ` its squarefree factors. (von zur Gathen–Gerhard,
Theorem 14.23, p. 396; Winkler, §4.4, p. 102.) -/
theorem prod_squarefreeFactor_pow {f : F[X]} (hf : f.Monic) :
    ∏ i ∈ Finset.Icc 1 f.natDegree, squarefreeFactor f i ^ i = f := by
  sorry

/-- **Uniqueness of the squarefree decomposition.** If `f = ∏_{1 ≤ i ≤ m} gᵢⁱ` with
`g₁, …, gₘ` monic, squarefree and pairwise coprime, then `gᵢ` is the `i`-th squarefree factor of
`f` for `1 ≤ i ≤ m`, and the squarefree factors of index `i > m` are `1`. (von zur
Gathen–Gerhard, Theorem 14.23, p. 396.) -/
theorem squarefreeFactor_eq_of_prod_pow_eq {f : F[X]} {m : ℕ} {g : ℕ → F[X]}
    (hmonic : ∀ i ∈ Finset.Icc 1 m, (g i).Monic)
    (hsq : ∀ i ∈ Finset.Icc 1 m, Squarefree (g i))
    (hcop : ∀ i ∈ Finset.Icc 1 m, ∀ j ∈ Finset.Icc 1 m, i ≠ j → IsCoprime (g i) (g j))
    (hf : ∏ i ∈ Finset.Icc 1 m, g i ^ i = f) {i : ℕ} (hi : 1 ≤ i) :
    squarefreeFactor f i = if i ≤ m then g i else 1 := by
  sorry

/-- **The gcd of `f` and `f'`.** Over a field of characteristic `0`, a monic `f` with squarefree
factors `gᵢ` satisfies `gcd(f, f') = ∏_{1 ≤ i ≤ deg f} gᵢ^(i-1)`. (von zur Gathen–Gerhard,
Theorem 14.20, p. 394, and Lemma 14.22, p. 395.) -/
theorem gcd_derivative_eq_prod_squarefreeFactor_pow [CharZero F] {f : F[X]} (hf : f.Monic) :
    gcd f (derivative f) = ∏ i ∈ Finset.Icc 1 f.natDegree, squarefreeFactor f i ^ (i - 1) := by
  sorry

/-- **The squarefree part.** Over a field of characteristic `0`, a monic `f` satisfies
`f / gcd(f, f') = ∏_{1 ≤ i ≤ deg f} gᵢ`, the product of the distinct monic irreducible factors
of `f`. (von zur Gathen–Gerhard, Theorem 14.20, p. 394.) -/
theorem div_gcd_derivative_eq_prod_squarefreeFactor [CharZero F] {f : F[X]} (hf : f.Monic) :
    f / gcd f (derivative f) = ∏ i ∈ Finset.Icc 1 f.natDegree, squarefreeFactor f i := by
  sorry

/-- The state of **Yun's algorithm**: `yunState f k = (vₖ₊₁, wₖ₊₁)`, where `u = gcd(f, f')`,
`v₁ = f / u`, `w₁ = f' / u`, and `vᵢ₊₁ = vᵢ / gᵢ`, `wᵢ₊₁ = (wᵢ - vᵢ') / gᵢ` with
`gᵢ = gcd(vᵢ, wᵢ - vᵢ')`. -/
noncomputable def yunState (f : F[X]) : ℕ → F[X] × F[X]
  | 0 => (f / gcd f (derivative f), derivative f / gcd f (derivative f))
  | k + 1 =>
    let p := yunState f k
    (p.1 / gcd p.1 (p.2 - derivative p.1),
      (p.2 - derivative p.1) / gcd p.1 (p.2 - derivative p.1))

/-- The polynomial `vᵢ` of Yun's algorithm, for `i ≥ 1`. -/
noncomputable def yunV (f : F[X]) (i : ℕ) : F[X] := (yunState f (i - 1)).1

/-- The polynomial `wᵢ` of Yun's algorithm, for `i ≥ 1`. -/
noncomputable def yunW (f : F[X]) (i : ℕ) : F[X] := (yunState f (i - 1)).2

/-- The factor `gᵢ = gcd(vᵢ, wᵢ - vᵢ')` computed by Yun's algorithm, for `i ≥ 1`. -/
noncomputable def yunFactor (f : F[X]) (i : ℕ) : F[X] :=
  gcd (yunV f i) (yunW f i - derivative (yunV f i))

/-- `v₁ = f / gcd(f, f')`. -/
theorem yunV_one (f : F[X]) : yunV f 1 = f / gcd f (derivative f) := by
  rw [yunV, Nat.sub_self, yunState]

/-- `w₁ = f' / gcd(f, f')`. -/
theorem yunW_one (f : F[X]) : yunW f 1 = derivative f / gcd f (derivative f) := by
  rw [yunW, Nat.sub_self, yunState]

/-- `gᵢ = gcd(vᵢ, wᵢ - vᵢ')`. -/
theorem yunFactor_def (f : F[X]) (i : ℕ) :
    yunFactor f i = gcd (yunV f i) (yunW f i - derivative (yunV f i)) := by
  rw [yunFactor]

/-- The recursion `vᵢ₊₁ = vᵢ / gᵢ` for `i ≥ 1`. -/
theorem yunV_succ (f : F[X]) {i : ℕ} (hi : 1 ≤ i) :
    yunV f (i + 1) = yunV f i / yunFactor f i := by
  obtain ⟨k, rfl⟩ : ∃ k, i = k + 1 := ⟨i - 1, by omega⟩
  rw [yunV, Nat.add_sub_cancel, yunState, yunFactor_def, yunV, yunW, Nat.add_sub_cancel]

/-- The recursion `wᵢ₊₁ = (wᵢ - vᵢ') / gᵢ` for `i ≥ 1`. -/
theorem yunW_succ (f : F[X]) {i : ℕ} (hi : 1 ≤ i) :
    yunW f (i + 1) = (yunW f i - derivative (yunV f i)) / yunFactor f i := by
  obtain ⟨k, rfl⟩ : ∃ k, i = k + 1 := ⟨i - 1, by omega⟩
  rw [yunW, Nat.add_sub_cancel, yunState, yunFactor_def, yunV, yunW, Nat.add_sub_cancel]

/-- **Yun's invariant for `vᵢ`.** Over a field of characteristic `0`, for monic `f` and `i ≥ 1`,
`vᵢ = ∏_{i ≤ j ≤ deg f} gⱼ`; in particular `vᵢ = 1` exactly from the first index beyond the
largest multiplicity on. (von zur Gathen–Gerhard, Lemma 14.22, p. 395.) -/
theorem yunV_eq_prod_squarefreeFactor [CharZero F] {f : F[X]} (hf : f.Monic) {i : ℕ}
    (hi : 1 ≤ i) : yunV f i = ∏ j ∈ Finset.Icc i f.natDegree, squarefreeFactor f j := by
  sorry

/-- **Yun's invariant for `wᵢ - vᵢ'`.** Over a field of characteristic `0`, for monic `f` and
`i ≥ 1`, `wᵢ - vᵢ' = ∑_{i ≤ j ≤ deg f} (j - i) gⱼ' ∏_{i ≤ k ≤ deg f, k ≠ j} gₖ`, that is,
`gᵢ (vᵢ / gᵢ) ∑_{j ≥ i} (j - i) gⱼ' / gⱼ` with denominators cleared. (von zur Gathen–Gerhard,
Lemma 14.22, p. 395.) -/
theorem yunW_sub_derivative_yunV [CharZero F] {f : F[X]} (hf : f.Monic) {i : ℕ} (hi : 1 ≤ i) :
    yunW f i - derivative (yunV f i) =
      ∑ j ∈ Finset.Icc i f.natDegree, ((j - i : ℕ) : F[X]) * derivative (squarefreeFactor f j) *
        ∏ k ∈ (Finset.Icc i f.natDegree).erase j, squarefreeFactor f k := by
  sorry

/-- **Correctness of Yun's algorithm.** Over a field of characteristic `0`, for monic `f` and
`i ≥ 1`, the factor `gᵢ = gcd(vᵢ, wᵢ - vᵢ')` computed by Yun's algorithm is the `i`-th
squarefree factor of `f`. (von zur Gathen–Gerhard, Algorithm 14.21 and Theorem 14.23,
pp. 395–396.) -/
theorem yunFactor_eq_squarefreeFactor [CharZero F] {f : F[X]} (hf : f.Monic) {i : ℕ}
    (hi : 1 ≤ i) : yunFactor f i = squarefreeFactor f i := by
  sorry

end Polynomial

end POLY
