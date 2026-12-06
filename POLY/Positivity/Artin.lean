/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import Mathlib.Basic.Real.Basic
public import Mathlib.FieldTheory.IsRealClosed.Basic
public import POLY.Positivity.Basic

/-!
# Hilbert's 17th problem: the theorems of Artin and Pfister

Artin's theorem (synopsis item 15.4) solves Hilbert's 17th problem: over a real closed field
`R`, every psd polynomial `f ∈ R[x₁, …, xₙ]` is a sum of squares of rational functions. More
generally, for a subfield `K ⊆ R` with the induced ordering and `f ∈ K[x]` psd on `Rⁿ`, `f` is a
sum `∑ cᵢ rᵢ²` with positive `cᵢ ∈ K` and `rᵢ ∈ K(x)`; for `K ⊆ ℝ` it suffices that `f ≥ 0`
on `Kⁿ`; and every rational function over `ℚ` that is nonnegative wherever defined on `ℚⁿ` is a
sum of squares in `ℚ(x)`.

Pfister's theorem (synopsis item 15.5) bounds the number of squares: every sum of squares in
`R(x₁, …, xₙ)` is a sum of `2ⁿ` squares. In every field the sums of `2ᵐ` squares are closed
under multiplication, and for a real field `F` the element `1 + x₁² + ⋯ + xₙ²` is not a sum of
`n` squares in `F(x₁, …, xₙ)`, so the Pythagoras number `p` of `R(x₁, …, xₙ)` satisfies
`n + 1 ≤ p ≤ 2ⁿ`.

The field of rational functions `K(x₁, …, xₙ)` is `FractionRing (MvPolynomial σ K)`.

## Main definitions

* `POLY.sumSquaresSet F k`: the elements of `F` that are sums of `k` squares.
* `POLY.pythagorasNumber F`: the least `k` such that every sum of squares is a sum of `k`
  squares (`0` if there is no such `k`).

## Main results

* `POLY.MvPolynomial.isSumSq_algebraMap_of_posSemidef`: Artin's theorem.
* `POLY.MvPolynomial.exists_sum_pos_mul_sq_of_nonneg`: Artin's theorem over a subfield.
* `POLY.MvPolynomial.exists_sum_pos_mul_sq_of_nonneg_real`: subfields of `ℝ`.
* `POLY.MvPolynomial.isSumSq_div_of_nonneg_rat`: rational functions over `ℚ`.
* `POLY.MvPolynomial.mem_sumSquaresSet_two_pow_of_isSumSq`: Pfister's theorem.
* `POLY.mul_mem_sumSquaresSet_two_pow`, `POLY.inv_mem_sumSquaresSet`: the nonzero sums of `2ᵐ`
  squares form a group.
* `POLY.MvPolynomial.one_add_sum_sq_notMem_sumSquaresSet`, and
  `POLY.MvPolynomial.pythagorasNumber_mem_Icc`: `n + 1 ≤ p(R(x₁, …, xₙ)) ≤ 2ⁿ`.

## References

* J. Bochnak, M. Coste, M.-F. Roy, *Real Algebraic Geometry*, Theorem 6.1.1, p. 103,
  Theorem 6.1.3, p. 104, Corollary 6.1.6, pp. 104–105, Remark 6.1.10, p. 106,
  Corollary 6.4.8, p. 117, Corollary 6.4.13, p. 118, Theorem 6.4.18, Corollary 6.4.19 and
  Remark 6.4.20, p. 121.
* A. Prestel, C. N. Delzell, *Positive Polynomials*, Theorem 2.1.12, p. 36, Theorem 3.4.8,
  p. 69.
* V. V. Prasolov, *Polynomials*, Theorems 7.2.10 and 7.2.11, pp. 268–269.
-/

public section

open MvPolynomial

namespace POLY

section SumSquares

variable (F : Type*) [CommSemiring F]

/-- The set of elements of `F` that are sums of `k` squares. -/
def sumSquaresSet (k : ℕ) : Set F :=
  {x | ∃ v : Fin k → F, x = ∑ i, v i ^ 2}

variable {F} in
theorem mem_sumSquaresSet {k : ℕ} {x : F} : x ∈ sumSquaresSet F k ↔ ∃ v : Fin k → F,
    x = ∑ i, v i ^ 2 :=
  Iff.rfl

/-- Sums of `k` squares are sums of `l` squares for `k ≤ l`. -/
theorem sumSquaresSet_mono {k l : ℕ} (h : k ≤ l) : sumSquaresSet F k ⊆ sumSquaresSet F l := by
  rintro x ⟨v, rfl⟩
  let w : ℕ → F := fun i => if hi : i < k then v ⟨i, hi⟩ else 0
  refine ⟨fun i => w i, ?_⟩
  have h1 : ∑ i : Fin k, v i ^ 2 = ∑ i ∈ Finset.range k, w i ^ 2 := by
    rw [← Fin.sum_univ_eq_sum_range (fun i => w i ^ 2)]
    simp [w]
  rw [h1, Fin.sum_univ_eq_sum_range (fun i => w i ^ 2)]
  refine Finset.sum_subset (Finset.range_subset_range.2 h) fun i _ hi => ?_
  simp [w, Finset.mem_range.not.1 hi]

/-- The *Pythagoras number* of `F`: the least `k` such that every sum of squares in `F` is a sum
of `k` squares, and `0` if there is no such `k`. -/
noncomputable def pythagorasNumber : ℕ :=
  sInf {k | ∀ x : F, IsSumSq x → x ∈ sumSquaresSet F k}

theorem pythagorasNumber_def :
    pythagorasNumber F = sInf {k | ∀ x : F, IsSumSq x → x ∈ sumSquaresSet F k} :=
  (rfl)

end SumSquares

section Pfister

variable {F : Type*} [Field F]

/-- **Multiplicativity of sums of `2ᵐ` squares (Pfister).** In every field, the product of two
sums of `2ᵐ` squares is a sum of `2ᵐ` squares (Bochnak–Coste–Roy, Corollary 6.4.13, p. 118).
With `inv_mem_sumSquaresSet` this says that the nonzero sums of `2ᵐ` squares form a
multiplicative group. -/
theorem mul_mem_sumSquaresSet_two_pow {m : ℕ} {x y : F} (hx : x ∈ sumSquaresSet F (2 ^ m))
    (hy : y ∈ sumSquaresSet F (2 ^ m)) : x * y ∈ sumSquaresSet F (2 ^ m) := by
  sorry

/-- The inverse of a sum of `k` squares in a field is a sum of `k` squares:
`x⁻¹ = ∑ (vᵢ x⁻¹)²` when `x = ∑ vᵢ²`. -/
theorem inv_mem_sumSquaresSet {k : ℕ} {x : F} (hx : x ∈ sumSquaresSet F k) :
    x⁻¹ ∈ sumSquaresSet F k := by
  obtain ⟨v, rfl⟩ := hx
  refine ⟨fun i => v i * (∑ j, v j ^ 2)⁻¹, ?_⟩
  simp only [mul_pow, ← Finset.sum_mul]
  rcases eq_or_ne (∑ j, v j ^ 2) 0 with h | h
  · simp [h]
  · rw [pow_two, ← mul_assoc, mul_inv_cancel₀ h, one_mul]

end Pfister

namespace MvPolynomial

variable {σ R : Type*} [Field R] [LinearOrder R] [IsStrictOrderedRing R] [IsRealClosed R]

/-- **Artin's theorem (Hilbert's 17th problem).** Over a real closed field `R`, every psd
polynomial `f ∈ R[x]` is a sum of squares of rational functions in `R(x)` (Bochnak–Coste–Roy,
Theorem 6.1.1, p. 103; Prestel–Delzell, Theorem 2.1.12, p. 36). -/
theorem isSumSq_algebraMap_of_posSemidef {f : MvPolynomial σ R} (hf : PosSemidef f) :
    IsSumSq (algebraMap (MvPolynomial σ R) (FractionRing (MvPolynomial σ R)) f) := by
  sorry

/-- **Artin's theorem over a subfield.** Let `K` be a subfield of a real closed field `R`, with
the induced ordering, and let `f ∈ K[x]` be psd on `Rⁿ`. Then `f = ∑ cᵢ rᵢ²` with positive
`cᵢ ∈ K` and rational functions `rᵢ ∈ K(x)` (Bochnak–Coste–Roy, Theorem 6.1.3, p. 104). -/
theorem exists_sum_pos_mul_sq_of_nonneg (K : Subfield R) {f : MvPolynomial σ K}
    (hf : ∀ a : σ → R, 0 ≤ eval₂ K.subtype a f) :
    ∃ l : List (K × FractionRing (MvPolynomial σ K)), (∀ p ∈ l, 0 < p.1) ∧
      algebraMap _ (FractionRing (MvPolynomial σ K)) f =
        (l.map fun p => algebraMap K _ p.1 * p.2 ^ 2).sum := by
  sorry

/-- **Artin's theorem over a subfield of `ℝ`.** For a subfield `K ⊆ ℝ` and `f ∈ K[x]` with
`f(a) ≥ 0` for all `a ∈ Kⁿ`, `f = ∑ cᵢ rᵢ²` with positive `cᵢ ∈ K` and `rᵢ ∈ K(x)`
(Bochnak–Coste–Roy, Corollary 6.1.6, pp. 104–105). -/
theorem exists_sum_pos_mul_sq_of_nonneg_real (K : Subfield ℝ) {f : MvPolynomial σ K}
    (hf : ∀ a : σ → K, 0 ≤ eval a f) :
    ∃ l : List (K × FractionRing (MvPolynomial σ K)), (∀ p ∈ l, 0 < p.1) ∧
      algebraMap _ (FractionRing (MvPolynomial σ K)) f =
        (l.map fun p => algebraMap K _ p.1 * p.2 ^ 2).sum := by
  sorry

/-- **Rational functions over `ℚ`.** If `p, q ∈ ℚ[x]` with `q ≠ 0` and `p(a)/q(a) ≥ 0` at every
`a ∈ ℚⁿ` with `q(a) ≠ 0`, then `p/q` is a sum of squares in `ℚ(x)` (Bochnak–Coste–Roy,
Remark 6.1.10, p. 106; Prasolov, Theorem 7.2.11 and its Corollary, p. 269). -/
theorem isSumSq_div_of_nonneg_rat {p q : MvPolynomial σ ℚ} (hq : q ≠ 0)
    (h : ∀ a : σ → ℚ, eval a q ≠ 0 → 0 ≤ eval a p / eval a q) :
    IsSumSq (algebraMap _ (FractionRing (MvPolynomial σ ℚ)) p /
      algebraMap _ (FractionRing (MvPolynomial σ ℚ)) q) := by
  sorry

/-- **Pfister's theorem.** Over a real closed field `R`, every sum of squares in
`R(x₁, …, xₙ)` is a sum of `2ⁿ` squares (Bochnak–Coste–Roy, Theorem 6.4.18, p. 121;
Prestel–Delzell, Theorem 3.4.8, p. 69). -/
theorem mem_sumSquaresSet_two_pow_of_isSumSq {n : ℕ}
    {r : FractionRing (MvPolynomial (Fin n) R)} (hr : IsSumSq r) :
    r ∈ sumSquaresSet _ (2 ^ n) := by
  sorry

/-- Over a real closed field, every psd polynomial in `n` variables is a sum of `2ⁿ` squares of
rational functions (Bochnak–Coste–Roy, Corollary 6.4.19, p. 121). -/
theorem algebraMap_mem_sumSquaresSet_two_pow_of_posSemidef {n : ℕ}
    {f : MvPolynomial (Fin n) R} (hf : PosSemidef f) :
    algebraMap _ (FractionRing (MvPolynomial (Fin n) R)) f ∈ sumSquaresSet _ (2 ^ n) :=
  mem_sumSquaresSet_two_pow_of_isSumSq (isSumSq_algebraMap_of_posSemidef hf)

omit [LinearOrder R] [IsStrictOrderedRing R] [IsRealClosed R] in
/-- **`1 + x₁² + ⋯ + xₙ²` is not a sum of `n` squares.** For a field `F` in which `-1` is not a
sum of squares, `1 + x₁² + ⋯ + xₙ²` is not a sum of `n` squares in `F(x₁, …, xₙ)`
(Bochnak–Coste–Roy, Corollary 6.4.8, p. 117). -/
theorem one_add_sum_sq_notMem_sumSquaresSet {F : Type*} [Field F] [IsSemireal F] (n : ℕ) :
    algebraMap _ (FractionRing (MvPolynomial (Fin n) F))
        (1 + ∑ i : Fin n, X i ^ 2 : MvPolynomial (Fin n) F) ∉
      sumSquaresSet _ n := by
  sorry

/-- **Bounds on the Pythagoras number.** Over a real closed field `R`, the Pythagoras number of
`R(x₁, …, xₙ)` satisfies `n + 1 ≤ p ≤ 2ⁿ` (Bochnak–Coste–Roy, Corollary 6.4.19 and
Remark 6.4.20, p. 121). -/
theorem pythagorasNumber_mem_Icc (n : ℕ) :
    pythagorasNumber (FractionRing (MvPolynomial (Fin n) R)) ∈ Set.Icc (n + 1) (2 ^ n) := by
  have hmem : 2 ^ n ∈ {k | ∀ x : FractionRing (MvPolynomial (Fin n) R), IsSumSq x →
      x ∈ sumSquaresSet _ k} := fun _ hx => mem_sumSquaresSet_two_pow_of_isSumSq hx
  refine ⟨le_csInf ⟨_, hmem⟩ fun k hk => ?_, Nat.sInf_le hmem⟩
  by_contra! hkn
  have hs : IsSumSq (1 + ∑ i : Fin n, X i ^ 2 : MvPolynomial (Fin n) R) :=
    IsSumSq.add IsSumSq.one (IsSumSq.sum_sq _ _)
  exact one_add_sum_sq_notMem_sumSquaresSet (F := R) n
    (sumSquaresSet_mono _ (Nat.lt_succ_iff.1 hkn) (hk _ (IsSumSq.map (algebraMap _ _) hs)))

end MvPolynomial

end POLY
