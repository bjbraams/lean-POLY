/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import Mathlib.Basic.Real.Basic
public import Mathlib.FieldTheory.IsRealClosed.Basic
public import POLY.Positivity.Basic

import Mathlib.Data.Matrix.Block
import Mathlib.FieldTheory.IsRealClosed.Real
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Topology.Algebra.MvPolynomial
import Mathlib.Topology.Algebra.Order.Archimedean
import POLY.Positivity.ArtinLang
import POLY.Positivity.CasselsPfister
import POLY.Positivity.PfisterBound
import POLY.Positivity.Positivstellensatz
import POLY.RealRoots.RealClosed
import Mathlib.Algebra.MvPolynomial.Funext
import Mathlib.Algebra.MvPolynomial.Variables
import TauCeti.Algebra.Order.Ring.Ordering.Extension
import TauCeti.Algebra.Order.Ring.Ordering.Semireal
import TauCeti.FieldTheory.RealClosure.Basic
import TauCeti.FieldTheory.RealClosure.Hom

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

* `POLY.MvPolynomial.isSumSq_algebraMap_of_posSemidef`: Artin's theorem, deduced from the
  version over a subfield (with `K = R`).
* `POLY.MvPolynomial.exists_sum_pos_mul_sq_of_nonneg`: Artin's theorem over a subfield. The
  sums `∑ cᵢ rᵢ²` form a proper preordering of `K(x)`; if `f` is not among them, TauCeti's
  preordering extension gives an ordering with `f < 0`, and the Artin–Lang transfer
  (`POLY.MvPolynomial.exists_solution_of_exists_solution_realClosed`) from a real closure of
  `K(x)` to the real closure of `K` inside `R` gives a point of `Rⁿ` where `f < 0`. TauCeti
  supplies the preordering extension (`Subsemiring.IsPreordering.isPreordering_adjoin`,
  `Subsemiring.IsPreordering.exists_linearOrder`), the real closure
  (`TauCeti.RealClosure.exists_realClosure`) and the monotonicity of homomorphisms between real
  closed fields (`RingHom.strictMono_of_isRealClosed`).
* `POLY.MvPolynomial.exists_sum_pos_mul_sq_of_nonneg_real`: subfields of `ℝ`, deduced from
  the subfield version by density of `Kⁿ` in `ℝⁿ`.
* `POLY.MvPolynomial.isSumSq_div_of_nonneg_rat`: rational functions over `ℚ`, deduced from the
  version for subfields of `ℝ`.
* `POLY.MvPolynomial.mem_sumSquaresSet_two_pow_of_isSumSq`: Pfister's theorem, from
  `POLY.exists_eq_sum_sq_of_isSumSq_fractionRing` in `POLY.Positivity.PfisterBound`. The proof
  combines the Tsen–Lang theorem (`POLY.Positivity.TsenLang`) over `R(i)`, algebraically closed by
  TauCeti's `TauCeti.RealClosure.isAlgClosed_quadraticAlgebra`, with Pfister forms built from
  TauCeti's semiring `TauCeti.RegularFormClass` of isometry classes (`POLY.Positivity.PfisterForm`).
* `POLY.mul_mem_sumSquaresSet_two_pow`, `POLY.inv_mem_sumSquaresSet`: the nonzero sums of `2ᵐ`
  squares form a group.
* `POLY.MvPolynomial.one_add_sum_sq_notMem_sumSquaresSet`, and
  `POLY.MvPolynomial.pythagorasNumber_mem_Icc`: `n + 1 ≤ p(R(x₁, …, xₙ)) ≤ 2ⁿ`. The lower bound
  is proved with Cassels' theorem in `POLY.Positivity.CasselsPfister`.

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

/-- The property that every nonzero sum of squares `x = ∑ vᵢ²` indexed by `ι` is a similarity
factor of the sum of squares form on `ι`: there is a matrix `A` with `A Aᵀ = x · 1`. -/
private def HasSimilarityMatrix (F ι : Type*) [Field F] [Fintype ι] [DecidableEq ι] : Prop :=
  ∀ v : ι → F, ∑ i, v i ^ 2 ≠ 0 → ∃ A : Matrix ι ι F, A * A.transpose = (∑ i, v i ^ 2) • 1

private theorem hasSimilarityMatrix_fin_one : HasSimilarityMatrix F (Fin 1) := by
  intro v _
  refine ⟨Matrix.of fun _ _ => v 0, ?_⟩
  ext i j
  fin_cases i; fin_cases j
  simp [Matrix.mul_apply, sq]

private theorem HasSimilarityMatrix.of_equiv {ι κ : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype κ] [DecidableEq κ] (e : ι ≃ κ) (h : HasSimilarityMatrix F ι) :
    HasSimilarityMatrix F κ := by
  intro v hv
  have hsum : ∑ i, (v ∘ e) i ^ 2 = ∑ i, v i ^ 2 := e.sum_comp (fun i => v i ^ 2)
  obtain ⟨A, hA⟩ := h (v ∘ e) (hsum ▸ hv)
  refine ⟨A.submatrix e.symm e.symm, ?_⟩
  rw [Matrix.transpose_submatrix, Matrix.submatrix_mul_equiv, hA, ← hsum]
  ext i j
  simp [Matrix.one_apply]

/-- If `B Bᵀ = b · 1` with `b ≠ 0`, then also `Bᵀ B = b · 1`. -/
private theorem transpose_mul_eq_smul_one {ι : Type*} [Fintype ι] [DecidableEq ι]
    {B : Matrix ι ι F} {b : F} (hb : b ≠ 0) (hB : B * B.transpose = b • 1) :
    B.transpose * B = b • 1 := by
  have h1 : B * (b⁻¹ • B.transpose) = 1 := by
    rw [Matrix.mul_smul, hB, smul_smul, inv_mul_cancel₀ hb, one_smul]
  have h2 := mul_eq_one_comm.1 h1
  rw [Matrix.smul_mul] at h2
  calc B.transpose * B = b • (b⁻¹ • (B.transpose * B)) := by
        rw [smul_smul, mul_inv_cancel₀ hb, one_smul]
    _ = b • 1 := by rw [h2]

/-- The doubling step: with `A Aᵀ = a · 1` and `B Bᵀ = b · 1`, `a, b ≠ 0`, the block matrix
`[[A, B], [-a⁻¹ A Bᵀ A, A]]` is a similarity matrix for `a + b`. -/
private theorem HasSimilarityMatrix.sum {ι : Type*} [Fintype ι] [DecidableEq ι]
    (h : HasSimilarityMatrix F ι) : HasSimilarityMatrix F (ι ⊕ ι) := by
  open Matrix in
  intro v hv
  rw [Fintype.sum_sum_type] at hv ⊢
  by_cases ha0 : ∑ i, v (Sum.inl i) ^ 2 = 0
  · obtain ⟨B, hB⟩ := h (fun i => v (Sum.inr i)) (by simpa [ha0] using hv)
    refine ⟨fromBlocks B 0 0 B, ?_⟩
    rw [fromBlocks_transpose, fromBlocks_multiply, ← fromBlocks_one, fromBlocks_smul]
    simp [hB, ha0]
  by_cases hb0 : ∑ i, v (Sum.inr i) ^ 2 = 0
  · obtain ⟨A, hA⟩ := h (fun i => v (Sum.inl i)) ha0
    refine ⟨fromBlocks A 0 0 A, ?_⟩
    rw [fromBlocks_transpose, fromBlocks_multiply, ← fromBlocks_one, fromBlocks_smul]
    simp [hA, hb0]
  obtain ⟨A, hA⟩ := h (fun i => v (Sum.inl i)) ha0
  obtain ⟨B, hB⟩ := h (fun i => v (Sum.inr i)) hb0
  have hB' := transpose_mul_eq_smul_one hb0 hB
  set a := ∑ i, v (Sum.inl i) ^ 2
  set b := ∑ i, v (Sum.inr i) ^ 2
  have hA2 (X : Matrix ι ι F) : A * (Aᵀ * X) = a • X := by
    rw [← Matrix.mul_assoc, hA, Matrix.smul_mul, Matrix.one_mul]
  have hB2 (X : Matrix ι ι F) : Bᵀ * (B * X) = b • X := by
    rw [← Matrix.mul_assoc, hB', Matrix.smul_mul, Matrix.one_mul]
  refine ⟨fromBlocks A B (-a⁻¹ • (A * Bᵀ * A)) A, ?_⟩
  rw [fromBlocks_transpose, fromBlocks_multiply, ← fromBlocks_one, fromBlocks_smul,
    Matrix.fromBlocks_inj]
  simp only [transpose_smul, transpose_mul, transpose_transpose, Matrix.mul_smul,
    Matrix.smul_mul, Matrix.mul_assoc, hA2, hB2, hA, hB, smul_smul]
  have hk : -a⁻¹ * a = -1 := by rw [neg_mul, inv_mul_cancel₀ ha0]
  have hk' : -a⁻¹ * (-a⁻¹ * (a * b * a)) = b := by field_simp
  refine ⟨(add_smul a b 1).symm, ?_, ?_, ?_⟩
  · rw [hk, neg_one_smul, neg_add_cancel, smul_zero]
  · rw [hk, neg_one_smul, Matrix.mul_one, neg_add_cancel, smul_zero]
  · rw [hk', ← add_smul, add_comm]

private theorem hasSimilarityMatrix_two_pow (m : ℕ) : HasSimilarityMatrix F (Fin (2 ^ m)) := by
  induction m with
  | zero => exact hasSimilarityMatrix_fin_one
  | succ m ih => exact ih.sum.of_equiv (finSumFinEquiv.trans (finCongr (by ring)))

/-- **Multiplicativity of sums of `2ᵐ` squares (Pfister).** In every field, the product of two
sums of `2ᵐ` squares is a sum of `2ᵐ` squares (Bochnak–Coste–Roy, Corollary 6.4.13, p. 118).
With `inv_mem_sumSquaresSet` this says that the nonzero sums of `2ᵐ` squares form a
multiplicative group. The proof builds, by doubling, a matrix `A` with `A Aᵀ = x · 1` for every
nonzero sum `x` of `2ᵐ` squares; then `x ∑ wᵢ² = ∑ ((Aᵀ w)ᵢ)²`. -/
theorem mul_mem_sumSquaresSet_two_pow {m : ℕ} {x y : F} (hx : x ∈ sumSquaresSet F (2 ^ m))
    (hy : y ∈ sumSquaresSet F (2 ^ m)) : x * y ∈ sumSquaresSet F (2 ^ m) := by
  open Matrix in
  obtain ⟨v, rfl⟩ := hx
  obtain ⟨w, rfl⟩ := hy
  by_cases hv : ∑ i, v i ^ 2 = 0
  · exact ⟨0, by simp [hv]⟩
  obtain ⟨A, hA⟩ := hasSimilarityMatrix_two_pow m v hv
  refine ⟨Aᵀ *ᵥ w, ?_⟩
  have hsq (u : Fin (2 ^ m) → F) : ∑ i, u i ^ 2 = u ⬝ᵥ u := by simp [dotProduct, sq]
  rw [hsq (Aᵀ *ᵥ w), hsq w, mulVec_transpose, ← dotProduct_mulVec, ← mulVec_transpose,
    mulVec_mulVec, hA, smul_mulVec, one_mulVec, dotProduct_smul, smul_eq_mul]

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

/-- The relative algebraic closure of an ordered field `K` in a real closed field `L` containing
it as an ordered subfield is a real closure of `K`. -/
private theorem isRealClosure_algebraicClosure {K L : Type*} [Field K] [LinearOrder K]
    [IsStrictOrderedRing K] [Field L] [LinearOrder L] [IsStrictOrderedRing L] [IsRealClosed L]
    [Algebra K L] (h : StrictMono (algebraMap K L)) :
    IsRealClosure K (algebraicClosure K L) := by
  refine ⟨isRealClosed_algebraicClosure K, inferInstance, fun x hx => ?_⟩
  obtain ⟨s, hs⟩ := IsRealClosed.nonneg_iff_isSquare.mp (by simpa using h.monotone hx)
  have hmem : s ∈ algebraicClosure K L := mem_algebraicClosure_iff.2
    ⟨Polynomial.X ^ 2 - Polynomial.C x, Polynomial.X_pow_sub_C_ne_zero two_pos x,
      by simp [hs, sq]⟩
  exact ⟨⟨s, hmem⟩, Subtype.ext (by simpa using hs)⟩

variable {K : Subfield R}

omit [IsRealClosed R] in
/-- Clearing denominators in a sum `∑ cᵢ rᵢ²` with positive `cᵢ ∈ K`: its product with a
nonzero square is the image of a polynomial that is nonnegative on `Rⁿ`. -/
private theorem exists_clear_sum (l : List (K × FractionRing (MvPolynomial σ K)))
    (hl : ∀ p ∈ l, 0 < p.1) :
    ∃ b ∈ nonZeroDivisors (MvPolynomial σ K), ∃ S : MvPolynomial σ K,
      (∀ a : σ → R, 0 ≤ eval₂ K.subtype a S) ∧
      algebraMap _ (FractionRing (MvPolynomial σ K)) S =
        algebraMap _ _ (b ^ 2) * (l.map fun p => algebraMap K _ p.1 * p.2 ^ 2).sum := by
  induction l with
  | nil => exact ⟨1, one_mem _, 0, fun a => by simp, by simp⟩
  | cons p l ih =>
    obtain ⟨b, hb, S, hS, hSeq⟩ := ih fun q hq => hl q (List.mem_cons_of_mem _ hq)
    obtain ⟨u, v, hv, hr⟩ := IsFractionRing.div_surjective (A := MvPolynomial σ K) p.2
    have hv0 : algebraMap (MvPolynomial σ K) (FractionRing (MvPolynomial σ K)) v ≠ 0 :=
      IsFractionRing.to_map_ne_zero_of_mem_nonZeroDivisors hv
    refine ⟨b * v, Submonoid.mul_mem _ hb hv, C p.1 * (u * b) ^ 2 + v ^ 2 * S, fun a => ?_, ?_⟩
    · have hc : (0 : R) < K.subtype p.1 := hl p List.mem_cons_self
      simp only [eval₂_add, eval₂_mul, eval₂_C, eval₂_pow]
      exact add_nonneg (mul_nonneg hc.le (sq_nonneg _)) (mul_nonneg (sq_nonneg _) (hS a))
    · rw [List.map_cons, List.sum_cons, ← hr, IsScalarTower.algebraMap_apply K
        (MvPolynomial σ K) (FractionRing (MvPolynomial σ K)), MvPolynomial.algebraMap_eq]
      simp only [map_add, map_mul, map_pow, hSeq]
      field_simp

omit [IsRealClosed R] in
/-- A nonzero polynomial over `K` does not vanish at some point of `Rⁿ`. -/
private theorem exists_eval₂_ne_zero {b : MvPolynomial σ K} (hb : b ≠ 0) :
    ∃ a : σ → R, eval₂ K.subtype a b ≠ 0 := by
  have : Infinite R := Infinite.of_injective (Nat.cast : ℕ → R) Nat.cast_injective
  by_contra! h
  refine hb (map_injective K.subtype K.subtype_injective (MvPolynomial.funext fun a => ?_))
  simp [eval_map, h]

/-- The field of rational functions `K(x)`. -/
local notation "Kx" σ:max K:max => FractionRing (MvPolynomial σ K)

omit [LinearOrder R] [IsStrictOrderedRing R] [IsRealClosed R] in
/-- Products of sums `∑ cᵢ rᵢ²` expand termwise. -/
private theorem sum_mul_sum_weighted (l₁ l₂ : List (K × FractionRing (MvPolynomial σ K))) :
    (l₁.map fun p => algebraMap K _ p.1 * p.2 ^ 2).sum *
        (l₂.map fun p => algebraMap K _ p.1 * p.2 ^ 2).sum =
      (l₁.flatMap fun a => l₂.map fun x =>
        algebraMap K _ a.1 * algebraMap K _ x.1 * (a.2 * x.2) ^ 2).sum := by
  induction l₁ with
  | nil => simp
  | cons p l₁ ih =>
    rw [List.map_cons, List.sum_cons, add_mul, ih, List.flatMap_cons, List.sum_append,
      ← List.sum_map_mul_left]
    congr 2
    exact List.map_congr_left fun q _ => by ring

omit [IsRealClosed R] in
variable (σ K) in
/-- The sums `∑ cᵢ rᵢ²` with positive `cᵢ ∈ K` and `rᵢ ∈ K(x)`. -/
private def weightedSumSq : Subsemiring (FractionRing (MvPolynomial σ K)) where
  carrier := {z | ∃ l : List (K × FractionRing (MvPolynomial σ K)), (∀ p ∈ l, 0 < p.1) ∧
    z = (l.map fun p => algebraMap K _ p.1 * p.2 ^ 2).sum}
  zero_mem' := ⟨[], by simp, by simp⟩
  one_mem' := ⟨[(1, 1)], by simp, by simp⟩
  add_mem' := by
    rintro _ _ ⟨l₁, h₁, rfl⟩ ⟨l₂, h₂, rfl⟩
    exact ⟨l₁ ++ l₂, fun p hp => (List.mem_append.1 hp).elim (h₁ p) (h₂ p), by simp⟩
  mul_mem' := by
    rintro _ _ ⟨l₁, h₁, rfl⟩ ⟨l₂, h₂, rfl⟩
    refine ⟨l₁.flatMap fun p => l₂.map fun q => (p.1 * q.1, p.2 * q.2), ?_, ?_⟩
    · simp only [List.mem_flatMap, List.mem_map]
      rintro _ ⟨p, hp, q, hq, rfl⟩
      exact mul_pos (h₁ p hp) (h₂ q hq)
    · simp only [List.map_flatMap, List.map_map, Function.comp_def, map_mul]
      exact sum_mul_sum_weighted l₁ l₂

omit [IsRealClosed R] in
/-- The sums `∑ cᵢ rᵢ²` form a preordering of `K(x)`: evaluating a relation
`-1 = ∑ cᵢ rᵢ²`, with denominators cleared, at a point of `Rⁿ` gives a contradiction. -/
private theorem isPreordering_weightedSumSq : (weightedSumSq σ K).IsPreordering where
  mem_of_isSquare := by
    rintro _ ⟨w, rfl⟩
    exact ⟨[(1, w)], by simp, by simp [sq]⟩
  neg_one_notMem := by
    rintro ⟨l, hl, h⟩
    obtain ⟨b, hb, S, hS, hSeq⟩ := exists_clear_sum (R := R) l hl
    rw [← h, mul_neg_one, ← map_neg] at hSeq
    have hS' := IsFractionRing.injective (MvPolynomial σ K) _ hSeq
    obtain ⟨a, ha⟩ := exists_eval₂_ne_zero (R := R) (nonZeroDivisors.ne_zero hb)
    have := hS a
    rw [hS', ← coe_eval₂Hom, map_neg, map_pow, coe_eval₂Hom] at this
    exact ha (pow_eq_zero_iff two_ne_zero |>.1 (le_antisymm (by linarith) (sq_nonneg _)))

/-- **Transfer of a negative value to `R`.** Let `K` be a subfield of a real closed field `R` and
`L` a real closed field containing `K` as an ordered subfield. If a polynomial `f` over `K`
takes a negative value at a point of `Lˢ`, it takes a negative value at a point of `Rˢ`. The
relative algebraic closures of `K` in `L` and in `R` are real closures of `K`, so the first
embeds in the second over `K`, and the Artin–Lang theorem moves the point into it. -/
theorem exists_eval₂_neg_of_aeval_neg {L : Type*} [Field L] [LinearOrder L]
    [IsStrictOrderedRing L] [IsRealClosed L] [Algebra K L] (hKL : StrictMono (algebraMap K L))
    {f : MvPolynomial σ K} {x : σ → L} (hx : aeval x f < 0) :
    ∃ a : σ → R, eval₂ K.subtype a f < 0 := by
  let K'' := algebraicClosure K L
  have h'' := isRealClosure_algebraicClosure hKL
  have := h''.isRealClosed
  -- a `K`-embedding of `K''` into the relative algebraic closure of `K` in `R`
  obtain ⟨φ⟩ := h''.nonempty_algHom
    (isRealClosure_algebraicClosure (K := K) (L := R) fun _ _ h => h)
  let ψ : K'' →+* R := (algebraMap (algebraicClosure K R) R).comp φ.toRingHom
  have hψK : ψ.comp (algebraMap K K'') = K.subtype := by
    ext c
    simp [ψ, AlgHom.commutes]
    rfl
  -- the Artin–Lang theorem over `K''`
  obtain ⟨y, -, -, hy⟩ := exists_solution_of_exists_solution_realClosed_of_finite
    (R := K'') (L := L) (ι := Empty) (κ := Empty) Empty.elim Empty.elim
    (fun _ : Unit => -(f.map (algebraMap K K'')))
    ⟨x, Empty.rec, Empty.rec, fun _ => by
      rwa [map_neg, neg_pos, aeval_def, eval₂_map, ← IsScalarTower.algebraMap_eq]⟩
  refine ⟨ψ ∘ y, ?_⟩
  have := (RingHom.strictMono_of_isRealClosed ψ) (hy ())
  rwa [map_zero, map_neg, eval_map, map_neg, eval₂_comp_left, hψK, neg_pos] at this

/-- **Artin's theorem over a subfield.** Let `K` be a subfield of a real closed field `R`, with
the induced ordering, and let `f ∈ K[x]` be psd on `Rⁿ`. Then `f = ∑ cᵢ rᵢ²` with positive
`cᵢ ∈ K` and rational functions `rᵢ ∈ K(x)` (Bochnak–Coste–Roy, Theorem 6.1.3, p. 104). -/
theorem exists_sum_pos_mul_sq_of_nonneg (K : Subfield R) {f : MvPolynomial σ K}
    (hf : ∀ a : σ → R, 0 ≤ eval₂ K.subtype a f) :
    ∃ l : List (K × FractionRing (MvPolynomial σ K)), (∀ p ∈ l, 0 < p.1) ∧
      algebraMap _ (FractionRing (MvPolynomial σ K)) f =
        (l.map fun p => algebraMap K _ p.1 * p.2 ^ 2).sum := by
  have hP := isPreordering_weightedSumSq (σ := σ) (K := K) (R := R)
  suffices hfP : algebraMap _ (Kx σ K) f ∈ weightedSumSq σ K from hfP
  by_contra hfP
  have hf0 : algebraMap _ (Kx σ K) f ≠ 0 := fun h => hfP ⟨[], by simp, by simp [h]⟩
  -- an ordering of `K(x)` in which `f < 0` and the positive elements of `K` are positive
  obtain ⟨o, ho, hnn⟩ := (hP.isPreordering_adjoin (a := -algebraMap _ (Kx σ K) f)
    (by simpa using hfP)).exists_linearOrder
  let := o
  have hneg : algebraMap _ (Kx σ K) f < 0 :=
    lt_of_le_of_ne (by simpa using hnn _ (hP.self_mem_adjoin _)) hf0
  have hKF : StrictMono (algebraMap K (Kx σ K)) := fun c d hcd => by
    have h₁ : 0 < d - c := sub_pos.2 hcd
    have h₂ : algebraMap K (Kx σ K) (d - c) ∈ weightedSumSq σ K :=
      ⟨[(d - c, 1)], by simpa using h₁, by simp⟩
    have h₃ := lt_of_le_of_ne (hnn _ (hP.le_adjoin _ h₂))
      (Ne.symm ((map_ne_zero_iff _ (algebraMap K (Kx σ K)).injective).2 h₁.ne'))
    rwa [map_sub, sub_pos] at h₃
  -- a real closure `L` of `K(x)` and the generic point of `Lˢ`
  obtain ⟨L, fL, oL, hoL, hrcL, e, he, -⟩ := TauCeti.RealClosure.exists_realClosure (Kx σ K)
  let := fL
  let := oL
  let : Algebra K L := (e.comp (algebraMap K (Kx σ K))).toAlgebra
  have hcomp : (aeval fun s => e (algebraMap (MvPolynomial σ K) (Kx σ K) (X s))).toRingHom =
      e.comp (algebraMap (MvPolynomial σ K) (Kx σ K)) :=
    MvPolynomial.ringHom_ext (fun c => by
      simp [RingHom.algebraMap_toAlgebra, IsScalarTower.algebraMap_apply K
        (MvPolynomial σ K) (Kx σ K)]) fun s => by simp
  have hx : aeval (fun s => e (algebraMap (MvPolynomial σ K) (Kx σ K) (X s))) f < 0 := by
    have h := he hneg
    rw [map_zero] at h
    exact (RingHom.congr_fun hcomp f).trans_lt h
  obtain ⟨a, ha⟩ := exists_eval₂_neg_of_aeval_neg (R := R) (he.comp hKF) hx
  exact (hf a).not_gt ha

/-- **Artin's theorem (Hilbert's 17th problem).** Over a real closed field `R`, every psd
polynomial `f ∈ R[x]` is a sum of squares of rational functions in `R(x)` (Bochnak–Coste–Roy,
Theorem 6.1.1, p. 103; Prestel–Delzell, Theorem 2.1.12, p. 36). -/
theorem isSumSq_algebraMap_of_posSemidef {f : MvPolynomial σ R} (hf : PosSemidef f) :
    IsSumSq (algebraMap (MvPolynomial σ R) (FractionRing (MvPolynomial σ R)) f) := by
  let e : R ≃+* (⊤ : Subfield R) := Subfield.topEquiv.symm
  let E : MvPolynomial σ R ≃+* MvPolynomial σ (⊤ : Subfield R) := mapEquiv σ e
  have hf' (a : σ → R) : 0 ≤ eval₂ (⊤ : Subfield R).subtype a (E f) := by
    have : ((⊤ : Subfield R).subtype.comp (e : R →+* (⊤ : Subfield R))) = RingHom.id R := by
      ext x
      rfl
    rw [mapEquiv_apply, eval₂_map, this, eval₂_id]
    exact posSemidef_iff.1 hf a
  obtain ⟨l, hc, hsum⟩ := exists_sum_pos_mul_sq_of_nonneg ⊤ hf'
  let Φ : FractionRing (MvPolynomial σ (⊤ : Subfield R)) ≃+*
      FractionRing (MvPolynomial σ R) := IsFractionRing.ringEquivOfRingEquiv E.symm
  have := congrArg Φ hsum
  rw [IsFractionRing.ringEquivOfRingEquiv_algebraMap, RingEquiv.symm_apply_apply,
    map_list_sum, List.map_map] at this
  rw [this]
  refine List.sum_induction IsSumSq (fun _ _ => IsSumSq.add) IsSumSq.zero fun y hy => ?_
  obtain ⟨⟨c, r⟩, hc', rfl⟩ := List.mem_map.1 hy
  simp only [Function.comp_apply, map_mul, map_pow]
  refine IsSumSq.mul ?_ (isSumSq_sq _)
  have hC : algebraMap (⊤ : Subfield R) (FractionRing (MvPolynomial σ (⊤ : Subfield R))) c =
      algebraMap (MvPolynomial σ _) _ (C c) := rfl
  rw [hC, IsFractionRing.ringEquivOfRingEquiv_algebraMap]
  refine IsSumSq.map (algebraMap _ _) ?_
  have : E.symm (C c) = C (c : R) := by simp [E, e, Subfield.topEquiv, Subsemiring.topEquiv]
  rw [this]
  refine IsSumSq.map C ?_
  have hpos : (0 : R) < (c : R) := hc (c, r) hc'
  obtain ⟨s, hs⟩ := IsRealClosed.nonneg_iff_isSquare.1 hpos.le
  rw [hs]
  exact IsSumSq.mul_self s

/-- **Artin's theorem over a subfield of `ℝ`.** For a subfield `K ⊆ ℝ` and `f ∈ K[x]` with
`f(a) ≥ 0` for all `a ∈ Kⁿ`, `f = ∑ cᵢ rᵢ²` with positive `cᵢ ∈ K` and `rᵢ ∈ K(x)`
(Bochnak–Coste–Roy, Corollary 6.1.6, pp. 104–105). -/
theorem exists_sum_pos_mul_sq_of_nonneg_real (K : Subfield ℝ) {f : MvPolynomial σ K}
    (hf : ∀ a : σ → K, 0 ≤ eval a f) :
    ∃ l : List (K × FractionRing (MvPolynomial σ K)), (∀ p ∈ l, 0 < p.1) ∧
      algebraMap _ (FractionRing (MvPolynomial σ K)) f =
        (l.map fun p => algebraMap K _ p.1 * p.2 ^ 2).sum := by
  refine exists_sum_pos_mul_sq_of_nonneg (R := ℝ) K fun a => ?_
  have hc : Continuous fun a : σ → ℝ => eval₂ K.subtype a f := by
    simp_rw [eval₂_eq_eval_map]
    exact continuous_eval _
  have hK : Dense (K : Set ℝ) :=
    Rat.denseRange_cast.mono (Set.range_subset_iff.2 fun q => SubfieldClass.ratCast_mem K q)
  have hd : Dense (Set.pi Set.univ fun _ : σ => (K : Set ℝ)) := dense_pi _ fun _ _ => hK
  have hsub : Set.pi Set.univ (fun _ : σ => (K : Set ℝ)) ⊆ {a | 0 ≤ eval₂ K.subtype a f} := by
    intro b hb
    have hb' : ∀ s, b s ∈ K := fun s => hb s (Set.mem_univ s)
    set c : σ → K := fun s => ⟨b s, hb' s⟩
    have key := eval₂_comp_left K.subtype (RingHom.id K) c f
    rw [RingHom.comp_id] at key
    have hb2 : b = K.subtype ∘ c := rfl
    have h0 : 0 ≤ eval₂ K.subtype (K.subtype ∘ c) f := by
      rw [← key, eval₂_id]
      exact_mod_cast hf c
    rw [hb2]
    exact h0
  exact (isClosed_le continuous_const hc).closure_subset_iff.2 hsub (hd.closure_eq ▸ Set.mem_univ a)

/-- A nonnegative rational number is a sum of squares. -/
theorem isSumSq_of_nonneg_rat {x : ℚ} (hx : 0 ≤ x) : IsSumSq x := by
  have hd : (x.den : ℚ) ≠ 0 := by exact_mod_cast x.den_ne_zero
  have hn : ((x.num.toNat : ℕ) : ℚ) = x.num := by
    exact_mod_cast Int.toNat_of_nonneg (Rat.num_nonneg.2 hx)
  have : x = ((x.num.toNat * x.den : ℕ) : ℚ) * ((x.den : ℚ)⁻¹) ^ 2 := by
    push_cast
    rw [hn]
    field_simp
    exact Rat.mul_den_eq_num x
  rw [this]
  exact (IsSumSq.natCast _).mul (isSumSq_sq _)

/-- A polynomial over `ℚ` that is nonnegative on `ℚⁿ` is a sum of squares in `ℚ(x)`: transport
of `exists_sum_pos_mul_sq_of_nonneg_real` along `ℚ ≅ ℚ ⊆ ℝ`. -/
theorem isSumSq_algebraMap_of_nonneg_rat {F : MvPolynomial σ ℚ}
    (hF : ∀ a : σ → ℚ, 0 ≤ eval a F) :
    IsSumSq (algebraMap _ (FractionRing (MvPolynomial σ ℚ)) F) := by
  -- transport to the subfield `ℚ ⊆ ℝ`
  let e := (Rat.castHom ℝ).rangeRestrictFieldEquiv
  let E : MvPolynomial σ ℚ ≃+* MvPolynomial σ (Rat.castHom ℝ).fieldRange := mapEquiv σ e
  have hF' (a : σ → (Rat.castHom ℝ).fieldRange) : 0 ≤ eval a (E F) := by
    have key := eval₂_comp_left e.toRingHom (RingHom.id ℚ) (e.symm ∘ a) F
    rw [RingHom.comp_id, eval₂_id] at key
    have ha : e.toRingHom ∘ (e.symm ∘ a) = a := funext fun s => e.apply_symm_apply (a s)
    rw [ha, RingEquiv.toRingHom_eq_coe] at key
    rw [mapEquiv_apply, eval_map, ← key, ← Subtype.coe_le_coe]
    have := hF (e.symm ∘ a)
    have h' : (0 : ℝ) ≤ ((eval (e.symm ∘ a) F : ℚ) : ℝ) := by
      exact_mod_cast this
    simpa using h'
  obtain ⟨l, hc, hsum⟩ := exists_sum_pos_mul_sq_of_nonneg_real _ hF'
  let Φ : FractionRing (MvPolynomial σ (Rat.castHom ℝ).fieldRange) ≃+*
      FractionRing (MvPolynomial σ ℚ) := IsFractionRing.ringEquivOfRingEquiv E.symm
  have := congrArg Φ hsum
  rw [IsFractionRing.ringEquivOfRingEquiv_algebraMap, RingEquiv.symm_apply_apply,
    map_list_sum, List.map_map] at this
  rw [this]
  refine List.sum_induction IsSumSq (fun _ _ => IsSumSq.add) IsSumSq.zero fun y hy => ?_
  obtain ⟨⟨c, r⟩, hc', rfl⟩ := List.mem_map.1 hy
  simp only [Function.comp_apply, map_mul, map_pow]
  refine IsSumSq.mul ?_ (isSumSq_sq _)
  have hC : algebraMap (Rat.castHom ℝ).fieldRange
      (FractionRing (MvPolynomial σ (Rat.castHom ℝ).fieldRange)) c =
      algebraMap (MvPolynomial σ _) _ (C c) := rfl
  rw [hC, IsFractionRing.ringEquivOfRingEquiv_algebraMap]
  refine IsSumSq.map (algebraMap _ _) ?_
  have : E.symm (C c) = C (e.symm c) := by simp [E]
  rw [this]
  refine IsSumSq.map C (isSumSq_of_nonneg_rat ?_)
  have h1 : ((e (e.symm c) : _) : ℝ) = ((e.symm c : ℚ) : ℝ) :=
    RingHom.rangeRestrictFieldEquiv_apply_coe _ _
  rw [RingEquiv.apply_symm_apply] at h1
  have h2 : (0 : ℝ) < c := hc (c, r) hc'
  rw [h1] at h2
  exact_mod_cast h2.le

/-- **Rational functions over `ℚ`.** If `p, q ∈ ℚ[x]` with `q ≠ 0` and `p(a)/q(a) ≥ 0` at every
`a ∈ ℚⁿ` with `q(a) ≠ 0`, then `p/q` is a sum of squares in `ℚ(x)` (Bochnak–Coste–Roy,
Remark 6.1.10, p. 106; Prasolov, Theorem 7.2.11 and its Corollary, p. 269). -/
theorem isSumSq_div_of_nonneg_rat {p q : MvPolynomial σ ℚ} (hq : q ≠ 0)
    (h : ∀ a : σ → ℚ, eval a q ≠ 0 → 0 ≤ eval a p / eval a q) :
    IsSumSq (algebraMap _ (FractionRing (MvPolynomial σ ℚ)) p /
      algebraMap _ (FractionRing (MvPolynomial σ ℚ)) q) := by
  -- `p q` is nonnegative on `ℚⁿ`
  have hF (a : σ → ℚ) : 0 ≤ eval a (p * q) := by
    rw [map_mul]
    rcases eq_or_ne (eval a q) 0 with h0 | h0
    · rw [h0, mul_zero]
    · have := h a h0
      rw [div_nonneg_iff] at this
      rcases this with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact mul_nonneg h1 h2
      · exact mul_nonneg_of_nonpos_of_nonpos h1 h2
  have hpq := isSumSq_algebraMap_of_nonneg_rat hF
  have hq' : algebraMap _ (FractionRing (MvPolynomial σ ℚ)) q ≠ 0 :=
    (map_ne_zero_iff _ (IsFractionRing.injective _ _)).2 hq
  have : algebraMap _ (FractionRing (MvPolynomial σ ℚ)) p /
      algebraMap _ (FractionRing (MvPolynomial σ ℚ)) q =
      algebraMap _ (FractionRing (MvPolynomial σ ℚ)) (p * q) *
        (algebraMap _ (FractionRing (MvPolynomial σ ℚ)) q)⁻¹ ^ 2 := by
    rw [map_mul]
    field_simp
  rw [this]
  exact hpq.mul (isSumSq_sq _)

/-- **Pfister's theorem.** Over a real closed field `R`, every sum of squares in
`R(x₁, …, xₙ)` is a sum of `2ⁿ` squares (Bochnak–Coste–Roy, Theorem 6.4.18, p. 121;
Prestel–Delzell, Theorem 3.4.8, p. 69). -/
theorem mem_sumSquaresSet_two_pow_of_isSumSq {n : ℕ}
    {r : FractionRing (MvPolynomial (Fin n) R)} (hr : IsSumSq r) :
    r ∈ sumSquaresSet _ (2 ^ n) :=
  exists_eq_sum_sq_of_isSumSq_fractionRing hr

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
      sumSquaresSet _ n :=
  fun ⟨v, hv⟩ => algebraMap_one_add_sum_sq_ne_sum_sq n v hv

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
