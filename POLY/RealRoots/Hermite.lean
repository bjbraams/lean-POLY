/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import Mathlib.Algebra.QuadraticAlgebra.Basic
public import Mathlib.FieldTheory.IsAlgClosed.Basic
public import Mathlib.FieldTheory.IsRealClosed.Basic
public import Mathlib.LinearAlgebra.Matrix.Rank
public import Mathlib.LinearAlgebra.QuadraticForm.Signature
public import Mathlib.RingTheory.Trace.Defs
public import TauCeti.Algebra.Ring.Semireal
public import TauCeti.Geometry.RealAlgebraic.SignDetermination.Defs

import Mathlib.Algebra.CharP.Algebra
import Mathlib.LinearAlgebra.Matrix.Charpoly.Minpoly
import Mathlib.LinearAlgebra.Vandermonde
import Mathlib.RingTheory.AdjoinRoot
import POLY.RealRoots.Normal
import TauCeti.FieldTheory.RealClosure.AlgebraicClosed
import TauCeti.LinearAlgebra.Matrix.Charpoly.Roots

/-!
# Hermite's quadratic form

For a polynomial `f` of degree `n` and a polynomial `g` over a field `K`, the Hermite matrix
`Her(f, g)` is the symmetric `n × n` matrix whose `(j, k)` entry is the trace of multiplication
by `g xʲ⁺ᵏ` on `K[x]/(f)`; equivalently it is `∑_α μ(α) g(α) αʲ⁺ᵏ`, the sum over the distinct
roots `α` of `f` in an algebraic closure, with multiplicities `μ(α)`. Hermite's theorem
(synopsis item 7.7) gives its rank and signature. Over a field of characteristic zero, or of
characteristic greater than `n`, the rank is the number of distinct roots `α` with `g(α) ≠ 0`.
Over a real closed field the signature is the Tarski query `TaQ(g, f)` of TauCeti
(`Polynomial.tarskiQuery f g`, the sum of the signs of `g` at the distinct real roots of `f`).
For `g = 1` (the Sylvester–Hermite theorem) the matrix is the Hankel matrix of the Newton sums
of the roots of `f`.

The signature of a symmetric matrix `M` is `sigPos - sigNeg` of the quadratic form
`M.toQuadraticForm' : v ↦ vᵀ M v`, with Mathlib's `sigPos` and `sigNeg`.

## Main definitions

* `POLY.Polynomial.hermiteMatrix f g`: the Hermite matrix `Her(f, g)`.

## Main results

* `POLY.Polynomial.algebraMap_hermiteMatrix_apply`: the entries as sums over the roots.
* `POLY.Polynomial.rank_hermiteMatrix`: the rank of `Her(f, g)` (characteristic zero or greater
  than `deg f`).
* `POLY.Polynomial.sigPos_sigNeg_hermiteMatrix`: the inertia indices of `Her(f, g)` in terms of
  the real roots and the roots with positive imaginary part in `R[i]` (real closed field).
* `POLY.Polynomial.sigPos_sub_sigNeg_hermiteMatrix`: the signature of `Her(f, g)` is the Tarski
  query `TaQ(g, f)` (real closed field).
* `POLY.Polynomial.rank_hermiteMatrix_one`, `POLY.Polynomial.sigPos_sub_sigNeg_hermiteMatrix_one`:
  the Sylvester–Hermite theorem.
* `POLY.Polynomial.nonneg_hermiteMatrix_one_iff`, `POLY.Polynomial.posDef_hermiteMatrix_one_iff`:
  all roots of `f` are real iff `Her(f, 1)` is positive semidefinite, and `f` has `n` distinct
  real roots iff `Her(f, 1)` is positive definite.

## Proofs

The entries of `Her(f, g)` are computed over an algebraically closed extension through the
characteristic polynomial of multiplication in `K[X]/(f)`, using TauCeti's
`Matrix.trace_aeval_eq_sum_roots_charpoly_of_splits`. The rank formula writes the mapped matrix
as `Aᵀ D A` with a rectangular Vandermonde matrix `A` on the distinct roots.

For the signature over a real closed field `R`, the roots are taken in `R[i]`, the quadratic
algebra `QuadraticAlgebra R (-1) 0`, which is algebraically closed by TauCeti's real-closure
instance. The form `vᵀ Her(f, g) v` is the real part of `∑_β μ(β) g(β) L_β(v)²` with
`L_β(v) = ∑ⱼ vⱼ βʲ`. It is nonpositive on the subspace where `L_x(v) = 0` at the real roots `x`
with `g(x) > 0` and `Im(ζ̄_β L_β(v)) = 0` at the roots `β` with `Im β > 0` and `g(β) ≠ 0`, where
`ζ_β² = -conj g(β)`; conjugate roots pair up. Mathlib's `sigPos_add_finrank_le_of_nonpos` then
bounds `sigPos`, and the same argument for `-g` bounds `sigNeg`. The two bounds are equalities
because `sigPos + sigNeg + dim radical = n` (`sigPos_add_sigNeg_add_radical`) and the radical has
dimension `n - rank`, where the rank formula counts each nonreal conjugate pair twice.

## References

* S. Basu, R. Pollack, M.-F. Roy, *Algorithms in Real Algebraic Geometry*, §4.3.2,
  pp. 127–130: Proposition 4.53, p. 128, Remark 4.56 and Theorems 4.57 and 4.58, p. 130.
* J. Bochnak, M. Coste, M.-F. Roy, *Real Algebraic Geometry*, Proposition 6.2.6,
  Corollary 6.2.7, p. 109, and Remark 6.2.9, p. 110.
-/

public section

open Polynomial Matrix

namespace POLY

section MatrixRank

/-- The rank of a square matrix over a field is unchanged by a field homomorphism, as both ranks
are read off the rank normal form. -/
theorem Matrix.rank_map_of_ringHom {K L : Type*} [Field K] [Field L] (φ : K →+* L) {m : Type*}
    [Fintype m] [DecidableEq m] (M : Matrix m m K) : (M.map φ).rank = M.rank := by
  classical
  obtain ⟨V, U, e, hV, hU, h⟩ := exists_rank_normal_form M
  have hV' : IsUnit (V.map φ).det := by
    rw [← RingHom.mapMatrix_apply, ← RingHom.map_det]
    exact ((isUnit_iff_isUnit_det V).1 hV).map φ
  have hU' : IsUnit (U.map φ).det := by
    rw [← RingHom.mapMatrix_apply, ← RingHom.map_det]
    exact ((isUnit_iff_isUnit_det U).1 hU).map φ
  have hmap : V.map φ * M.map φ * U.map φ =
      ((fromBlocks (1 : Matrix (Fin M.rank) (Fin M.rank) K) 0 0
        (0 : Matrix (Fin (Fintype.card m - M.rank)) (Fin (Fintype.card m - M.rank)) K)).submatrix
          e e).map φ := by
    rw [← Matrix.map_mul, ← Matrix.map_mul, h]
  rw [← rank_mul_eq_right_of_isUnit_det (V.map φ) _ hV',
    ← rank_mul_eq_left_of_isUnit_det (U.map φ) _ hU', hmap]
  have hd : (fromBlocks (1 : Matrix (Fin M.rank) (Fin M.rank) K) 0 0
        (0 : Matrix (Fin (Fintype.card m - M.rank)) (Fin (Fintype.card m - M.rank)) K)).submatrix
          e e = diagonal (Sum.elim 1 0 ∘ e) := by
    rw [← diagonal_one, ← diagonal_zero, fromBlocks_diagonal, submatrix_diagonal_equiv]
    rfl
  conv_rhs => rw [← rank_mul_eq_right_of_isUnit_det V M ((isUnit_iff_isUnit_det V).1 hV),
    ← rank_mul_eq_left_of_isUnit_det U (V * M) ((isUnit_iff_isUnit_det U).1 hU), h]
  rw [hd, diagonal_map (map_zero φ), rank_diagonal, rank_diagonal]
  refine Fintype.card_congr (Equiv.subtypeEquivRight fun i => ?_)
  simp [map_ne_zero_iff φ φ.injective]

/-- A rectangular Vandermonde matrix `(vᵢʲ)` with `r ≤ n` distinct nodes has a right inverse. -/
theorem Matrix.exists_vandermonde_mul_eq_one {L : Type*} [Field L] {r n : ℕ} (hr : r ≤ n)
    {v : Fin r → L} (hv : Function.Injective v) :
    ∃ B : Matrix (Fin n) (Fin r) L, (Matrix.of fun i (j : Fin n) => v i ^ (j : ℕ)) * B = 1 := by
  refine ⟨Matrix.of fun j k => if h : (j : ℕ) < r then (vandermonde v)⁻¹ ⟨j, h⟩ k else 0, ?_⟩
  have hV : IsUnit (vandermonde v).det := isUnit_iff_ne_zero.2 (det_vandermonde_ne_zero_iff.2 hv)
  rw [← mul_nonsing_inv _ hV]
  ext i k
  simp only [Matrix.mul_apply, Matrix.of_apply]
  set G : ℕ → L := fun j => v i ^ j * if h : j < r then (vandermonde v)⁻¹ ⟨j, h⟩ k else 0
  calc _ = ∑ j ∈ Finset.range n, G j := Fin.sum_univ_eq_sum_range G _
    _ = ∑ j ∈ Finset.range r, G j := (Finset.sum_subset (Finset.range_subset_range.2 hr)
        fun j _ hj => by simp [G, not_lt.1 (Finset.mem_range.not.1 hj)]).symm
    _ = ∑ j : Fin r, G j := (Fin.sum_univ_eq_sum_range G r).symm
    _ = _ := Finset.sum_congr rfl fun j _ => by simp [G, j.2]

/-- If `A B = 1`, then `Aᵀ D A` has the rank of `D`. -/
theorem Matrix.rank_transpose_mul_mul_eq {K : Type*} [Field K] {m n : Type*} [Fintype m]
    [Fintype n] [DecidableEq m] (A : Matrix m n K) (B : Matrix n m K) (hAB : A * B = 1)
    (D : Matrix m m K) : (Aᵀ * D * A).rank = D.rank := by
  refine le_antisymm ((rank_mul_le_left _ _).trans (rank_mul_le_right _ _)) ?_
  have : D = Bᵀ * (Aᵀ * D * A) * B := by
    rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, ← transpose_mul, hAB, transpose_one,
      Matrix.one_mul, Matrix.mul_assoc, hAB, Matrix.mul_one]
  calc D.rank = (Bᵀ * (Aᵀ * D * A) * B).rank := by rw [← this]
    _ ≤ (Aᵀ * D * A).rank := (rank_mul_le_left _ _).trans (rank_mul_le_right _ _)

end MatrixRank

namespace Polynomial

section Field

variable {K : Type*} [Field K]

/-- The *Hermite matrix* `Her(f, g)` of polynomials `f, g ∈ K[x]`: the `n × n` matrix,
`n = natDegree f`, whose `(j, k)` entry is the trace over `K` of multiplication by `g xʲ⁺ᵏ` on
`K[x]/(f)`. For `f ≠ 0` this is `∑_α μ(α) g(α) αʲ⁺ᵏ`, the sum over the distinct roots of `f` in
an algebraic closure with their multiplicities (`algebraMap_hermiteMatrix_apply`). -/
noncomputable def hermiteMatrix (f g : K[X]) : Matrix (Fin f.natDegree) (Fin f.natDegree) K :=
  Matrix.of fun j k => Algebra.trace K (AdjoinRoot f) (AdjoinRoot.mk f (g * X ^ (j + k : ℕ)))

theorem hermiteMatrix_apply (f g : K[X]) (j k : Fin f.natDegree) :
    hermiteMatrix f g j k =
      Algebra.trace K (AdjoinRoot f) (AdjoinRoot.mk f (g * X ^ (j + k : ℕ))) :=
  (rfl)

/-- The Hermite matrix is symmetric. -/
theorem hermiteMatrix_isSymm (f g : K[X]) : (hermiteMatrix f g).IsSymm := by
  ext j k
  simp only [Matrix.transpose_apply, hermiteMatrix_apply, add_comm]

/-- **Traces on `K[x]/(f)` as sums over the roots.** If `f ≠ 0` and `L` is an algebraically
closed extension of `K`, the image in `L` of the trace of multiplication by `h` on `K[x]/(f)`
is `∑ h(α)`, the sum over the roots `α` of `f` in `L` counted with multiplicity. The proof
computes the trace in the power basis of `K[x]/(f)`, whose multiplication matrix by the root has
characteristic polynomial `f / lc(f)`, and applies TauCeti's spectral mapping theorem
`Matrix.trace_aeval_eq_sum_roots_charpoly_of_splits`. -/
theorem algebraMap_trace_mk {L : Type*} [Field L] [IsAlgClosed L] [Algebra K L]
    {f : K[X]} (hf : f ≠ 0) (h : K[X]) :
    algebraMap K L (Algebra.trace K (AdjoinRoot f) (AdjoinRoot.mk f h)) =
      ((f.map (algebraMap K L)).roots.map fun α => aeval α h).sum := by
  classical
  set pb := AdjoinRoot.powerBasis hf
  set A := Algebra.leftMulMatrix pb.basis pb.gen
  have hx : AdjoinRoot.mk f h = aeval pb.gen h := by
    rw [AdjoinRoot.powerBasis_gen, AdjoinRoot.aeval_eq]
  rw [Algebra.trace_eq_matrix_trace pb.basis, hx, ← aeval_algHom_apply]
  have key : (aeval A h).map (algebraMap K L) = aeval (A.map (algebraMap K L)) h := by
    exact (aeval_algHom_apply ((Algebra.ofId K L).mapMatrix (m := Fin pb.dim)) A h).symm
  have hmap : algebraMap K L (aeval A h).trace =
      (aeval (A.map (algebraMap K L)) (h.map (algebraMap K L))).trace := by
    rw [aeval_map_algebraMap, ← key]
    exact AddMonoidHom.map_trace (algebraMap K L) _
  have hchar : (A.map (algebraMap K L)).charpoly =
      (f * C f.leadingCoeff⁻¹).map (algebraMap K L) := by
    rw [Matrix.charpoly_map, charpoly_leftMulMatrix, AdjoinRoot.powerBasis_gen,
      AdjoinRoot.minpoly_root hf]
  rw [hmap, Matrix.trace_aeval_eq_sum_roots_charpoly_of_splits (IsAlgClosed.splits _), hchar,
    Polynomial.map_mul, map_C, mul_comm, roots_C_mul _ (by simpa using hf)]
  simp [eval_map_algebraMap]

/-- **Entries of the Hermite matrix as sums over the roots.** If `f ≠ 0` and `L` is an
algebraically closed extension of `K`, the image in `L` of the `(j, k)` entry of `Her(f, g)` is
`∑ g(α) αʲ⁺ᵏ`, the sum over the roots `α` of `f` in `L` counted with multiplicity
(Basu–Pollack–Roy, Proposition 4.53, p. 128). -/
theorem algebraMap_hermiteMatrix_apply {L : Type*} [Field L] [IsAlgClosed L] [Algebra K L]
    {f : K[X]} (hf : f ≠ 0) (g : K[X]) (j k : Fin f.natDegree) :
    algebraMap K L (hermiteMatrix f g j k) =
      ((f.map (algebraMap K L)).roots.map fun α => aeval α g * α ^ (j + k : ℕ)).sum := by
  rw [hermiteMatrix_apply, algebraMap_trace_mk hf]
  simp

/-- **Hermite's theorem: the rank.** Let `K` be a field of characteristic zero or of
characteristic greater than `deg f`, and `L` an algebraically closed extension of `K`. The rank
of the Hermite matrix `Her(f, g)` is the number of distinct roots `α` of `f` in `L` with
`g(α) ≠ 0` (Basu–Pollack–Roy, Theorem 4.57, p. 130, in characteristic zero). For `f = 0` the
matrix is empty and both numbers are `0`. The bound on the characteristic excludes roots whose
multiplicity vanishes in `K`; such a root contributes nothing to the entries of `Her(f, g)`. -/
theorem rank_hermiteMatrix {L : Type*} [Field L] [IsAlgClosed L] [Algebra K L]
    [DecidableEq L] {f : K[X]} (hK : ringChar K = 0 ∨ f.natDegree < ringChar K) (g : K[X]) :
    (hermiteMatrix f g).rank =
      ((f.map (algebraMap K L)).roots.toFinset.filter fun α => aeval α g ≠ 0).card := by
  classical
  by_cases hf : f = 0
  · have h := (hermiteMatrix f g).rank_le_card_width
    have hn : f.natDegree = 0 := by rw [hf, natDegree_zero]
    have h0 : ((f.map (algebraMap K L)).roots.toFinset.filter fun α => aeval α g ≠ 0).card = 0 := by
      rw [hf]
      simp
    rw [Fintype.card_fin] at h
    omega
  set s := (f.map (algebraMap K L)).roots
  set S := s.toFinset
  set r := S.card
  have hcard : Multiset.card s ≤ f.natDegree := (card_roots' _).trans natDegree_map_le
  have hr : r ≤ f.natDegree := (Multiset.toFinset_card_le s).trans hcard
  set e : Fin r ≃ S := S.equivFin.symm
  set v : Fin r → L := fun i => (e i : L)
  have hv : Function.Injective v := fun i j h => e.injective (Subtype.ext h)
  set A : Matrix (Fin r) (Fin f.natDegree) L := Matrix.of fun i j => v i ^ (j : ℕ)
  obtain ⟨B, hAB⟩ := Matrix.exists_vandermonde_mul_eq_one hr hv
  set w : Fin r → L := fun i => (s.count (v i) : L) * aeval (v i) g
  have hH : (hermiteMatrix f g).map (algebraMap K L) = Aᵀ * diagonal w * A := by
    ext j k
    rw [Matrix.map_apply, algebraMap_hermiteMatrix_apply hf, Finset.sum_multiset_map_count,
      ← Finset.sum_coe_sort, ← e.sum_comp, Matrix.mul_apply]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [mul_diagonal, transpose_apply, A, w, v, Matrix.of_apply, nsmul_eq_mul, pow_add]
    ring
  rw [← Matrix.rank_map_of_ringHom (algebraMap K L), hH,
    Matrix.rank_transpose_mul_mul_eq A B hAB, rank_diagonal]
  -- a multiplicity `1 ≤ μ ≤ deg f` is nonzero in `L`
  have hcast (i : Fin r) : (s.count (v i) : L) ≠ 0 := by
    have h0 : s.count (v i) ≠ 0 := Multiset.count_ne_zero.2 (Multiset.mem_toFinset.1 (e i).2)
    have hle : s.count (v i) ≤ f.natDegree := (Multiset.count_le_card _ _).trans hcard
    have := ringChar.charP K
    have : CharP L (ringChar K) :=
      charP_of_injective_algebraMap (algebraMap K L).injective (ringChar K)
    rw [Ne, CharP.cast_eq_zero_iff L (ringChar K)]
    intro hdvd
    rcases hK with hK | hK
    · rw [hK, Nat.zero_dvd] at hdvd
      exact h0 hdvd
    · exact absurd (Nat.le_of_dvd (Nat.pos_of_ne_zero h0) hdvd) (by omega)
  have hw (i : Fin r) : w i ≠ 0 ↔ aeval (v i) g ≠ 0 := by
    simp [w, hcast i]
  rw [← Fintype.card_coe]
  exact Fintype.card_congr
    { toFun := fun i => ⟨v i.1, Finset.mem_filter.2 ⟨(e i.1).2, (hw i.1).1 i.2⟩⟩
      invFun := fun x => ⟨e.symm ⟨x.1, (Finset.mem_filter.1 x.2).1⟩, (hw _).2 (by
        simpa [v] using (Finset.mem_filter.1 x.2).2)⟩
      left_inv := fun i => by simp [v]
      right_inv := fun x => by simp [v] }

/-- **Sylvester–Hermite theorem: the rank.** Over a field of characteristic zero, the rank of
the Hankel matrix `Her(f, 1) = (N_{j+k})` of the Newton sums of `f` is the number of distinct
roots of `f` in an algebraically closed extension `L` (Bochnak–Coste–Roy, Proposition 6.2.6,
p. 109). -/
theorem rank_hermiteMatrix_one [CharZero K] {L : Type*} [Field L] [IsAlgClosed L] [Algebra K L]
    [DecidableEq L] (f : K[X]) :
    (hermiteMatrix f 1).rank = (f.map (algebraMap K L)).roots.toFinset.card := by
  rw [rank_hermiteMatrix (L := L) (Or.inl (ringChar.eq_zero (R := K)))]
  simp

end Field

section RealClosed

variable {R : Type*} [Field R] [LinearOrder R] [IsStrictOrderedRing R] [IsRealClosed R]

section Signature

open scoped TauCeti.RealClosure

/-- The value `∑ⱼ vⱼ βʲ` at `β ∈ R[i]` of the linear form with real coefficients `v`. -/
private noncomputable def lin (β : QuadraticAlgebra R (-1) 0) {n : ℕ} (v : Fin n → R) :
    QuadraticAlgebra R (-1) 0 :=
  ∑ j, algebraMap R (QuadraticAlgebra R (-1) 0) (v j) * β ^ (j : ℕ)

omit [LinearOrder R] [IsStrictOrderedRing R] [IsRealClosed R] in
private theorem lin_star (β : QuadraticAlgebra R (-1) 0) {n : ℕ} (v : Fin n → R) :
    lin (star β) v = star (lin β v) := by
  simp only [lin, star_sum, star_mul, star_pow]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [mul_comm]
  congr 1
  ext <;> simp

omit [LinearOrder R] [IsStrictOrderedRing R] [IsRealClosed R] in
private theorem lin_algebraMap (x : R) {n : ℕ} (v : Fin n → R) :
    lin (algebraMap R (QuadraticAlgebra R (-1) 0) x) v =
      algebraMap R (QuadraticAlgebra R (-1) 0) (∑ j, v j * x ^ (j : ℕ)) := by
  simp [lin, map_sum]

/-- The Hermite form over `R[i]`: `vᵀ Her(f, g) v = ∑_β μ(β) g(β) (∑ⱼ vⱼ βʲ)²`, the sum over the
distinct roots `β` of `f` in `R[i]` with multiplicities `μ(β)`. -/
private theorem algebraMap_toQuadraticForm' {f : R[X]} (hf : f ≠ 0) (g : R[X])
    (v : Fin f.natDegree → R) :
    algebraMap R (QuadraticAlgebra R (-1) 0) ((hermiteMatrix f g).toQuadraticForm' v) =
      ∑ β ∈ (f.map (algebraMap R (QuadraticAlgebra R (-1) 0))).roots.toFinset,
        ((f.map (algebraMap R (QuadraticAlgebra R (-1) 0))).roots.count β :
          QuadraticAlgebra R (-1) 0) * aeval β g * lin β v ^ 2 := by
  classical
  rw [Matrix.toQuadraticForm', LinearMap.BilinMap.toQuadraticMap_apply,
    Matrix.toLinearMap₂'_apply']
  simp only [dotProduct, mulVec, map_sum, map_mul, algebraMap_hermiteMatrix_apply hf,
    Finset.sum_multiset_map_count, nsmul_eq_mul, Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_congr rfl fun i _ => Finset.sum_comm, Finset.sum_comm]
  refine Finset.sum_congr rfl fun β _ => ?_
  rw [lin, sq, Finset.sum_mul_sum]
  simp only [Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  rw [pow_add]
  ring

omit [LinearOrder R] [IsStrictOrderedRing R] [IsRealClosed R] in
private theorem aeval_star (β : QuadraticAlgebra R (-1) 0) (g : R[X]) :
    aeval (star β) g = star (aeval β g) := by
  rw [← eval_map_algebraMap, eval_map_star, eval_map_algebraMap]

omit [IsStrictOrderedRing R] in
private theorem count_roots_star (f : R[X]) (β : QuadraticAlgebra R (-1) 0) :
    (f.map (algebraMap R (QuadraticAlgebra R (-1) 0))).roots.count (star β) =
      (f.map (algebraMap R (QuadraticAlgebra R (-1) 0))).roots.count β := by
  classical
  set ι := algebraMap R (QuadraticAlgebra R (-1) 0)
  have hσ : (starRingEnd (QuadraticAlgebra R (-1) 0)).comp ι = ι := by
    ext r <;> simp [ι, starRingEnd_apply]
  rw [count_roots, count_roots, eq_rootMultiplicity_map (p := f.map ι)
    (starRingEnd (QuadraticAlgebra R (-1) 0)).injective β, Polynomial.map_map, hσ,
    starRingEnd_apply]

omit [LinearOrder R] [IsStrictOrderedRing R] [IsRealClosed R] in
private theorem eq_algebraMap_re {z : QuadraticAlgebra R (-1) 0} (h : z.im = 0) :
    z = algebraMap R (QuadraticAlgebra R (-1) 0) z.re :=
  QuadraticAlgebra.ext (by simp) (by simp [h])

omit [LinearOrder R] [IsStrictOrderedRing R] in
private theorem algebraMap_mem_roots_map {f : R[X]} (hf : f ≠ 0) (x : R) :
    algebraMap R (QuadraticAlgebra R (-1) 0) x ∈
        (f.map (algebraMap R (QuadraticAlgebra R (-1) 0))).roots ↔ x ∈ f.roots := by
  rw [mem_roots (Polynomial.map_ne_zero hf), mem_roots hf, IsRoot, IsRoot, eval_map,
    eval₂_at_apply, map_eq_zero_iff _ (algebraMap R _).injective]

omit [LinearOrder R] [IsStrictOrderedRing R] in
private theorem re_natCast_mul (n : ℕ) (z : QuadraticAlgebra R (-1) 0) :
    ((n : QuadraticAlgebra R (-1) 0) * z).re = n * z.re := by
  simp [QuadraticAlgebra.re_mul]

omit [IsRealClosed R] in
/-- If `ζ² = -w̄` and `ζ̄ L` is real, then `Re(w L²) ≤ 0`. -/
private theorem re_mul_sq_nonpos {w L ζ : QuadraticAlgebra R (-1) 0} (hζ : ζ ^ 2 = -star w)
    (h : (star ζ * L).im = 0) : (w * L ^ 2).re ≤ 0 := by
  have hre := congrArg QuadraticAlgebra.re hζ
  have him := congrArg QuadraticAlgebra.im hζ
  simp only [sq, QuadraticAlgebra.re_mul, QuadraticAlgebra.im_mul, QuadraticAlgebra.re_neg,
    QuadraticAlgebra.im_neg, QuadraticAlgebra.re_star, QuadraticAlgebra.im_star] at hre him h ⊢
  have key : w.re * (L.re * L.re + -1 * L.im * L.im) +
      -1 * w.im * (L.re * L.im + L.im * L.re + 0 * L.im * L.im) =
      -(ζ.re * L.re) ^ 2 - (ζ.im * L.im) ^ 2 - 2 * (ζ.re * L.im) ^ 2 := by
    linear_combination (L.re ^ 2 - L.im ^ 2) * hre + 2 * L.re * L.im * him -
      (ζ.im * L.re - 3 * ζ.re * L.im) * h
  rw [key]
  nlinarith [sq_nonneg (ζ.re * L.re), sq_nonneg (ζ.im * L.im), sq_nonneg (ζ.re * L.im)]

/-- Each term of the Hermite form over `R[i]` has nonpositive real part on the subspace cut out
by the conditions `∑ⱼ vⱼ xʲ = 0` at the real roots `x` with `g(x) > 0` and `Im(ζ̄ ∑ⱼ vⱼ βʲ) = 0`
at the roots `β` with `Im β > 0` and `g(β) ≠ 0`, where `ζ² = -ḡ(β)`. -/
private theorem re_term_nonpos {f : R[X]} (hf : f ≠ 0) (g : R[X]) {v : Fin f.natDegree → R}
    (ζ : QuadraticAlgebra R (-1) 0 → QuadraticAlgebra R (-1) 0)
    (hζ : ∀ β, ζ β ^ 2 = -star (aeval β g))
    (hpos : ∀ x ∈ f.roots, 0 < g.eval x → ∑ j, v j * x ^ (j : ℕ) = 0)
    (hup : ∀ β ∈ (f.map (algebraMap R (QuadraticAlgebra R (-1) 0))).roots, 0 < β.im →
      aeval β g ≠ 0 → (star (ζ β) * lin β v).im = 0)
    {β : QuadraticAlgebra R (-1) 0}
    (hβ : β ∈ (f.map (algebraMap R (QuadraticAlgebra R (-1) 0))).roots) :
    (((f.map (algebraMap R (QuadraticAlgebra R (-1) 0))).roots.count β :
      QuadraticAlgebra R (-1) 0) * aeval β g * lin β v ^ 2).re ≤ 0 := by
  set ι := algebraMap R (QuadraticAlgebra R (-1) 0)
  have upper : ∀ β ∈ (f.map ι).roots, 0 < β.im →
      (((f.map ι).roots.count β : QuadraticAlgebra R (-1) 0) * aeval β g * lin β v ^ 2).re ≤ 0 := by
    intro β hβ him
    by_cases hg : aeval β g = 0
    · simp [hg]
    rw [mul_assoc, re_natCast_mul]
    exact mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg _)
      (re_mul_sq_nonpos (hζ β) (hup β hβ him hg))
  rcases lt_trichotomy β.im 0 with hneg | hzero | hpos'
  · have hsβ : star β ∈ (f.map ι).roots := by
      rw [← Multiset.count_pos, count_roots_star]
      exact Multiset.count_pos.2 hβ
    have h := upper (star β) hsβ (by simp; linarith)
    rw [count_roots_star, aeval_star, lin_star, ← star_pow, ← star_natCast, ← star_mul',
      ← star_mul', QuadraticAlgebra.re_star, zero_mul, add_zero] at h
    exact h
  · have hx := eq_algebraMap_re hzero
    have hxr : β.re ∈ f.roots := (algebraMap_mem_roots_map hf _).1 (hx ▸ hβ)
    rw [hx, lin_algebraMap, aeval_algebraMap_apply, ← map_natCast ι, ← map_pow, ← map_mul,
      ← map_mul]
    simp only [ι, QuadraticAlgebra.algebraMap_eq, QuadraticAlgebra.re_C, coe_aeval_eq_eval]
    by_cases hg : 0 < g.eval β.re
    · rw [hpos _ hxr hg]
      simp
    · exact mul_nonpos_of_nonpos_of_nonneg
        (mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg _) (not_lt.1 hg)) (sq_nonneg _)
  · exact upper β hβ hpos'

/-- **Upper bound for the positive index.** `sigPos Her(f, g)` is at most the number of distinct
real roots `x` with `g(x) > 0` plus the number of distinct roots `β ∈ R[i]` with `Im β > 0` and
`g(β) ≠ 0`. -/
private theorem sigPos_hermiteMatrix_le {f : R[X]} (hf : f ≠ 0) (g : R[X]) :
    sigPos (hermiteMatrix f g).toQuadraticForm' ≤
      (f.roots.toFinset.filter fun x => 0 < g.eval x).card +
        ((f.map (algebraMap R (QuadraticAlgebra R (-1) 0))).roots.toFinset.filter
          fun β => 0 < β.im ∧ aeval β g ≠ 0).card := by
  classical
  set ι := algebraMap R (QuadraticAlgebra R (-1) 0)
  set Pos := f.roots.toFinset.filter fun x => 0 < g.eval x
  set Up := (f.map ι).roots.toFinset.filter fun β => 0 < β.im ∧ aeval β g ≠ 0
  choose ζ hζ using fun β : QuadraticAlgebra R (-1) 0 =>
    IsAlgClosed.exists_pow_nat_eq (-star (aeval β g)) two_pos
  let A : Matrix (Pos ⊕ Up) (Fin f.natDegree) R := Matrix.of fun k j =>
    Sum.elim (fun x : Pos => (x : R) ^ (j : ℕ))
      (fun β : Up => (star (ζ β) * (β : QuadraticAlgebra R (-1) 0) ^ (j : ℕ)).im) k
  have hW : ∀ v ∈ LinearMap.ker A.mulVecLin, (hermiteMatrix f g).toQuadraticForm' v ≤ 0 := by
    intro v hv
    rw [LinearMap.mem_ker, Matrix.mulVecLin_apply] at hv
    have hpos : ∀ x ∈ f.roots, 0 < g.eval x → ∑ j, v j * x ^ (j : ℕ) = 0 := by
      intro x hx hgx
      have := congrFun hv (Sum.inl ⟨x, Finset.mem_filter.2 ⟨Multiset.mem_toFinset.2 hx, hgx⟩⟩)
      simpa [A, mulVec, dotProduct, mul_comm] using this
    have hup : ∀ β ∈ (f.map ι).roots, 0 < β.im → aeval β g ≠ 0 →
        (star (ζ β) * lin β v).im = 0 := by
      intro β hβ him hg
      have := congrFun hv (Sum.inr ⟨β, Finset.mem_filter.2 ⟨Multiset.mem_toFinset.2 hβ, him, hg⟩⟩)
      simp only [A, mulVec, dotProduct, Matrix.of_apply, Sum.elim_inr, Pi.zero_apply] at this
      rw [lin, Finset.mul_sum, ← QuadraticAlgebra.imₗ_apply, map_sum]
      refine (Finset.sum_congr rfl fun j _ => ?_).trans this
      simp only [QuadraticAlgebra.imₗ_apply, QuadraticAlgebra.algebraMap_eq]
      rw [mul_left_comm, QuadraticAlgebra.im_mul]
      simp [mul_comm]
    have h := algebraMap_toQuadraticForm' hf g v
    have hre := congrArg QuadraticAlgebra.re h
    have hs : ∀ (F : QuadraticAlgebra R (-1) 0 → QuadraticAlgebra R (-1) 0)
        (t : Finset (QuadraticAlgebra R (-1) 0)), (∑ β ∈ t, F β).re = ∑ β ∈ t, (F β).re :=
      fun F t => map_sum (QuadraticAlgebra.reₗ (R := R) (-1) 0) F t
    rw [hs] at hre
    rw [show (algebraMap R (QuadraticAlgebra R (-1) 0)
      ((hermiteMatrix f g).toQuadraticForm' v)).re = (hermiteMatrix f g).toQuadraticForm' v by
        rw [QuadraticAlgebra.algebraMap_eq, QuadraticAlgebra.re_C]] at hre
    rw [hre]
    exact Finset.sum_nonpos fun β hβ =>
      re_term_nonpos hf g ζ hζ hpos hup (Multiset.mem_toFinset.1 hβ)
  have h1 := QuadraticForm.sigPos_add_finrank_le_of_nonpos hW
  have h2 := LinearMap.finrank_range_add_finrank_ker A.mulVecLin
  have h3 : Module.finrank R (LinearMap.range A.mulVecLin) ≤ Pos.card + Up.card :=
    (Submodule.finrank_le _).trans (by simp)
  simp only [Module.finrank_fin_fun] at h1 h2
  omega

omit [IsRealClosed R] in
/-- For a symmetric matrix `M`, the radical of `v ↦ vᵀ M v` has dimension `n - rank M`. -/
private theorem finrank_radical_add_rank {n : ℕ} (M : Matrix (Fin n) (Fin n) R) (hM : M.IsSymm) :
    Module.finrank R M.toQuadraticForm'.radical + M.rank = n := by
  have : Invertible (2 : R) := invertibleOfNonzero two_ne_zero
  have hrad : M.toQuadraticForm'.radical = LinearMap.ker M.mulVecLin := by
    ext v
    rw [QuadraticMap.radical_eq_ker_polarBilin, LinearMap.mem_ker, LinearMap.mem_ker,
      LinearMap.ext_iff, Matrix.mulVecLin_apply]
    have key : ∀ w, QuadraticMap.polarBilin M.toQuadraticForm' v w = 2 * ((M *ᵥ v) ⬝ᵥ w) := by
      intro w
      rw [QuadraticMap.polarBilin_apply_apply, Matrix.toQuadraticForm',
        LinearMap.BilinMap.polar_toQuadraticMap, Matrix.toLinearMap₂'_apply',
        Matrix.toLinearMap₂'_apply', Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, hM,
        dotProduct_comm w]
      ring
    simp only [key, LinearMap.zero_apply]
    refine ⟨fun h => funext fun i => ?_, fun h w => by simp [h]⟩
    have := h (Pi.single i 1)
    rw [dotProduct_single, mul_one] at this
    simpa using this
  rw [hrad, Matrix.rank, add_comm, LinearMap.finrank_range_add_finrank_ker, Module.finrank_fin_fun]

omit [LinearOrder R] [IsStrictOrderedRing R] [IsRealClosed R] in
private theorem hermiteMatrix_neg (f g : R[X]) : hermiteMatrix f (-g) = -hermiteMatrix f g := by
  ext j k
  simp [hermiteMatrix_apply, neg_mul]

omit [LinearOrder R] [IsStrictOrderedRing R] [IsRealClosed R] in
private theorem toQuadraticForm'_neg {n : ℕ} (M : Matrix (Fin n) (Fin n) R) :
    (-M).toQuadraticForm' = -M.toQuadraticForm' := by
  ext v
  simp [Matrix.toQuadraticForm', Matrix.toLinearMap₂'_apply']

/-- **Upper bound for the negative index.** -/
private theorem sigNeg_hermiteMatrix_le {f : R[X]} (hf : f ≠ 0) (g : R[X]) :
    sigNeg (hermiteMatrix f g).toQuadraticForm' ≤
      (f.roots.toFinset.filter fun x => g.eval x < 0).card +
        ((f.map (algebraMap R (QuadraticAlgebra R (-1) 0))).roots.toFinset.filter
          fun β => 0 < β.im ∧ aeval β g ≠ 0).card := by
  rw [← sigPos_neg, ← toQuadraticForm'_neg, ← hermiteMatrix_neg]
  refine (sigPos_hermiteMatrix_le hf (-g)).trans_eq ?_
  congr 2
  · exact Finset.filter_congr fun x _ => by simp
  · exact Finset.filter_congr fun β _ => by simp

/-- **The rank of the Hermite matrix by root type.** Over a real closed field the rank of
`Her(f, g)` is the number of distinct real roots `x` with `g(x) > 0`, plus the number with
`g(x) < 0`, plus twice the number of distinct roots `β ∈ R[i]` with `Im β > 0` and `g(β) ≠ 0`. -/
private theorem rank_hermiteMatrix_eq (f g : R[X]) :
    (hermiteMatrix f g).rank = (f.roots.toFinset.filter fun x => 0 < g.eval x).card +
      (f.roots.toFinset.filter fun x => g.eval x < 0).card +
      2 * ((f.map (algebraMap R (QuadraticAlgebra R (-1) 0))).roots.toFinset.filter
          fun β => 0 < β.im ∧ aeval β g ≠ 0).card := by
  classical
  rw [rank_hermiteMatrix (L := QuadraticAlgebra R (-1) 0) (Or.inl (ringChar.eq_zero (R := R))) g]
  by_cases hf : f = 0
  · simp [hf]
  set S := (f.map (algebraMap R (QuadraticAlgebra R (-1) 0))).roots.toFinset
  set T := S.filter fun β => aeval β g ≠ 0
  have h1 := Finset.card_filter_add_card_filter_not (s := T) (fun β => β.im = 0)
  have h2 := Finset.card_filter_add_card_filter_not
    (s := T.filter fun β => ¬ β.im = 0) (fun β => 0 < β.im)
  have h3 := Finset.card_filter_add_card_filter_not
    (s := f.roots.toFinset.filter fun x => g.eval x ≠ 0) (fun x => 0 < g.eval x)
  have hev (x : R) : aeval (algebraMap R (QuadraticAlgebra R (-1) 0) x) g =
      algebraMap R (QuadraticAlgebra R (-1) 0) (g.eval x) := by
    rw [aeval_algebraMap_apply, coe_aeval_eq_eval]
  have hreal : (T.filter fun β => β.im = 0).card =
      (f.roots.toFinset.filter fun x => g.eval x ≠ 0).card := by
    refine Finset.card_nbij' (fun β => β.re) (fun x => algebraMap R (QuadraticAlgebra R (-1) 0) x)
      (fun β hβ => ?_) (fun x hx => ?_) (fun β hβ => ?_) (fun x _ => by simp)
    · simp only [Finset.mem_coe, Finset.mem_filter, T, S, Multiset.mem_toFinset] at hβ ⊢
      have hx := eq_algebraMap_re hβ.2
      refine ⟨(algebraMap_mem_roots_map hf _).1 (hx ▸ hβ.1.1), fun h0 => hβ.1.2 ?_⟩
      rw [hx, hev, h0, map_zero]
    · simp only [Finset.mem_coe, Finset.mem_filter, T, S, Multiset.mem_toFinset] at hx ⊢
      refine ⟨⟨(algebraMap_mem_roots_map hf _).2 hx.1, ?_⟩, by simp⟩
      rw [hev]
      exact (_root_.map_ne_zero _).2 hx.2
    · simp only [Finset.mem_coe, Finset.mem_filter] at hβ
      exact (eq_algebraMap_re hβ.2).symm
  have hup : ((T.filter fun β => ¬ β.im = 0).filter fun β => 0 < β.im) =
      S.filter fun β => 0 < β.im ∧ aeval β g ≠ 0 := by
    simp only [T, Finset.filter_filter]
    exact Finset.filter_congr fun β _ => ⟨fun h => ⟨h.2, h.1.1⟩, fun h => ⟨⟨h.2, h.1.ne'⟩, h.1⟩⟩
  have hdown : ((T.filter fun β => ¬ β.im = 0).filter fun β => ¬ 0 < β.im).card =
      (S.filter fun β => 0 < β.im ∧ aeval β g ≠ 0).card := by
    have hS (β) : star β ∈ S ↔ β ∈ S := by
      simp only [S, Multiset.mem_toFinset, ← Multiset.count_pos, count_roots_star]
    refine Finset.card_nbij' star star (fun β hβ => ?_) (fun β hβ => ?_)
      (fun β _ => star_star β) (fun β _ => star_star β)
    · simp only [Finset.mem_coe, Finset.mem_filter, T] at hβ ⊢
      rw [aeval_star]
      exact ⟨(hS β).2 hβ.1.1.1, by simpa using lt_of_le_of_ne (not_lt.1 hβ.2) hβ.1.2,
        by simpa using hβ.1.1.2⟩
    · simp only [Finset.mem_coe, Finset.mem_filter, T] at hβ ⊢
      rw [aeval_star]
      exact ⟨⟨⟨(hS β).2 hβ.1, by simpa using hβ.2.2⟩, by simpa using hβ.2.1.ne'⟩,
        by simpa using hβ.2.1.le⟩
  have hsplit : ((f.roots.toFinset.filter fun x => g.eval x ≠ 0).filter
      fun x => ¬ 0 < g.eval x) = f.roots.toFinset.filter fun x => g.eval x < 0 := by
    rw [Finset.filter_filter]
    exact Finset.filter_congr fun x _ =>
      ⟨fun h => lt_of_le_of_ne (not_lt.1 h.2) h.1, fun h => ⟨h.ne, not_lt.2 h.le⟩⟩
  have hsplit' : ((f.roots.toFinset.filter fun x => g.eval x ≠ 0).filter
      fun x => 0 < g.eval x) = f.roots.toFinset.filter fun x => 0 < g.eval x := by
    rw [Finset.filter_filter]
    exact Finset.filter_congr fun x _ => ⟨fun h => h.2, fun h => ⟨h.ne', h⟩⟩
  rw [hup] at h2
  rw [hsplit, hsplit'] at h3
  omega

/-- **The inertia indices of the Hermite form.** Over a real closed field, `sigPos Her(f, g)` is
the number of distinct real roots `x` of `f` with `g(x) > 0` plus the number of distinct roots
`β ∈ R[i]` of `f` with `Im β > 0` and `g(β) ≠ 0`; `sigNeg Her(f, g)` is the same with `g(x) < 0`
(Basu–Pollack–Roy, proof of Theorem 4.58, p. 130). For `f = 0` the form is on the zero space
and all four numbers are `0`. -/
theorem sigPos_sigNeg_hermiteMatrix (f g : R[X]) :
    sigPos (hermiteMatrix f g).toQuadraticForm' =
        (f.roots.toFinset.filter fun x => 0 < g.eval x).card +
          ((f.map (algebraMap R (QuadraticAlgebra R (-1) 0))).roots.toFinset.filter
            fun β => 0 < β.im ∧ aeval β g ≠ 0).card ∧
      sigNeg (hermiteMatrix f g).toQuadraticForm' =
        (f.roots.toFinset.filter fun x => g.eval x < 0).card +
          ((f.map (algebraMap R (QuadraticAlgebra R (-1) 0))).roots.toFinset.filter
            fun β => 0 < β.im ∧ aeval β g ≠ 0).card := by
  have h3 := QuadraticForm.sigPos_add_sigNeg_add_radical
    (Q := (hermiteMatrix f g).toQuadraticForm')
  rw [Module.finrank_fin_fun] at h3
  by_cases hf : f = 0
  · have hn : f.natDegree = 0 := by rw [hf, natDegree_zero]
    have hp : sigPos (hermiteMatrix f g).toQuadraticForm' = 0 := by omega
    have hm : sigNeg (hermiteMatrix f g).toQuadraticForm' = 0 := by omega
    rw [hp, hm]
    subst hf
    simp
  have h1 := sigPos_hermiteMatrix_le hf g
  have h2 := sigNeg_hermiteMatrix_le hf g
  have h4 := finrank_radical_add_rank _ (hermiteMatrix_isSymm f g)
  have h5 := rank_hermiteMatrix_eq f g
  omega

omit [IsStrictOrderedRing R] in
/-- A polynomial `f` has all its roots in `R` (with multiplicity) iff every root of `f` in `R[i]`
has imaginary part `0`. -/
private theorem card_roots_eq_natDegree_iff (f : R[X]) :
    Multiset.card f.roots = f.natDegree ↔
      ∀ β ∈ (f.map (algebraMap R (QuadraticAlgebra R (-1) 0))).roots, β.im = 0 := by
  classical
  set ι := algebraMap R (QuadraticAlgebra R (-1) 0)
  have hinj : Function.Injective ι := (algebraMap R _).injective
  constructor
  · intro h β hβ
    rw [← roots_map_of_injective_of_card_eq_natDegree hinj h, Multiset.mem_map] at hβ
    obtain ⟨x, -, rfl⟩ := hβ
    simp [ι]
  · intro h
    refine le_antisymm (card_roots' f) ?_
    have hle : (f.map ι).roots ≤ f.roots.map ι := by
      refine Multiset.le_iff_count.2 fun β => ?_
      by_cases hβ : β ∈ (f.map ι).roots
      · have hx := eq_algebraMap_re (h β hβ)
        rw [hx, Multiset.count_map_eq_count' _ _ hinj, count_roots, count_roots,
          ← eq_rootMultiplicity_map hinj]
      · rw [Multiset.count_eq_zero.2 hβ]
        exact Nat.zero_le _
    have := Multiset.card_le_card hle
    rwa [IsAlgClosed.card_roots_eq_natDegree, natDegree_map, Multiset.card_map] at this

end Signature

/-- **Hermite's theorem: the signature.** Over a real closed field, the signature of the
Hermite quadratic form `v ↦ vᵀ Her(f, g) v` is the Tarski query
`TaQ(g, f) = ∑ sign g(x)`, the sum over the distinct roots `x` of `f` in `R`
(Basu–Pollack–Roy, Theorem 4.58, p. 130). For `f = 0` both sides are `0`. -/
theorem sigPos_sub_sigNeg_hermiteMatrix (f g : R[X]) :
    (sigPos (hermiteMatrix f g).toQuadraticForm' : ℤ) -
        sigNeg (hermiteMatrix f g).toQuadraticForm' =
      tarskiQuery f g := by
  obtain ⟨hp, hn⟩ := sigPos_sigNeg_hermiteMatrix f g
  rw [hp, hn, tarskiQuery_eq_card_sub_card]
  push_cast
  ring

/-- **Sylvester–Hermite theorem: the signature.** Over a real closed field, the signature of
the Hankel form of the Newton sums of `f` is the number of distinct roots of `f` in `R`
(Bochnak–Coste–Roy, Proposition 6.2.6, p. 109). -/
theorem sigPos_sub_sigNeg_hermiteMatrix_one (f : R[X]) :
    (sigPos (hermiteMatrix f 1).toQuadraticForm' : ℤ) -
        sigNeg (hermiteMatrix f 1).toQuadraticForm' =
      f.roots.toFinset.card := by
  rw [sigPos_sub_sigNeg_hermiteMatrix, tarskiQuery_one_right]

/-- **All roots are real iff the Hankel form is positive semidefinite.** Over a real closed
field, `f` has all its roots in `R` (that is, `natDegree f` roots counted with multiplicity) if
and only if `vᵀ Her(f, 1) v ≥ 0` for every vector `v` (Bochnak–Coste–Roy, Corollary 6.2.7,
p. 109). For `f = 0` both sides hold. -/
theorem nonneg_hermiteMatrix_one_iff (f : R[X]) :
    (∀ v, 0 ≤ (hermiteMatrix f 1).toQuadraticForm' v) ↔
      Multiset.card f.roots = f.natDegree := by
  classical
  set ι := algebraMap R (QuadraticAlgebra R (-1) 0)
  have hneg : sigNeg (hermiteMatrix f 1).toQuadraticForm' =
      ((f.map ι).roots.toFinset.filter fun β => 0 < β.im).card := by
    rw [(sigPos_sigNeg_hermiteMatrix f 1).2]
    simp [ι, not_lt.2 (zero_le_one (α := R))]
  have hnn : (∀ v, 0 ≤ (hermiteMatrix f 1).toQuadraticForm' v) ↔
      sigNeg (hermiteMatrix f 1).toQuadraticForm' = 0 := by
    constructor
    · intro h
      have := QuadraticForm.sigPos_add_finrank_le_of_nonpos
        (Q := -(hermiteMatrix f 1).toQuadraticForm') (V := ⊤)
        fun x _ => by simpa using h x
      rw [finrank_top] at this
      rw [sigPos_neg] at this
      omega
    · intro h v
      by_contra hv
      have hv0 : v ≠ 0 := by
        rintro rfl
        simp at hv
      have hpd : ((-(hermiteMatrix f 1).toQuadraticForm').restrict (R ∙ v)).PosDef := by
        rintro ⟨w, hw⟩ hw0
        obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.1 hw
        have hc : c ≠ 0 := by
          rintro rfl
          exact hw0 (by simp)
        simp only [QuadraticMap.restrict_apply, neg_apply, QuadraticMap.map_smul,
          smul_eq_mul]
        have : 0 < c * c := mul_self_pos.2 hc
        nlinarith [not_le.1 hv]
      have := le_sigNeg_of_negDef _ hpd
      rw [finrank_span_singleton hv0, h] at this
      exact absurd this (by norm_num)
  rw [hnn, hneg, Finset.card_eq_zero, Finset.filter_eq_empty_iff, card_roots_eq_natDegree_iff]
  constructor
  · intro h β hβ
    have hsβ : star β ∈ (f.map ι).roots := by
      rw [← Multiset.count_pos, count_roots_star]
      exact Multiset.count_pos.2 hβ
    have h1 := h (Multiset.mem_toFinset.2 hβ)
    have h2 := h (Multiset.mem_toFinset.2 hsβ)
    simp only [QuadraticAlgebra.im_star] at h2
    linarith [not_lt.1 h1, not_lt.1 h2]
  · intro h β hβ
    rw [h β (Multiset.mem_toFinset.1 hβ)]
    exact lt_irrefl 0

/-- **Distinct real roots iff the Hankel form is positive definite.** Over a real closed field,
`f` of degree `n` has `n` distinct roots in `R` if and only if the quadratic form
`v ↦ vᵀ Her(f, 1) v` is positive definite (Bochnak–Coste–Roy, Remark 6.2.9, p. 110). For `f = 0`
both sides hold, the form being on the zero space. -/
theorem posDef_hermiteMatrix_one_iff (f : R[X]) :
    (hermiteMatrix f 1).toQuadraticForm'.PosDef ↔ f.roots.toFinset.card = f.natDegree := by
  classical
  have hp := (sigPos_sigNeg_hermiteMatrix f 1).1
  have hr := rank_hermiteMatrix_eq f 1
  have h4 := finrank_radical_add_rank _ (hermiteMatrix_isSymm f 1)
  simp only [eval_one, zero_lt_one, Finset.filter_true_of_mem, implies_true, map_one,
    ne_eq, one_ne_zero, not_false_eq_true, and_true] at hp hr
  simp only [one_pos.not_gt, Finset.filter_false, Finset.card_empty, add_zero] at hr
  have hpd : (hermiteMatrix f 1).toQuadraticForm'.PosDef ↔
      sigPos (hermiteMatrix f 1).toQuadraticForm' = f.natDegree := by
    constructor
    · intro h
      refine le_antisymm ((sigPos_le_finrank _).trans_eq (Module.finrank_fin_fun R)) ?_
      have := le_sigPos_of_posDef (hermiteMatrix f 1).toQuadraticForm' (V := ⊤)
        fun x hx => h x (by simpa using hx)
      rwa [finrank_top, Module.finrank_fin_fun] at this
    · intro h v hv
      obtain ⟨V, hV, hVpd⟩ := exists_finrank_eq_sigPos_and_posDef
        (hermiteMatrix f 1).toQuadraticForm'
      have htop : V = ⊤ := Submodule.eq_top_of_finrank_eq (by rw [hV, h, Module.finrank_fin_fun])
      subst htop
      exact hVpd ⟨v, Submodule.mem_top⟩ (by simpa using hv)
  rw [hpd, hp]
  omega

end RealClosed

end Polynomial

end POLY
