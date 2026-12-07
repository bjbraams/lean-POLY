/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import Mathlib.LinearAlgebra.Charpoly.Basic
public import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.LinearAlgebra.Charpoly.ToMatrix
import TauCeti.LinearAlgebra.Matrix.Block

/-!
# Characteristic polynomials of block-diagonal maps

The characteristic polynomial of a block-diagonal matrix with square blocks of possibly
different sizes is the product of the characteristic polynomials of the blocks. Consequently,
for a finite family of endomorphisms `fᵢ` of finite free modules `Mᵢ`, the endomorphism of
`∏ᵢ Mᵢ` acting by `fᵢ` on the `i`-th factor has characteristic polynomial `∏ᵢ χ(fᵢ)`.

The determinant of a dependent block-diagonal matrix is TauCeti's `Matrix.det_blockDiagonal'`.

## Main results

* `POLY.Matrix.charpoly_blockDiagonal'`: `χ(blockDiagonal' A) = ∏ᵢ χ(Aᵢ)`.
* `POLY.LinearMap.charpoly_pi`: `χ(∏ᵢ fᵢ) = ∏ᵢ χ(fᵢ)`.
-/

public section

open Polynomial _root_.Matrix

namespace POLY

namespace Matrix

/-- The characteristic polynomial of a block-diagonal matrix with square blocks of possibly
different sizes is the product of the characteristic polynomials of the blocks. -/
theorem charpoly_blockDiagonal' {R : Type*} [CommRing R] {o : Type*} {m : o → Type*}
    [Fintype o] [DecidableEq o] [∀ i, Fintype (m i)] [∀ i, DecidableEq (m i)]
    (A : ∀ i, _root_.Matrix (m i) (m i) R) :
    (blockDiagonal' A).charpoly = ∏ i, (A i).charpoly := by
  have : charmatrix (blockDiagonal' A) = blockDiagonal' fun i ↦ charmatrix (A i) := by
    ext ⟨i, k⟩ ⟨j, l⟩
    by_cases hij : i = j
    · subst hij
      by_cases hkl : k = l
      · subst hkl
        simp [charmatrix_apply_eq, blockDiagonal'_apply_eq]
      · rw [charmatrix_apply_ne _ _ _ (by simpa using hkl), blockDiagonal'_apply_eq,
          blockDiagonal'_apply_eq, charmatrix_apply_ne _ _ _ hkl]
    · rw [charmatrix_apply_ne _ _ _ (by simp [hij]), blockDiagonal'_apply_ne _ _ _ hij,
        blockDiagonal'_apply_ne _ _ _ hij, map_zero, neg_zero]
  rw [_root_.Matrix.charpoly, this, _root_.Matrix.det_blockDiagonal']
  rfl

end Matrix

namespace LinearMap

/-- The characteristic polynomial of the endomorphism of a finite product of finite free modules
that acts by `fᵢ` on the `i`-th factor is the product of the characteristic polynomials of the
`fᵢ`. -/
theorem charpoly_pi {R : Type*} [CommRing R] [Nontrivial R] {ι : Type*} [Fintype ι]
    [DecidableEq ι] {M : ι → Type*} [∀ i, AddCommGroup (M i)] [∀ i, Module R (M i)]
    [∀ i, Module.Free R (M i)] [∀ i, Module.Finite R (M i)] (f : ∀ i, Module.End R (M i)) :
    (_root_.LinearMap.pi fun i ↦ f i ∘ₗ _root_.LinearMap.proj i).charpoly =
      ∏ i, (f i).charpoly := by
  let b i := Module.Free.chooseBasis R (M i)
  let B := Pi.basis b
  have hB : _root_.LinearMap.toMatrix B B
      (_root_.LinearMap.pi fun i ↦ f i ∘ₗ _root_.LinearMap.proj i) =
        blockDiagonal' fun i ↦ _root_.LinearMap.toMatrix (b i) (b i) (f i) := by
    ext ⟨i, k⟩ ⟨j, l⟩
    rw [_root_.LinearMap.toMatrix_apply, Pi.basis_repr]
    by_cases hij : i = j
    · subst hij
      simp [B, blockDiagonal'_apply_eq, _root_.LinearMap.toMatrix_apply]
    · simp [B, blockDiagonal'_apply_ne _ _ _ hij, hij]
  rw [← _root_.LinearMap.charpoly_toMatrix _ B, hB, Matrix.charpoly_blockDiagonal']
  exact Finset.prod_congr rfl fun i _ ↦ _root_.LinearMap.charpoly_toMatrix _ _

end LinearMap

end POLY
