/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import POLY.Composition.RittWildFibre
public import POLY.Composition.RittWildSingle

import Mathlib.RingTheory.Polynomial.IsIntegral
import POLY.Composition.Descent
import POLY.Composition.Dickson
import POLY.Composition.DicksonFactor

/-!
# Ritt's second theorem: the Dickson case in arbitrary characteristic

Let `G ∘ A = H ∘ B` with `deg A = n`, `deg B = m` coprime and `B' ≠ 0`. Any other solution
`G ∘ A' = H ∘ B'` with the same degrees is `A' = A ∘ ℓ`, `B' = B ∘ ℓ` for a linear `ℓ`: at a
transcendental point `θ` there is `θ'` with `(A'(θ), B'(θ)) = (A(θ'), B(θ'))`, since
`F(A, B) = F(t)` the element `θ'` lies in `F(θ)`, and it is integral over `F[θ]`, hence a
polynomial in `θ` (Schinzel, proof of Theorem 8, p. 49).

Consequently, if `G = ℓ₁ ∘ D_m ∘ μ₁` and `H = ℓ₁ ∘ D_n ∘ μ₂` with `D_k = D_k(x, 1)`, then
`(G, A, H, B)` is in the second Ritt normal form: the pair `(μ₁⁻¹ ∘ D_n, μ₂⁻¹ ∘ D_m)` is a
solution.

## Main results

* `POLY.Polynomial.exists_linear_of_comp_eq_of_comp_eq`: uniqueness of the solution of
  `G ∘ A = H ∘ B` up to a linear substitution.
* `POLY.Polynomial.isRittSolution_of_eq_dickson`: the second normal form from the Dickson shape
  of `G` and `H`.

## References

* A. Schinzel, *Polynomials with Special Regard to Reducibility*, Cambridge University Press
  (2000), §1.4, proof of Theorem 8, p. 49.
-/

public section

open Polynomial IntermediateField

namespace POLY

namespace Polynomial

variable {L : Type*} [Field L]

/-- **Uniqueness of the parametrization** (Schinzel, proof of Theorem 8, p. 49). Let
`G ∘ A = H ∘ B` with `deg A`, `deg B` coprime, `deg G = deg B > 0` and `B' ≠ 0`. If also
`G ∘ A' = H ∘ B'` with `deg B' = deg B`, then `A' = A ∘ ℓ` and `B' = B ∘ ℓ` for a linear `ℓ`. -/
theorem exists_linear_of_comp_eq_of_comp_eq {G H A B A' B' : L[X]}
    (hcop : Nat.Coprime A.natDegree B.natDegree) (hGB : G.natDegree = B.natDegree)
    (hB0 : 0 < B.natDegree) (hB'd : derivative B ≠ 0) (hcomp : G.comp A = H.comp B)
    (hcomp' : G.comp A' = H.comp B') (hB' : B'.natDegree = B.natDegree) :
    ∃ ℓ : L[X], ℓ.natDegree = 1 ∧ A' = A.comp ℓ ∧ B' = B.comp ℓ := by
  classical
  set K := AlgebraicClosure (_root_.RatFunc L)
  set θ : K := algebraMap (_root_.RatFunc L) K _root_.RatFunc.X
  have hθ : Transcendental L θ :=
    (transcendental_algebraMap_iff (algebraMap (_root_.RatFunc L) K).injective).2
      _root_.RatFunc.transcendental_X
  have hinj : Function.Injective (aeval θ : L[X] →ₐ[L] K) := transcendental_iff_injective.1 hθ
  set w := aeval θ B'
  have hw : Transcendental L w := hθ.aeval B' (by omega)
    (mem_nonZeroDivisors_of_ne_zero (leadingCoeff_ne_zero.2 (ne_zero_of_natDegree_gt
      (hB' ▸ hB0))))
  -- a point `θ'` with `A(θ') = A'(θ)` and `B(θ') = B'(θ)`
  have hG0 : G.map (algebraMap L K) - C (aeval w H) ≠ 0 :=
    ne_zero_of_natDegree_gt (n := 0) (by rw [natDegree_sub_C, natDegree_map, hGB]; exact hB0)
  have hmem : aeval θ A' ∈ (G.map (algebraMap L K) - C (aeval w H)).roots := by
    rw [mem_roots hG0, IsRoot, eval_sub, eval_map_algebraMap, eval_C, ← aeval_comp, hcomp',
      aeval_comp, sub_self]
  rw [← map_aeval_roots_eq_of_transcendental hcop hGB hB0 hB'd hcomp hw] at hmem
  obtain ⟨θ', hθ'm, hA⟩ := Multiset.mem_map.1 hmem
  have hP0 : B.map (algebraMap L K) - C w ≠ 0 :=
    ne_zero_of_natDegree_gt (n := 0) (by rw [natDegree_sub_C, natDegree_map]; exact hB0)
  have hB : aeval θ' B = w := by
    have := (mem_roots hP0).1 hθ'm
    rwa [IsRoot, eval_sub, eval_map_algebraMap, eval_C, sub_eq_zero] at this
  have hθ' : Transcendental L θ' := (transcendental_aeval_iff.1 (hB.symm ▸ hw)).1
  -- `θ'` lies in `L(θ)`
  set ψ := ratFuncLift hθ
  set φ := ratFuncLift hθ'
  have hle : L⟮algebraMap L[X] (_root_.RatFunc L) A, algebraMap L[X] (_root_.RatFunc L) B⟯ ≤
      ψ.fieldRange.comap φ := by
    rw [adjoin_le_iff]
    rintro _ (rfl | rfl)
    · exact ⟨algebraMap L[X] _ A', by
        simp only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe, ψ, φ, ratFuncLift_algebraMap, hA]⟩
    · exact ⟨algebraMap L[X] _ B', by
        simp only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe, ψ, φ, ratFuncLift_algebraMap, hB,
          w]⟩
  rw [RatFunc.adjoin_pair_eq_top_of_coprime hcop] at hle
  obtain ⟨R, hR⟩ := hle (Set.mem_univ _ : (_root_.RatFunc.X : _root_.RatFunc L) ∈ ⊤)
  rw [← _root_.RatFunc.algebraMap_X] at hR
  simp only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe, φ, ratFuncLift_algebraMap, aeval_X] at hR
  -- `R` is integral over `L[X]`, hence a polynomial
  have hlc : B.leadingCoeff ≠ 0 := leadingCoeff_ne_zero.2 (ne_zero_of_natDegree_gt hB0)
  set Bn := C B.leadingCoeff⁻¹ * B
  have hBn : Bn.Monic := by
    rw [Monic, leadingCoeff_mul, leadingCoeff_C, inv_mul_cancel₀ hlc]
  have hBnd : Bn.natDegree = B.natDegree := by rw [natDegree_C_mul (inv_ne_zero hlc)]
  set Q : L[X][X] := Bn.map C - C (C B.leadingCoeff⁻¹ * B')
  have hQ : Q.Monic := (hBn.map C).sub_of_left (degree_C_le.trans_lt (by
    rw [degree_map, degree_eq_natDegree hBn.ne_zero, hBnd]
    exact_mod_cast hB0))
  have hRQ : aeval R Q = 0 := by
    apply ψ.toRingHom.injective
    have e1 : aeval R (Bn.map C) = aeval R Bn := by
      rw [← Polynomial.algebraMap_eq, aeval_map_algebraMap]
    have e2 : ψ (aeval R Bn) = aeval θ' Bn := by rw [← aeval_algHom_apply, hR]
    simp only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe, map_zero, Q, map_sub, aeval_C, e1]
    rw [e2, ratFuncLift_algebraMap]
    simp only [Bn, map_mul, aeval_C, hB, w]
    ring
  have hRi : IsIntegral L[X] R := ⟨Q, hQ, hRQ⟩
  obtain ⟨P, rfl⟩ := IsIntegrallyClosed.isIntegral_iff.1 hRi
  rw [ratFuncLift_algebraMap] at hR
  -- conclusion
  have hA' : A' = A.comp P := hinj (by rw [aeval_comp, hR, hA])
  have hB'e : B' = B.comp P := hinj (by rw [aeval_comp, hR, hB])
  refine ⟨P, ?_, hA', hB'e⟩
  have := congrArg natDegree hB'e
  rw [natDegree_comp, hB'] at this
  exact (Nat.eq_of_mul_eq_mul_left hB0 (this.symm.trans (mul_one _).symm))

/-- If `N ≠ 0` in `L`, then `Dₙ(x, a)' ≠ 0`. -/
theorem derivative_dickson_one_ne_zero (a : L) {N : ℕ} (hN : (N : L) ≠ 0) :
    derivative (dickson 1 a N) ≠ 0 := fun h0 ↦ hN (by
  have := natCast_natDegree_eq_zero_of_derivative_eq_zero h0
  rwa [(isMonicOfDegree_dickson_one a (n := N)
    (by rintro rfl; exact hN Nat.cast_zero)).natDegree_eq] at this)

/-- **The second normal form from the Dickson shape** (Schinzel, proof of Theorem 8, p. 49). Let
`G ∘ A = H ∘ B` with `deg G = deg B = m > 1`, `deg A = deg H = n > 1` coprime and
`G' ≠ 0`. If `G = ℓ₁ ∘ D_m(x, 1) ∘ μ₁` and `H = ℓ₁ ∘ D_n(x, 1) ∘ μ₂` with `ℓ₁, μ₁, μ₂`
linear, then `(G, A, H, B)` is in the second Ritt normal form. -/
theorem isRittSolution_of_eq_dickson {m n : ℕ} (hm : 1 < m) (hn : 1 < n)
    (hcop : Nat.Coprime m n) {G A H B : L[X]} (hB : B.natDegree = m) (hA : A.natDegree = n)
    (hG' : derivative G ≠ 0) (hcomp : G.comp A = H.comp B)
    {l₁ μ₁ μ₂ : L[X]} (hl₁ : l₁.natDegree = 1) (hμ₁ : μ₁.natDegree = 1) (hμ₂ : μ₂.natDegree = 1)
    (hGe : G = l₁.comp ((dickson 1 1 m).comp μ₁)) (hHe : H = l₁.comp ((dickson 1 1 n).comp μ₂)) :
    IsRittSolution m n G A H B := by
  have hmL : (m : L) ≠ 0 := fun h0 ↦ hG' (by
    rw [hGe, derivative_comp, derivative_comp, derivative_dickson_one_eq_zero 1 h0, zero_comp,
      mul_zero, zero_mul])
  have hDm := isMonicOfDegree_dickson_one (1 : L) (n := m) (by omega)
  have hDn := isMonicOfDegree_dickson_one (1 : L) (n := n) (by omega)
  obtain ⟨ν₁, hν₁, hμν₁, -⟩ := exists_comp_eq_X_of_natDegree_eq_one hμ₁
  obtain ⟨ν₂, hν₂, hμν₂, -⟩ := exists_comp_eq_X_of_natDegree_eq_one hμ₂
  -- the canonical solution
  set A₀ := ν₁.comp (dickson 1 1 n)
  set B₀ := ν₂.comp (dickson 1 1 m)
  have hA₀ : A₀.natDegree = n := by rw [natDegree_comp, hν₁, hDn.natDegree_eq, one_mul]
  have hB₀ : B₀.natDegree = m := by rw [natDegree_comp, hν₂, hDm.natDegree_eq, one_mul]
  have hcomp₀ : G.comp A₀ = H.comp B₀ := by
    rw [hGe, hHe, comp_assoc, comp_assoc, ← comp_assoc μ₁, hμν₁, X_comp, comp_assoc, comp_assoc,
      ← comp_assoc μ₂, hμν₂, X_comp, dickson_one_comp_comm (Or.inr rfl) (by omega) (by omega)]
  have hB₀' : derivative B₀ ≠ 0 := by
    obtain ⟨he, hνe⟩ := eq_C_mul_X_add_C_of_natDegree_eq_one hν₂
    rw [derivative_comp, hνe, derivative_add, derivative_C_mul_X, derivative_C, add_zero,
      C_comp]
    exact mul_ne_zero (derivative_dickson_one_ne_zero 1 hmL) (C_ne_zero.2 he)
  obtain ⟨ℓ, hℓ, hAℓ, hBℓ⟩ := exists_linear_of_comp_eq_of_comp_eq (G := G) (H := H)
    (by rw [hA₀, hB₀]; exact hcop.symm)
    (by rw [hB₀, hGe, natDegree_comp, natDegree_comp, hl₁, hDm.natDegree_eq, hμ₁, one_mul,
      mul_one]) (by rw [hB₀]; omega) hB₀' hcomp₀
    hcomp (by rw [hB, hB₀])
  rw [isRittSolution_iff]
  refine ⟨l₁, ℓ, μ₁, μ₂, hl₁, hℓ, hμ₁, hμ₂, _, _, _, _, hGe, ?_, hHe, ?_, Or.inr ⟨1, ?_, rfl,
    ?_, rfl⟩⟩
  · rw [hAℓ, ← comp_assoc, ← comp_assoc, hμν₁, X_comp]
  · rw [hBℓ, ← comp_assoc, ← comp_assoc, hμν₂, X_comp]
  · rw [one_pow]
  · rw [one_pow]

end Polynomial

end POLY
