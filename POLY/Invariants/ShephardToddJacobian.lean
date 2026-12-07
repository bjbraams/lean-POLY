/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import Mathlib.Algebra.MvPolynomial.PDeriv
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import TauCeti.LinearAlgebra.SymmetricAlgebra.Derivation.Jacobian
public import TauCeti.RepresentationTheory.SymmetricAlgebra.Basic
import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv
import Mathlib.LinearAlgebra.SymmetricAlgebra.Basis
import POLY.Invariants.ShephardToddDerivation

/-!
# Jacobians of polynomial substitutions and of invariants

This file collects the Jacobian computations used for the Chevalley–Shephard–Todd theorem in the
non-modular case.

* **The chain rule.** A derivation `D` of a commutative algebra differentiates a polynomial
  expression `P(x)` as `∑ₖ (∂P/∂Xₖ)(x) · D(xₖ)`. In a symmetric algebra this gives the
  multiplicativity of Jacobians under substitution:
  `J(P₁(h), …, Pₙ(h)) = det(∂Pᵢ/∂Yₖ)(h) · J(h)`.
* **The Jacobian criterion along a prime.** If `h₁, …, hₙ` are polynomial generators of an algebra
  `S`, and every derivation of `S` into the residue field of a prime `Q` that kills `K` and the
  elements `Pᵢ(h)` vanishes, then the Jacobian `det(∂Pᵢ/∂Yₖ)(h)` does not lie in `Q`. Otherwise a
  nonzero vector in the kernel of the Jacobian matrix modulo `Q` defines a nonzero such derivation.
* **The Jacobian of generating invariants is nonzero**, in any characteristic: for a finite group
  acting on `Sym M`, a derivation killing the invariants vanishes, because `Sym M` is separable
  over its invariants (`POLY.Leibniz.eq_zero_of_forall_exists_smul_sub_notMem` with `Q = ⊥`).
  This extends TauCeti's `Representation.jacobian_ne_zero_of_surjective_aeval`, proved there in
  characteristic zero.

## Main results

* `POLY.MvPolynomial.derivation_aeval`: the chain rule for a derivation.
* `POLY.SymmetricAlgebra.jacobian_aeval`: the Jacobian of a substitution.
* `POLY.SymmetricAlgebra.map_jacobian_ne_zero`: the Jacobian criterion along a ring map.
* `POLY.MvPolynomial.leibniz_aeval_eq_zero`: a derivation killing generators kills polynomials
  in them.
* `POLY.MvPolynomial.aeval_det_pderiv_notMem`: the Jacobian criterion along a prime.
* `POLY.Representation.jacobian_ne_zero_of_surjective_aeval`: generating invariants have nonzero
  Jacobian.

The Jacobian is TauCeti's `SymmetricAlgebra.jacobian`, with its multiplicativity
`SymmetricAlgebra.jacobian_def`.
-/

public section

open MvPolynomial

namespace POLY

namespace MvPolynomial

variable {K A σ : Type*} [CommRing K] [CommRing A] [Algebra K A] [Fintype σ]

/-- **The chain rule for a derivation.** A `K`-derivation `D` of `A` differentiates the value of a
polynomial `P` at `x` as `∑ₖ (∂P/∂Xₖ)(x) · D (x k)`. -/
theorem derivation_aeval (D : Derivation K A A) (x : σ → A) (P : _root_.MvPolynomial σ K) :
    D (aeval x P) = ∑ k, aeval x (pderiv k P) * D (x k) := by
  classical
  induction P using _root_.MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp [hp, hq, Finset.sum_add_distrib, add_mul]
  | mul_X p k hp =>
    simp only [map_mul, aeval_X, Derivation.leibniz, smul_eq_mul, hp, Derivation.leibniz,
      pderiv_X, Pi.single_apply, mul_ite, mul_one, mul_zero, map_add, add_mul,
      Finset.sum_add_distrib, Finset.mul_sum]
    simp [mul_comm, mul_left_comm, apply_ite (aeval x), Finset.sum_ite_eq]

variable {S R : Type*} [CommRing S] [Algebra K S]

omit [Fintype σ] in
/-- A derivation along `φ` which kills `K` and every `y i` kills every polynomial expression in
the `y i`. -/
theorem leibniz_aeval_eq_zero [CommRing R] {φ : S →+* R} {δ : S →+ R}
    (hδ : ∀ x y, δ (x * y) = φ x * δ y + φ y * δ x) (hK : ∀ a : K, δ (algebraMap K S a) = 0)
    {y : σ → S} (hy : ∀ i, δ (y i) = 0) (p : _root_.MvPolynomial σ K) : δ (aeval y p) = 0 := by
  induction p using _root_.MvPolynomial.induction_on with
  | C a => rw [aeval_C, hK]
  | add p q hp hq => rw [map_add, map_add, hp, hq, add_zero]
  | mul_X p i hp => rw [map_mul, aeval_X, hδ, hp, hy, mul_zero, mul_zero, add_zero]

variable [Field R] [DecidableEq σ]

/-- **The Jacobian criterion along a prime.** Let `c` be polynomial generators of a `K`-algebra
`S` and let `φ : S → R` be a ring map to a field. If every derivation of `S` along `φ` which kills
`K` and the elements `Pᵢ(c)` vanishes, then `φ` does not kill the Jacobian `det(∂Pᵢ/∂Xₖ)(c)`.
Otherwise a nonzero vector `v` in the kernel of the Jacobian matrix modulo `φ` gives the nonzero
derivation `s ↦ ∑ₖ vₖ φ((∂s/∂Xₖ)(c))`. -/
theorem aeval_det_pderiv_notMem {c : σ → S}
    (hc : Function.Bijective (aeval (R := K) c)) (P : σ → _root_.MvPolynomial σ K) (φ : S →+* R)
    (h : ∀ δ : S →+ R, (∀ x y, δ (x * y) = φ x * δ y + φ y * δ x) →
      (∀ a : K, δ (algebraMap K S a) = 0) → (∀ i, δ (aeval c (P i)) = 0) → δ = 0) :
    φ (aeval c (Matrix.of fun i k ↦ pderiv k (P i)).det) ≠ 0 := by
  intro h0
  let e := AlgEquiv.ofBijective (aeval (R := K) c) hc
  have he (s : S) : aeval c (e.symm s) = s := e.apply_symm_apply s
  set M : Matrix σ σ R := Matrix.of fun i k ↦ φ (aeval c (pderiv k (P i)))
  have hM : M.det = 0 := by
    rw [← h0, AlgHom.map_det, RingHom.map_det]
    rfl
  obtain ⟨v, hv0, hv⟩ := Matrix.exists_mulVec_eq_zero_iff.2 hM
  -- The derivation `s ↦ ∑ₖ vₖ φ((∂s/∂Xₖ)(c))`.
  let δ : S →+ R :=
    { toFun s := ∑ k, v k * φ (aeval c (pderiv k (e.symm s)))
      map_zero' := by simp
      map_add' s t := by simp [mul_add, Finset.sum_add_distrib] }
  have hδ (s : S) : δ s = ∑ k, v k * φ (aeval c (pderiv k (e.symm s))) := rfl
  have hδ0 := h δ (fun s t ↦ by
      simp only [hδ, map_mul, Derivation.leibniz, smul_eq_mul, map_add, he, mul_add,
        Finset.sum_add_distrib, Finset.mul_sum]
      congr 1 <;> exact Finset.sum_congr rfl fun _ _ ↦ by ring)
    (fun a ↦ by
      have : e.symm (algebraMap K S a) = C a := e.symm_apply_eq.2 (by simp [e])
      simp [hδ, this])
    (fun i ↦ by
      have : e.symm (aeval c (P i)) = P i := e.symm_apply_apply (P i)
      rw [hδ, this]
      simpa [M, Matrix.mulVec, dotProduct, mul_comm] using congrFun hv i)
  refine hv0 (funext fun k ↦ ?_)
  have hk := congrArg (· (c k)) hδ0
  have : e.symm (c k) = X k := e.symm_apply_eq.2 (by simp [e])
  simpa [hδ, this, pderiv_X, Pi.single_apply] using hk

end MvPolynomial

namespace SymmetricAlgebra

open _root_.SymmetricAlgebra

variable {K M n : Type*} [CommRing K] [AddCommGroup M] [Module K M] [Fintype n] [DecidableEq n]

/-- **The Jacobian of a substitution.** For `h : n → Sym M` and polynomials `P : n → K[Yₖ]`, the
Jacobian of the family `Pᵢ(h)` is `det(∂Pᵢ/∂Yₖ)(h)` times the Jacobian of `h`. -/
theorem jacobian_aeval (b : Module.Basis n K M) (h : n → SymmetricAlgebra K M)
    (P : n → _root_.MvPolynomial n K) :
    jacobian b (fun i ↦ aeval h (P i)) =
      aeval h (Matrix.of fun i k ↦ MvPolynomial.pderiv k (P i)).det * jacobian b h := by
  have hmat : jacobianMatrix b (fun i ↦ aeval h (P i)) =
      (Matrix.of fun i k ↦ aeval h (MvPolynomial.pderiv k (P i))) * jacobianMatrix b h := by
    ext i j
    rw [jacobianMatrix_apply, POLY.MvPolynomial.derivation_aeval, Matrix.mul_apply]
    simp only [Matrix.of_apply, jacobianMatrix_apply]
  rw [jacobian_def, hmat, Matrix.det_mul, AlgHom.map_det, jacobian_def]
  rfl

/-- **The Jacobian criterion along a ring map.** Let `b` be a basis of `M` and `φ : Sym M → R` a
ring map to a field. If every derivation of `Sym M` along `φ` which kills `K` and every `f i`
vanishes, then `φ` does not kill the Jacobian of `f`. Otherwise a nonzero vector `v` in the kernel
of the Jacobian matrix modulo `φ` gives the nonzero derivation `s ↦ ∑ₖ vₖ φ(∂s/∂bₖ)`. -/
theorem map_jacobian_ne_zero {R : Type*} [Field R] (b : Module.Basis n K M)
    (f : n → SymmetricAlgebra K M) (φ : SymmetricAlgebra K M →+* R)
    (h : ∀ δ : SymmetricAlgebra K M →+ R, (∀ x y, δ (x * y) = φ x * δ y + φ y * δ x) →
      (∀ a : K, δ (algebraMap K _ a) = 0) → (∀ i, δ (f i) = 0) → δ = 0) :
    φ (jacobian b f) ≠ 0 := by
  intro h0
  set M' : Matrix n n R := φ.mapMatrix (jacobianMatrix b f)
  have hM : M'.det = 0 := by rw [← RingHom.map_det, ← jacobian_def, h0]
  obtain ⟨v, hv0, hv⟩ := Matrix.exists_mulVec_eq_zero_iff.2 hM
  let δ : SymmetricAlgebra K M →+ R :=
    { toFun s := ∑ k, v k * φ (pderiv (b.coord k) s)
      map_zero' := by simp
      map_add' s t := by simp [mul_add, Finset.sum_add_distrib] }
  have hδ (s : SymmetricAlgebra K M) : δ s = ∑ k, v k * φ (pderiv (b.coord k) s) := rfl
  have hδ0 := h δ (fun s t ↦ by
      simp only [hδ, Derivation.leibniz, smul_eq_mul, map_add, map_mul, mul_add,
        Finset.sum_add_distrib, Finset.mul_sum]
      congr 1 <;> exact Finset.sum_congr rfl fun _ _ ↦ by ring)
    (fun a ↦ by simp [hδ])
    (fun i ↦ by
      rw [hδ]
      simpa [M', Matrix.mulVec, dotProduct, mul_comm] using congrFun hv i)
  refine hv0 (funext fun k ↦ ?_)
  have hk := congrArg (· (ι K M (b k))) hδ0
  simpa [hδ, Finsupp.single_apply] using hk

end SymmetricAlgebra

namespace Representation

open _root_.SymmetricAlgebra _root_.Representation

variable {K G M n : Type*} [Field K] [Group G] [Finite G] [AddCommGroup M] [Module K M]
  [Fintype n] [DecidableEq n] (ρ : _root_.Representation K G M)

/-- **Generating invariants have nonzero Jacobian.** For a finite group acting linearly on a vector
space `M`, if a family `f` of invariants, indexed like a basis `b` of `M`, generates the invariant
subalgebra, then its Jacobian is nonzero. No assumption on the characteristic is needed: a
derivation killing the invariants kills `Sym M`, which is separable over them. -/
theorem jacobian_ne_zero_of_surjective_aeval (b : Module.Basis n K M)
    {f : n → ρ.symmetricAlgebraInvariants}
    (hf : Function.Surjective (_root_.MvPolynomial.aeval (R := K) f)) :
    jacobian b (fun i ↦ (f i : SymmetricAlgebra K M)) ≠ 0 := by
  classical
  let := Fintype.ofFinite G
  let := ρ.symmetricAlgebraMulSemiringAction
  have := Module.Free.of_basis b
  intro h
  rw [jacobian_def] at h
  obtain ⟨v, hv0, hv⟩ := Matrix.exists_mulVec_eq_zero_iff.2 h
  let D : Derivation K (SymmetricAlgebra K M) (SymmetricAlgebra K M) :=
    ∑ k, v k • _root_.SymmetricAlgebra.pderiv (b.coord k)
  -- `D` kills the invariants, which are generated by the `f i`.
  have hD (x : SymmetricAlgebra K M) (hx : x ∈ ρ.symmetricAlgebraInvariants) : D x = 0 := by
    obtain ⟨p, hp⟩ := hf ⟨x, hx⟩
    have hx' : x = aeval (fun i ↦ (f i : SymmetricAlgebra K M)) p :=
      (congrArg Subtype.val hp).symm.trans (DFunLike.congr_fun
        (_root_.MvPolynomial.comp_aeval (f := f) ρ.symmetricAlgebraInvariants.val) p)
    rw [hx', POLY.MvPolynomial.derivation_aeval]
    refine Finset.sum_eq_zero fun i _ ↦ ?_
    have hi := congrFun hv i
    simp only [Matrix.mulVec, dotProduct, jacobianMatrix_apply] at hi
    rw [mul_eq_zero_of_right]
    simpa [D, mul_comm] using hi
  -- The kernel of `ρ` acts trivially, and the other elements move a degree-one element.
  have hD0 : D.toAddMonoidHom = 0 := POLY.Leibniz.eq_zero_of_forall_exists_smul_sub_notMem
    (Q := ⊥) (ι := RingHom.id _) Function.injective_id (fun x hx ↦ ⟨x, rfl⟩)
    (φ := RingHom.id _) (fun x hx ↦ by simpa using hx)
    (fun x y ↦ by simp [Derivation.leibniz])
    (fun x hx ↦ hD x ((ρ.mem_symmetricAlgebraInvariants x).2 hx)) (MonoidHom.ker ρ)
    (fun x g hg ↦ by
      rw [symmetricAlgebraMulSemiringAction_smul]
      exact ρ.symmetricAlgebra_apply_of_mem_ker hg x)
    (fun g hg ↦ by
      obtain ⟨m, hm⟩ : ∃ m, ρ g m ≠ m := by
        by_contra! hall
        exact hg (MonoidHom.mem_ker.2 (LinearMap.ext hall))
      refine ⟨ι K M m, ?_⟩
      rw [symmetricAlgebraMulSemiringAction_smul, RingHom.id_apply, symmetricAlgebra_ι,
        Ideal.mem_bot, sub_eq_zero]
      exact fun h' ↦ hm (ι_injective K M h'))
  refine hv0 (funext fun j ↦ ?_)
  have := congrArg (· (ι K M (b j))) hD0
  simpa [D, Finsupp.single_apply, Derivation.coe_sum_linearMap] using this

end Representation

end POLY
