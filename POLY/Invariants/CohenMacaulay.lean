/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import Mathlib.RingTheory.AlgebraicIndependent.Defs
public import TauCeti.RepresentationTheory.SymmetricAlgebra.Basic
public import TauCeti.RingTheory.CohenMacaulay.Ring

/-!
# The Cohen–Macaulay property of invariant rings and the Hironaka decomposition

Let `K` be a field and `G` a finite group acting linearly on a finite-dimensional `K`-vector
space `V`, with `|G|` invertible in `K`, and let `R = K[x]^G = Sym(V*)^G` be the ring of
polynomial invariants, `n = dim V`. Then (synopsis item 14.7):

* (Hochster–Eagon) `R` is a Cohen–Macaulay ring;
* homogeneous primary invariants `θ₁, …, θₙ` of positive degree exist, over whose subalgebra
  `K[θ]` the ring `R` is a finitely generated module;
* any such `θ₁, …, θₙ` are algebraically independent and `R` is a free `K[θ]`-module,
  `R = ⨁ⱼ K[θ] ηⱼ`, with homogeneous secondary invariants `η₀ = 1, η₁, …, η_s`;
* if the action is faithful, with `dᵢ = deg θᵢ` and `eⱼ = deg ηⱼ`, the number of secondary
  invariants is `d₁ ⋯ dₙ / |G|` and `∑ⱼ t ^ eⱼ = H_G(t) ∏ᵢ (1 - t ^ dᵢ)`, where
  `H_G(t) = ∑ₖ dim_K R_k tᵏ` is the Hilbert series of `R`.

The sources state the last item in characteristic `0`; it holds whenever `|G|` is invertible
(the Hilbert series identity is a consequence of the homogeneous basis, and the count compares
the ranks of `K[x]` and `R` over `K[θ]` with `[K(x) : K(x)^G] = |G|`).

The primary invariants are taken inside the type `R`, so that `K[θ] = Algebra.adjoin K (range θ)`
is a subalgebra of `R` and `R` is a module over it. Homogeneity refers to TauCeti's grading
`TauCeti.SymmetricAlgebra.homogeneousSubmodule` of the symmetric algebra, and the Cohen–Macaulay
property is TauCeti's `TauCeti.Ring.IsCohenMacaulay`.

## Main results

* `POLY.Representation.isCohenMacaulay_symmetricAlgebraInvariants_dual`: Hochster–Eagon.
* `POLY.Representation.exists_primaryInvariants`: existence of primary invariants.
* `POLY.Representation.algebraicIndependent_of_primaryInvariants`: they are algebraically
  independent.
* `POLY.Representation.exists_hironakaDecomposition` and
  `POLY.Representation.free_of_primaryInvariants`: the Hironaka decomposition.
* `POLY.Representation.card_mul_card_secondary_eq_prod` and
  `POLY.Representation.sum_X_pow_degree_secondary_eq`: the number and degrees of the secondary
  invariants.

## References

* D. J. Benson, *Polynomial Invariants of Finite Groups*, Theorem 2.2.7, p. 17, and
  Theorems 4.3.5 and 4.3.6, p. 51.
* B. Sturmfels, *Algorithms in Invariant Theory*, Theorem 2.3.1, p. 38, Theorem 2.3.5, p. 40,
  and Proposition 2.3.6, p. 41.
-/

public section

open Module TauCeti.SymmetricAlgebra

namespace POLY

namespace Representation

variable {K G V : Type*} [Field K] [Group G] [Fintype G] [Invertible (Fintype.card G : K)]
  [AddCommGroup V] [Module K V] [FiniteDimensional K V] (ρ : _root_.Representation K G V)

/-- **The Hochster–Eagon theorem.** For a finite group acting linearly on a finite-dimensional
vector space `V` over a field in which `|G|` is invertible, the ring of polynomial invariants
`Sym(V*)^G` is Cohen–Macaulay. Benson, Theorem 4.3.6, p. 51. -/
theorem isCohenMacaulay_symmetricAlgebraInvariants_dual :
    TauCeti.Ring.IsCohenMacaulay ρ.dual.symmetricAlgebraInvariants := by
  sorry

/-- **Existence of primary invariants** (graded Noether normalization). There are `dim V`
homogeneous invariants of positive degree over whose subalgebra the ring of polynomial
invariants is a finitely generated module. Benson, Theorem 2.2.7, p. 17; Sturmfels,
Theorem 2.3.1, p. 38. -/
theorem exists_primaryInvariants :
    ∃ θ : Fin (finrank K V) → ρ.dual.symmetricAlgebraInvariants,
      (∀ i, ∃ d, 0 < d ∧ (θ i : SymmetricAlgebra K (Dual K V)) ∈
        homogeneousSubmodule K (Dual K V) d) ∧
        Module.Finite (Algebra.adjoin K (Set.range θ)) ρ.dual.symmetricAlgebraInvariants := by
  sorry

variable {ρ} {θ : Fin (finrank K V) → ρ.dual.symmetricAlgebraInvariants}

/-- Primary invariants are algebraically independent: `dim V` homogeneous invariants of positive
degree over which the invariant ring is a finite module generate a polynomial subalgebra.
Sturmfels, Theorem 2.3.1, p. 38. -/
theorem algebraicIndependent_of_primaryInvariants
    (hθ : ∀ i, ∃ d, 0 < d ∧ (θ i : SymmetricAlgebra K (Dual K V)) ∈
      homogeneousSubmodule K (Dual K V) d)
    (hfin : Module.Finite (Algebra.adjoin K (Set.range θ)) ρ.dual.symmetricAlgebraInvariants) :
    AlgebraicIndependent K θ := by
  sorry

/-- **The Hironaka decomposition.** If `θ₁, …, θₙ` are primary invariants, then the ring of
polynomial invariants is a free module over `K[θ]` with a basis of homogeneous secondary
invariants `η₀ = 1, η₁, …, η_s`. Benson, Theorems 4.3.5 and 4.3.6, p. 51; Sturmfels,
Theorem 2.3.5, p. 40. -/
theorem exists_hironakaDecomposition
    (hθ : ∀ i, ∃ d, 0 < d ∧ (θ i : SymmetricAlgebra K (Dual K V)) ∈
      homogeneousSubmodule K (Dual K V) d)
    (hfin : Module.Finite (Algebra.adjoin K (Set.range θ)) ρ.dual.symmetricAlgebraInvariants) :
    ∃ (s : ℕ) (η : Fin (s + 1) → ρ.dual.symmetricAlgebraInvariants) (e : Fin (s + 1) → ℕ),
      η 0 = 1 ∧
        (∀ j, (η j : SymmetricAlgebra K (Dual K V)) ∈ homogeneousSubmodule K (Dual K V) (e j)) ∧
        LinearIndependent (Algebra.adjoin K (Set.range θ)) η ∧
        Submodule.span (Algebra.adjoin K (Set.range θ)) (Set.range η) = ⊤ := by
  sorry

/-- The ring of polynomial invariants is a free module over the subalgebra generated by any
system of primary invariants. Benson, Theorems 4.3.5 and 4.3.6, p. 51. -/
theorem free_of_primaryInvariants
    (hθ : ∀ i, ∃ d, 0 < d ∧ (θ i : SymmetricAlgebra K (Dual K V)) ∈
      homogeneousSubmodule K (Dual K V) d)
    (hfin : Module.Finite (Algebra.adjoin K (Set.range θ)) ρ.dual.symmetricAlgebraInvariants) :
    Module.Free (Algebra.adjoin K (Set.range θ)) ρ.dual.symmetricAlgebraInvariants := by
  obtain ⟨s, η, -, -, -, hli, hsp⟩ := exists_hironakaDecomposition hθ hfin
  exact Module.Free.of_basis (Basis.mk hli hsp.ge)

variable {d : Fin (finrank K V) → ℕ} {s : ℕ} {η : Fin (s + 1) → ρ.dual.symmetricAlgebraInvariants}
  {e : Fin (s + 1) → ℕ}

/-- **The number of secondary invariants.** For a faithful action, if primary invariants `θᵢ`
of degrees `dᵢ` and homogeneous secondary invariants `η₀, …, η_s` form a Hironaka
decomposition, then `|G| (s + 1) = d₁ ⋯ dₙ`. Sturmfels, Proposition 2.3.6, p. 41. -/
theorem card_mul_card_secondary_eq_prod (hρ : Function.Injective ρ)
    (hθ : ∀ i, (θ i : SymmetricAlgebra K (Dual K V)) ∈ homogeneousSubmodule K (Dual K V) (d i))
    (hη : ∀ j, (η j : SymmetricAlgebra K (Dual K V)) ∈ homogeneousSubmodule K (Dual K V) (e j))
    (hli : LinearIndependent (Algebra.adjoin K (Set.range θ)) η)
    (hsp : Submodule.span (Algebra.adjoin K (Set.range θ)) (Set.range η) = ⊤) :
    Fintype.card G * (s + 1) = ∏ i, d i := by
  sorry

/-- **The degrees of the secondary invariants.** If primary invariants `θᵢ` of degrees `dᵢ` and
homogeneous secondary invariants `ηⱼ` of degrees `eⱼ` form a Hironaka decomposition, then
`∑ⱼ t ^ eⱼ = H_G(t) ∏ᵢ (1 - t ^ dᵢ)`, where `H_G(t) = ∑ₖ dim_K (Sym(V*)^G)ₖ tᵏ`. Sturmfels,
Proposition 2.3.6, p. 41. -/
theorem sum_X_pow_degree_secondary_eq
    (hθ : ∀ i, (θ i : SymmetricAlgebra K (Dual K V)) ∈ homogeneousSubmodule K (Dual K V) (d i))
    (hη : ∀ j, (η j : SymmetricAlgebra K (Dual K V)) ∈ homogeneousSubmodule K (Dual K V) (e j))
    (hli : LinearIndependent (Algebra.adjoin K (Set.range θ)) η)
    (hsp : Submodule.span (Algebra.adjoin K (Set.range θ)) (Set.range η) = ⊤) :
    ∑ j, (PowerSeries.X : PowerSeries ℤ) ^ e j =
      PowerSeries.mk (fun k ↦ (finrank K
          ↥(Subalgebra.toSubmodule ρ.dual.symmetricAlgebraInvariants ⊓
            homogeneousSubmodule K (Dual K V) k) : ℤ)) *
        ∏ i, (1 - PowerSeries.X ^ d i) := by
  sorry

end Representation

end POLY
