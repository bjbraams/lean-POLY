/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import POLY.Composition.CommutingNormalForm
public import POLY.Composition.Engstrom

import POLY.Composition.Luroth

/-!
# The Euclidean descent for commuting polynomials

Let `K` be a field of characteristic zero. If `f, g ∈ K[x]` satisfy `f ∘ g = g ∘ f`, then
`f ∘ g` lies in `K(f) ∩ K(g)`, so Engstrom's theorem applies:
`K(f) ∩ K(g) = K(A)` with `deg A = lcm(deg f, deg g)` and `K(f, g) = K(B)` with
`deg B = gcd(deg f, deg g)`. When `deg f ∣ deg g` the first statement gives `g = g₁ ∘ f`, and
`g₁` again commutes with `f`. Repeating this step as in the Euclidean algorithm reduces Ritt's
theorem on commuting polynomials to the case of a linear polynomial, treated in
`POLY.Polynomial.rittCommutingNormalForm_of_natDegree_eq_one`, and to the case where neither
degree divides the other.

## Main results

* `POLY.Polynomial.exists_comp_eq_of_comp_comm_of_dvd`: `g = g₁ ∘ f` when `f, g` commute and
  `deg f ∣ deg g`.
* `POLY.Polynomial.exists_comp_eq_comp_of_comp_comm`: commuting `f, g` have a common right
  component of degree `gcd(deg f, deg g)`.
* `POLY.Polynomial.rittCommutingNormalForm_of_forall_not_dvd`: Ritt's theorem follows from its
  case `deg f ∤ deg g`, `deg g ∤ deg f`.
-/

public section

open Polynomial IntermediateField

namespace POLY

namespace Polynomial

variable {K : Type*} [Field K]

local notation "↑ₚ" p => algebraMap K[X] (_root_.RatFunc K) p

/-- For commuting `f, g`, the composite `f ∘ g` lies in `K(f) ∩ K(g)`. -/
theorem exists_mem_inf_of_comp_comm [CharZero K] {f g : K[X]} (hf : 0 < f.natDegree)
    (hg : 0 < g.natDegree) (hfg : f.comp g = g.comp f) :
    ∃ P : K[X], 0 < P.natDegree ∧ (P.natDegree : K) ≠ 0 ∧
      (↑ₚ P) ∈ K⟮↑ₚ f⟯ ⊓ K⟮↑ₚ g⟯ := by
  refine ⟨f.comp g, by rw [natDegree_comp]; positivity, by
    rw [natDegree_comp]; exact_mod_cast (Nat.mul_pos hf hg).ne', ?_, ?_⟩
  · rw [hfg]
    exact RatFunc.comp_mem_adjoin g f
  · exact RatFunc.comp_mem_adjoin f g

/-- **Divisible degrees.** If `f, g` commute and `deg f ∣ deg g`, then `g = g₁ ∘ f` for a
polynomial `g₁`. -/
theorem exists_comp_eq_of_comp_comm_of_dvd [CharZero K] {f g : K[X]} (hf : 0 < f.natDegree)
    (hg : 0 < g.natDegree) (hfg : f.comp g = g.comp f) (hdvd : f.natDegree ∣ g.natDegree) :
    ∃ g₁ : K[X], g = g₁.comp f := by
  obtain ⟨A, -, hA, -, hAdeg, -⟩ := RatFunc.engstrom hf hg (exists_mem_inf_of_comp_comm hf hg hfg)
  rw [Nat.lcm_eq_right hdvd] at hAdeg
  have hAf : (↑ₚ A) ∈ K⟮↑ₚ f⟯ := (hA ▸ mem_adjoin_simple_self K _ : (↑ₚ A) ∈ K⟮↑ₚ f⟯ ⊓ K⟮↑ₚ g⟯).1
  have hAg : (↑ₚ A) ∈ K⟮↑ₚ g⟯ := (hA ▸ mem_adjoin_simple_self K _ : (↑ₚ A) ∈ K⟮↑ₚ f⟯ ⊓ K⟮↑ₚ g⟯).2
  obtain ⟨u, hu⟩ := (RatFunc.mem_adjoin_polynomial_iff hg A).mp hAg
  obtain ⟨w, hw⟩ := (RatFunc.mem_adjoin_polynomial_iff hf A).mp hAf
  have hu1 : u.natDegree = 1 := by
    have := congrArg natDegree hu
    rw [natDegree_comp, hAdeg] at this
    exact (Nat.mul_eq_right hg.ne').mp this.symm
  obtain ⟨u', -, -, hu'u⟩ := exists_comp_eq_X_of_natDegree_eq_one hu1
  refine ⟨u'.comp w, ?_⟩
  rw [comp_assoc, ← hw, hu, ← comp_assoc, hu'u, X_comp]

/-- **A common right component.** Commuting nonconstant `f, g` can be written `f = f₀ ∘ h`,
`g = g₀ ∘ h` with `deg h = gcd(deg f, deg g)`. -/
theorem exists_comp_eq_comp_of_comp_comm [CharZero K] {f g : K[X]} (hf : 0 < f.natDegree)
    (hg : 0 < g.natDegree) (hfg : f.comp g = g.comp f) :
    ∃ h f₀ g₀ : K[X], h.natDegree = Nat.gcd f.natDegree g.natDegree ∧ f = f₀.comp h ∧
      g = g₀.comp h := by
  obtain ⟨-, B, -, hB, -, hBdeg⟩ := RatFunc.engstrom hf hg (exists_mem_inf_of_comp_comm hf hg hfg)
  have hB0 : 0 < B.natDegree := by rw [hBdeg]; exact Nat.gcd_pos_of_pos_left _ hf
  obtain ⟨f₀, hf₀⟩ := (RatFunc.mem_adjoin_polynomial_iff hB0 f).mp
    (hB ▸ subset_adjoin K _ (Set.mem_insert _ _))
  obtain ⟨g₀, hg₀⟩ := (RatFunc.mem_adjoin_polynomial_iff hB0 g).mp
    (hB ▸ subset_adjoin K _ (Set.mem_insert_of_mem _ rfl))
  exact ⟨B, f₀, g₀, hBdeg, hf₀, hg₀⟩

/-- Cancelling a common right factor in a commutation: if `f` commutes with `g₁ ∘ f`, then `f`
commutes with `g₁`. -/
theorem comp_comm_of_comp_comm_comp {f g₁ : K[X]} (hf : 0 < f.natDegree)
    (h : f.comp (g₁.comp f) = (g₁.comp f).comp f) : f.comp g₁ = g₁.comp f :=
  comp_right_cancel (by rw [comp_assoc, h, comp_assoc]) hf

/-- **The Euclidean descent.** Let `K` be algebraically closed of characteristic zero. If Ritt's
normal form holds for all commuting pairs of degrees `≥ 2` neither of which divides the other, then
it holds for all commuting `f, g` with `deg f ≥ 2` and `deg g ≥ 1`. -/
theorem rittCommutingNormalForm_of_forall_not_dvd [IsAlgClosed K] [CharZero K]
    (hC : ∀ f g : K[X], 2 ≤ f.natDegree → 2 ≤ g.natDegree → ¬f.natDegree ∣ g.natDegree →
      ¬g.natDegree ∣ f.natDegree → f.comp g = g.comp f → RittCommutingNormalForm f g)
    {f g : K[X]} (hf : 2 ≤ f.natDegree) (hg : 1 ≤ g.natDegree) (hfg : f.comp g = g.comp f) :
    RittCommutingNormalForm f g := by
  induction hN : f.natDegree + g.natDegree using Nat.strong_induction_on generalizing f g with
  | _ N ih =>
  rcases Nat.lt_or_ge g.natDegree 2 with hg1 | hg2
  · exact rittCommutingNormalForm_of_natDegree_eq_one hf (by omega) hfg
  by_cases hfd : f.natDegree ∣ g.natDegree
  · obtain ⟨g₁, rfl⟩ := exists_comp_eq_of_comp_comm_of_dvd (by omega) (by omega) hfg hfd
    have hg₁ : 1 ≤ g₁.natDegree := by
      rw [natDegree_comp] at hg2
      by_contra h0
      rw [show g₁.natDegree = 0 by omega, zero_mul] at hg2
      omega
    have hlt : g₁.natDegree < (g₁.comp f).natDegree := by
      rw [natDegree_comp]; nlinarith
    exact (ih _ (by omega) hf hg₁ (comp_comm_of_comp_comm_comp (by omega) hfg) rfl).comp_right
      hf hg₁ hfg
  by_cases hgd : g.natDegree ∣ f.natDegree
  · obtain ⟨f₁, rfl⟩ := exists_comp_eq_of_comp_comm_of_dvd (by omega) (by omega) hfg.symm hgd
    have hf₁ : 1 ≤ f₁.natDegree := by
      rw [natDegree_comp] at hf
      by_contra h0
      rw [show f₁.natDegree = 0 by omega, zero_mul] at hf
      omega
    have hlt : f₁.natDegree < (f₁.comp g).natDegree := by
      rw [natDegree_comp]; nlinarith
    exact (ih _ (by omega) hg2 hf₁ (comp_comm_of_comp_comm_comp (by omega) hfg.symm) rfl).comp_left
      hg2 hf₁ hfg
  exact hC f g hf hg2 hfd hgd hfg

end Polynomial

end POLY
