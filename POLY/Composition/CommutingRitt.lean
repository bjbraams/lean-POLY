/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import POLY.Composition.CommutingConj
public import POLY.Composition.CommutingDegrees
public import POLY.Composition.CommutingEuclid

/-!
# Ritt's theorem on commuting polynomials

Commuting complex polynomials `f, g` of degrees `m, n ≥ 2` are conjugate to `(xᵐ, ε xⁿ)` with
`εᵐ⁻¹ = 1`, to `(σ Tₘ, τ Tₙ)` with `σ, τ = ±1` and `σⁿ⁻¹ = τᵐ⁻¹`, or to `(ε₁ R^{∘k}, ε₂ R^{∘l})`
with `R = x P(x^q)` and `ε₁^q = ε₂^q = 1` (J. F. Ritt, 1923). The proof follows G. Dorfer and
H. Woracek: the Euclidean descent `g = g₁ ∘ f` of `POLY.Composition.CommutingEuclid` reduces the
theorem to the case where neither degree divides the other. There iterates `F = f^{∘a}`,
`G = g^{∘b}` with `deg G < deg F < (3/2) deg G` exist (`POLY.Composition.CommutingDegrees`), `F` is
conjugate to a monomial or to a signed Chebyshev polynomial (`POLY.Composition.CommutingConj`),
and the commutants of these polynomials give the normal form of `(f, g)`
(`POLY.Composition.CommutingNormalForm`).

## Main results

* `POLY.Polynomial.natDegree_iterate_comp_X`, `POLY.Polynomial.comp_iterate_comp_X`: iterates.
* `POLY.Polynomial.rittCommutingNormalForm_of_not_dvd`: the case `deg f ∤ deg g`,
  `deg g ∤ deg f`.
* `POLY.Polynomial.ritt_commuting`: Ritt's classification.

## References

* V. V. Prasolov, *Polynomials*, Springer (2004), Theorem 3.4.4, p. 103.
* G. Dorfer and H. Woracek, *Formal power series and some theorems of J. F. Ritt in arbitrary
  characteristic*, Monatsh. Math. 127 (1999), 277–293, Theorem 5.1.
-/

public section

open Polynomial

namespace POLY

namespace Polynomial

/-- The degree of the `k`-th iterate of `f`. -/
theorem natDegree_iterate_comp_X (f : ℂ[X]) (k : ℕ) :
    ((fun h : ℂ[X] ↦ h.comp f)^[k] X).natDegree = f.natDegree ^ k := by
  induction k with
  | zero => simp
  | succ k ih => rw [Function.iterate_succ_apply', natDegree_comp, ih, pow_succ]

/-- A polynomial commuting with `f` commutes with every iterate of `f`. -/
theorem comp_iterate_comp_X {f u : ℂ[X]} (h : u.comp f = f.comp u) (k : ℕ) :
    u.comp ((fun h : ℂ[X] ↦ h.comp f)^[k] X) = ((fun h : ℂ[X] ↦ h.comp f)^[k] X).comp u := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply', ← comp_assoc, ih, comp_assoc, h, comp_assoc]

/-- **Ritt's theorem, the case of non-divisible degrees.** If commuting complex polynomials
`f, g` of degrees `m, n ≥ 2` satisfy `m ∤ n` and `n ∤ m`, then `(f, g)` is conjugate to
`(xᵐ, ε xⁿ)` or to `(σ Tₘ, τ Tₙ)` (Dorfer–Woracek, Theorem 5.1, Steps 3–7). -/
theorem rittCommutingNormalForm_of_not_dvd {f g : ℂ[X]} (hf : 2 ≤ f.natDegree)
    (hg : 2 ≤ g.natDegree) (hfd : ¬f.natDegree ∣ g.natDegree) (hgd : ¬g.natDegree ∣ f.natDegree)
    (hfg : f.comp g = g.comp f) : RittCommutingNormalForm f g := by
  set m := f.natDegree
  set n := g.natDegree
  obtain ⟨a, b, ha, hb, hlt, hlt'⟩ := POLY.Nat.exists_pow_lt_pow_lt hf hg
    fun a b _ hb ↦ POLY.Nat.pow_ne_pow_of_not_dvd (by omega) (by omega) hfd hgd hb
  set F := (fun h : ℂ[X] ↦ h.comp f)^[a] X
  set G := (fun h : ℂ[X] ↦ h.comp g)^[b] X
  have hF : F.natDegree = m ^ a := natDegree_iterate_comp_X f a
  have hG : G.natDegree = n ^ b := natDegree_iterate_comp_X g b
  have hfF : f.comp F = F.comp f := comp_iterate_comp_X rfl a
  have hgF : g.comp F = F.comp g := comp_iterate_comp_X hfg.symm a
  have hfG : f.comp G = G.comp f := comp_iterate_comp_X hfg b
  have hFG : F.comp G = G.comp F := (comp_iterate_comp_X hfG.symm a).symm
  obtain ⟨p, q, hM, hN, hpq, hq, hqp, hp2⟩ :=
    POLY.Nat.exists_pow_gcd (Nat.one_le_pow _ _ (by omega)) hlt hlt'
  set d := Nat.gcd (m ^ a) (n ^ b)
  have hd : 1 ≤ d := Nat.gcd_pos_of_pos_left _ (Nat.pow_pos (by omega))
  obtain ⟨l, hl, ⟨c, hc, hlF⟩ | ⟨σ, hσ, hlF⟩⟩ :=
    exists_conj_of_comp_comm_of_lt hd hq hqp hp2 hpq (hF.trans hM) (hG.trans hN) hFG
  · exact rittCommutingNormalForm_of_comp_comm_monomial hf (by omega)
      (by rw [hF]; exact le_trans hf (Nat.le_self_pow (by omega) m)) hc hl hlF hfF hgF hfg
  · exact rittCommutingNormalForm_of_comp_comm_chebyshev (by omega) (by omega)
      (by rw [hF]; exact le_trans hf (Nat.le_self_pow (by omega) m)) hσ hl hlF hfF hgF hfg

/-- **Ritt's theorem on commuting polynomials.** If complex polynomials `f, g` of degrees
`m ≥ 2` and `n ≥ 2` commute, then `(f, g)` is conjugate to `(xᵐ, ε xⁿ)` with `εᵐ⁻¹ = 1`, to
`(σ Tₘ, τ Tₙ)` with `σ, τ ∈ {1, -1}` and `σⁿ⁻¹ = τᵐ⁻¹`, or to `(ε₁ R^{∘k}, ε₂ R^{∘l})` where
`R = x P(x^q)` for a polynomial `P` and `q ≥ 1`, and `ε₁^q = ε₂^q = 1`
(Prasolov, Theorem 3.4.4, p. 103). -/
theorem ritt_commuting {f g : ℂ[X]} (hf : 2 ≤ f.natDegree) (hg : 2 ≤ g.natDegree)
    (hfg : f.comp g = g.comp f) :
    (∃ ε : ℂ, ε ^ (f.natDegree - 1) = 1 ∧
        IsConjugate f g (X ^ f.natDegree) (C ε * X ^ g.natDegree)) ∨
      (∃ σ τ : ℂ, (σ = 1 ∨ σ = -1) ∧ (τ = 1 ∨ τ = -1) ∧
        σ ^ (g.natDegree - 1) = τ ^ (f.natDegree - 1) ∧
        IsConjugate f g (C σ * Chebyshev.T ℂ f.natDegree) (C τ * Chebyshev.T ℂ g.natDegree)) ∨
      ∃ (P : ℂ[X]) (q k l : ℕ) (ε₁ ε₂ : ℂ), 1 ≤ q ∧ ε₁ ^ q = 1 ∧ ε₂ ^ q = 1 ∧
        IsConjugate f g (C ε₁ * (fun h : ℂ[X] ↦ h.comp (X * P.comp (X ^ q)))^[k] X)
          (C ε₂ * (fun h : ℂ[X] ↦ h.comp (X * P.comp (X ^ q)))^[l] X) :=
  rittCommutingNormalForm_iff.mp <| rittCommutingNormalForm_of_forall_not_dvd
    (fun _ _ hf hg hfd hgd hfg ↦ rittCommutingNormalForm_of_not_dvd hf hg hfd hgd hfg) hf
    (by omega) hfg

end Polynomial

end POLY
