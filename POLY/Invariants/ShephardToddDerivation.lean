/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import Mathlib.Algebra.Polynomial.GroupRingAction
public import Mathlib.Algebra.Polynomial.Derivative
public import Mathlib.RingTheory.Ideal.Maps
import Mathlib.Algebra.Polynomial.Lifts
import Mathlib.RingTheory.Polynomial.Basic

/-!
# Derivations vanish over invariants away from the inertia

Let a finite group `G` act on a commutative ring `B`, let `S` be a ring mapping injectively into
`B` whose image is fixed by a subgroup `I` and contains every `G`-invariant, and let `Q` be a prime
of `B`. Consider a derivation `δ : S → R` into a domain `R` along a ring map `φ : S → R` whose
kernel lies over `Q`, and suppose that `δ` kills every element of `S` whose image is
`G`-invariant. If every element of `G` outside `I` moves some element of `S` off itself modulo `Q`,
then `δ = 0`.

This is the derivation form of the classical statement that `S` is unramified over `B^G` at `Q`
when `I` contains the inertia group of `Q`; for `S = B` and `I = ⊥` it says that `B` is
unramified over `B^G` at a prime with trivial inertia, and for `Q = ⊥` it is the separability of
`B` over `B^G`.

The proof has two steps.

* If an element `c` of `S` satisfies `c - g • c ∉ Q` whenever `g • c ≠ c`, then its orbit
  polynomial `∏ (X - g • c)`, over the distinct values `g • c`, has invariant coefficients, and its
  derivative at `c` is the product of the displacements `c - g • c ≠ c`, which avoids `Q`.
  Differentiating the relation `p(c) = 0` gives `δ c = 0`.
* To find enough such elements without assuming that the base is an infinite field, pass to the
  polynomial ring `S[t]`: the element `∑ₖ tᵏ bₖ`, with one coefficient `bₖ` separating each `g ∉ I`
  modulo `Q` and one coefficient on which `δ` does not vanish, separates every `g ∉ I` modulo
  `Q[t]`. Its derivation vanishes, so the chosen coefficient does too.

## Main results

* `POLY.Leibniz.apply_eq_zero_of_forall_sub_smul_notMem`: the first step.
* `POLY.Leibniz.eq_zero_of_forall_exists_smul_sub_notMem`: the vanishing of `δ`.

## References

* [Stacks Project, Group actions and integral closure](https://stacks.math.columbia.edu/tag/0BRE)
  for the orbit polynomial.
-/

public section

open Polynomial

namespace POLY

namespace Leibniz

variable {S R : Type*} [CommRing S] [CommRing R]

/-- A Leibniz rule along `φ` determines the derivation of a power. -/
theorem apply_pow {φ : S →+* R} {δ : S →+ R}
    (hδ : ∀ x y, δ (x * y) = φ x * δ y + φ y * δ x) (c : S) (n : ℕ) :
    δ (c ^ (n + 1)) = (n + 1) * φ c ^ n * δ c := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ, hδ, ih, map_pow]
    push_cast
    ring

/-- A Leibniz rule along `φ` that kills the coefficients of a polynomial `p` differentiates the
value `p(c)`: `δ (p(c)) = φ (p'(c)) * δ c`. -/
theorem apply_eval {φ : S →+* R} {δ : S →+ R}
    (hδ : ∀ x y, δ (x * y) = φ x * δ y + φ y * δ x) (c : S) {p : S[X]}
    (hp : ∀ n, δ (p.coeff n) = 0) :
    δ (p.eval c) = φ ((derivative p).eval c) * δ c := by
  have hC (a : S) (n : ℕ) (ha : δ a = 0) :
      δ ((C a * X ^ n : S[X]).eval c) = φ ((derivative (C a * X ^ n : S[X])).eval c) * δ c := by
    rcases n with _ | n
    · simp [ha]
    · simp only [eval_mul, eval_C, eval_pow, eval_X, derivative_mul, derivative_C, zero_mul,
        derivative_X_pow, zero_add, eval_mul, eval_C, eval_natCast, eval_pow, eval_X, hδ,
        apply_pow hδ, ha, map_mul, map_pow, map_natCast]
      push_cast
      ring
  rw [p.as_sum_range' (p.natDegree + 1) (Nat.lt_succ_self _)]
  simp only [← C_mul_X_pow_eq_monomial, eval_finsetSum, map_sum, Finset.sum_mul]
  exact Finset.sum_congr rfl fun n _ ↦ hC _ n (hp n)

private theorem coeff_sum_range_monomial (δ : S →+ R) (p : S[X]) (m : ℕ) :
    (∑ n ∈ Finset.range (p.natDegree + 1), monomial n (δ (p.coeff n))).coeff m =
      δ (p.coeff m) := by
  rw [finsetSum_coeff]
  by_cases hm : m < p.natDegree + 1
  · rw [Finset.sum_eq_single m (fun n _ hn ↦ by simp [coeff_monomial, hn])
      (fun h ↦ absurd (Finset.mem_range.2 hm) h)]
    simp [coeff_monomial]
  · rw [coeff_eq_zero_of_natDegree_lt (by omega), map_zero]
    refine Finset.sum_eq_zero fun n hn ↦ ?_
    have hnm : n ≠ m := by
      rintro rfl
      exact hm (Finset.mem_range.1 hn)
    simp [coeff_monomial, hnm]

/-- The coefficientwise extension of an additive map `S → R` to polynomials. -/
noncomputable def mapCoeffs (δ : S →+ R) : S[X] →+ R[X] where
  toFun p := ∑ n ∈ Finset.range (p.natDegree + 1), monomial n (δ (p.coeff n))
  map_zero' := by simp
  map_add' p q := by
    ext m
    rw [coeff_add, coeff_sum_range_monomial, coeff_sum_range_monomial,
      coeff_sum_range_monomial, coeff_add, map_add]

/-- The coefficients of `mapCoeffs δ p` are the images under `δ` of those of `p`. -/
@[simp]
theorem coeff_mapCoeffs (δ : S →+ R) (p : S[X]) (n : ℕ) :
    (mapCoeffs δ p).coeff n = δ (p.coeff n) :=
  coeff_sum_range_monomial δ p n

/-- A Leibniz rule along `φ` extends coefficientwise to a Leibniz rule along `map φ`. -/
theorem mapCoeffs_mul {φ : S →+* R} {δ : S →+ R}
    (hδ : ∀ x y, δ (x * y) = φ x * δ y + φ y * δ x) (p q : S[X]) :
    mapCoeffs δ (p * q) = mapRingHom φ p * mapCoeffs δ q + mapRingHom φ q * mapCoeffs δ p := by
  ext n
  rw [coeff_add, mul_comm (mapRingHom φ q), coeff_mapCoeffs, coeff_mul, coeff_mul, coeff_mul,
    map_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  simp only [hδ, coe_mapRingHom, coeff_map, coeff_mapCoeffs]
  ring

variable {B G : Type*} [CommRing B] [IsDomain R] [Group G] [Fintype G] [MulSemiringAction G B]

/-- If `x - g • x` avoids a prime `Q` whenever `g` moves `x`, then so does the derivative at `x`
of the orbit polynomial of `x`: it is the product of these displacements over the cosets of the
stabilizer other than the trivial one. -/
private theorem eval_derivative_prodXSubSMul_notMem (Q : Ideal B) [Q.IsPrime] {x : B}
    (hx : ∀ g : G, g • x ≠ x → x - g • x ∉ Q) :
    (derivative (prodXSubSMul G B x)).eval x ∉ Q := by
  classical
  rw [prodXSubSMul, ← Finset.mul_prod_erase Finset.univ _
    (Finset.mem_univ (QuotientGroup.mk 1 : G ⧸ MulAction.stabilizer G x)), derivative_mul]
  simp only [MulAction.ofQuotientStabilizer_mk, one_smul, derivative_sub, derivative_X,
    derivative_C, sub_zero, one_mul, eval_add, eval_mul, eval_sub, eval_X, eval_C, sub_self,
    zero_mul, add_zero, eval_prod, Ideal.IsPrime.prod_mem_iff, not_exists, not_and]
  intro ω hω hmem
  induction ω using QuotientGroup.induction_on with | H g => ?_
  rw [MulAction.ofQuotientStabilizer_mk] at hmem
  refine hx g (fun hg ↦ (Finset.mem_erase.1 hω).1 ?_) hmem
  exact QuotientGroup.eq.2 (by simpa [MulAction.mem_stabilizer_iff] using hg)

variable (Q : Ideal B) [Q.IsPrime] {ι : S →+* B} (hι : Function.Injective ι)
  (hA : ∀ b : B, (∀ g : G, g • b = b) → b ∈ Set.range ι)
  {φ : S →+* R} (hφ : ∀ x, φ x = 0 → ι x ∈ Q)
  {δ : S →+ R} (hδ : ∀ x y, δ (x * y) = φ x * δ y + φ y * δ x)
  (hδA : ∀ x, (∀ g : G, g • ι x = ι x) → δ x = 0)
include hι hA hφ hδ hδA

/-- **Separating elements have vanishing derivation.** Let a finite group `G` act on `B`, let
`ι : S → B` be injective with image containing every invariant, and let `δ : S → R` be a
derivation along `φ : S → R`, into a domain, killing the elements with invariant image. If the
kernel of `φ` lies over a prime `Q` and `c - g • c ∉ Q` whenever `g` moves `c` (with `c` read in
`B`), then `δ c = 0`. -/
theorem apply_eq_zero_of_forall_sub_smul_notMem {c : S}
    (hc : ∀ g : G, g • ι c ≠ ι c → ι c - g • ι c ∉ Q) : δ c = 0 := by
  classical
  -- The orbit polynomial of `x` has invariant coefficients, so it comes from `S[X]`.
  have hlift : prodXSubSMul G B (ι c) ∈ lifts ι := (lifts_iff_coeff_lifts _).2 fun n ↦
    hA _ fun g ↦ prodXSubSMul.coeff G B (ι c) g n
  obtain ⟨p, hp⟩ := hlift
  rw [coe_mapRingHom] at hp
  have hcoeff (n : ℕ) : δ (p.coeff n) = 0 :=
    hδA _ fun g ↦ by rw [← coeff_map, hp]; exact prodXSubSMul.coeff G B (ι c) g n
  have heval : p.eval c = 0 := hι <| by
    rw [map_zero, ← eval_map_apply, hp, prodXSubSMul.eval]
  -- Its derivative at `x` avoids `Q`.
  have hder : ι ((derivative p).eval c) ∉ Q := by
    rw [← eval_map_apply, ← derivative_map, hp]
    exact eval_derivative_prodXSubSMul_notMem Q hc
  have h := apply_eval hδ c hcoeff
  rw [heval, map_zero] at h
  exact (mul_eq_zero.1 h.symm).resolve_left fun h0 ↦ hder (hφ _ h0)

omit [Fintype G] [Q.IsPrime] hι hA hφ hδ hδA [IsDomain R] in
/-- The coefficientwise extension to polynomials of the action of `G`: invariant polynomials have
invariant coefficients. -/
private theorem coeff_smul_map (g : G) (p : S[X]) (n : ℕ) :
    (g • p.map ι).coeff n = g • ι (p.coeff n) := by
  rw [AddMonoidAlgebra.coeff_smul_apply, coeff_map]

/-- **Derivations vanish over the invariants away from the inertia.** Let a finite group `G` act
on `B`, let `ι : S → B` be injective with image fixed by a subgroup `I` and containing every
invariant, and let `δ : S → R` be a derivation along `φ : S → R`, into a domain, killing the
elements with invariant image. If the kernel of `φ` lies over a prime `Q` and every `g ∉ I` moves
some element of `S` off itself modulo `Q`, then `δ = 0`. No assumption on the base ring is made:
the separating elements are combined in the polynomial ring `S[t]`. -/
theorem eq_zero_of_forall_exists_smul_sub_notMem (I : Subgroup G)
    (hI : ∀ x : S, ∀ g ∈ I, g • ι x = ι x) (hsep : ∀ g ∉ I, ∃ b : S, g • ι b - ι b ∉ Q) :
    δ = 0 := by
  classical
  ext b₀
  by_contra hb₀
  choose! b hb using hsep
  -- The polynomial `c = ∑ₖ tᵏ bₖ`, indexed by `G`, with `b₀` at the elements of `I`.
  let e := Fintype.equivFin G
  let b' : G → S := fun g ↦ if g ∈ I then b₀ else b g
  let c : S[X] := ∑ g, monomial (e g) (b' g)
  have hc (g : G) : c.coeff (e g) = b' g := by
    rw [finsetSum_coeff, Finset.sum_eq_single g (fun h _ hh ↦ ?_) (by simp)]
    · simp [coeff_monomial]
    · have : ((e h : ℕ)) ≠ e g := Fin.val_injective.ne (e.injective.ne hh)
      simp [coeff_monomial, this]
  -- Extend all data coefficientwise to polynomials.
  have : (Q.map (C : B →+* B[X])).IsPrime := Ideal.isPrime_map_C_of_isPrime
  have key := apply_eq_zero_of_forall_sub_smul_notMem (G := G) (Q.map (C : B →+* B[X]))
    (ι := mapRingHom ι) (map_injective ι hι)
    (fun p hp ↦ by
      obtain ⟨q, hq⟩ : p ∈ lifts ι := (lifts_iff_coeff_lifts p).2 fun n ↦ hA _ fun g ↦ by
        rw [← AddMonoidAlgebra.coeff_smul_apply, hp]
      exact ⟨q, hq⟩)
    (φ := mapRingHom φ)
    (fun p hp ↦ by
      rw [Ideal.mem_map_C_iff]
      intro n
      rw [coe_mapRingHom, coeff_map]
      exact hφ _ (by rw [← coeff_map, ← coe_mapRingHom, hp, coeff_zero]))
    (δ := mapCoeffs δ) (mapCoeffs_mul hδ)
    (fun p hp ↦ by
      refine AddMonoidAlgebra.ext (Finsupp.ext fun n ↦ ?_)
      rw [coeff_mapCoeffs, coeff_zero]
      refine hδA _ fun g ↦ ?_
      rw [← coeff_smul_map, ← coeff_map, ← coe_mapRingHom, hp g])
    (c := c) (fun g hg hmem ↦ by
      rw [coe_mapRingHom] at hg hmem
      by_cases hgI : g ∈ I
      · refine hg (AddMonoidAlgebra.ext (Finsupp.ext fun n ↦ ?_))
        rw [coeff_smul_map, coeff_map, hI _ g hgI]
      · rw [Ideal.mem_map_C_iff] at hmem
        have h := hmem (e g)
        rw [coeff_sub, coeff_smul_map, coeff_map, hc, ← neg_sub] at h
        simp only [b', hgI, ↓reduceIte] at h
        exact hb g hgI (Q.neg_mem_iff.1 h))
  have h := congrArg (fun p : R[X] ↦ p.coeff (e 1)) key
  simp only [coeff_mapCoeffs, hc, b', I.one_mem, ↓reduceIte, coeff_zero] at h
  exact hb₀ h

end Leibniz

end POLY
