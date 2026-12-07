/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import Mathlib.FieldTheory.Separable
public import Mathlib.RingTheory.Polynomial.Resultant.Basic
public import POLY.FactorizationAlgorithms.Hensel
import Mathlib.Algebra.Field.ZMod
import Mathlib.RingTheory.Int.Basic
import Mathlib.Tactic.LinearCombination

/-!
# Lifted factors and the factors of an integer polynomial

Let `f ∈ ℤ[x]` and `p` a prime with `p ∤ lc(f) Disc(f)`, and let `f ≡ lc(f) ∏ uᵢ (mod p^l)` with
monic `uᵢ` that are irreducible modulo `p`. This file shows that every factor `g` of `f = g q`
in `ℤ[x]` satisfies `lc(f) ∏_{i ∈ S} uᵢ ≡ lc(q) g (mod p^l)` for a set `S` of indices: the
factor of `f` modulo `p` belonging to `g` lifts uniquely (`POLY.Polynomial.hensel_lift_int_unique`).
This is the algebraic part of the correctness of Zassenhaus recombination.

## Main results

* `POLY.Polynomial.squarefree_map_of_not_dvd_leadingCoeff_mul_discr`: `f` is squarefree modulo
  every prime `p ∤ lc(f) Disc(f)`.
* `POLY.Polynomial.exists_finset_map_eq_C_mul_prod`: modulo `p`, every factor of `f` is a constant
  times a product of the `uᵢ`.
* `POLY.Polynomial.exists_finset_C_pow_dvd`: the congruence `lc(f) ∏_{i ∈ S} uᵢ ≡ lc(q) g`
  modulo `p^l`.
* `POLY.Polynomial.exists_C_pow_dvd_sub_mul_of_dvd`: for `f` squarefree modulo `p` and `g ∣ f`,
  a polynomial that divides `f` modulo `p^l` and `g` modulo `p` divides `g` modulo `p^l`.

## References

* J. von zur Gathen and J. Gerhard, *Modern Computer Algebra*, Theorem 15.3, p. 437,
  Corollary 15.15, p. 449, and Algorithm 15.19, p. 453.
-/

public section

open Polynomial

namespace POLY

namespace Polynomial

/-- An integer polynomial is squarefree modulo every prime `p` that divides neither its leading
coefficient nor its discriminant. -/
theorem squarefree_map_of_not_dvd_leadingCoeff_mul_discr {p : ℕ} [Fact p.Prime] {f : ℤ[X]}
    (hpf : ¬ (p : ℤ) ∣ f.leadingCoeff * f.discr) :
    Squarefree (f.map (Int.castRingHom (ZMod p))) := by
  set π := Int.castRingHom (ZMod p)
  have hlc : π f.leadingCoeff ≠ 0 := fun h ↦
    hpf (dvd_mul_of_dvd_left ((ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp h) _)
  have hdisc : π f.discr ≠ 0 := fun h ↦
    hpf (dvd_mul_of_dvd_right ((ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp h) _)
  have hdeg : (f.map π).natDegree = f.natDegree := natDegree_map_of_leadingCoeff_ne_zero _ hlc
  rcases Nat.eq_zero_or_pos f.natDegree with h0 | hpos
  · rw [eq_C_of_natDegree_eq_zero h0, Polynomial.map_C]
    refine (isUnit_C.mpr (Ne.isUnit ?_)).squarefree
    rwa [leadingCoeff, h0] at hlc
  · refine Separable.squarefree ?_
    by_contra hcop
    set F := f.map π
    have hF0 : F ≠ 0 := fun h ↦ by rw [h, natDegree_zero] at hdeg; omega
    have hd : F.derivative.natDegree ≤ f.natDegree - 1 :=
      hdeg ▸ natDegree_derivative_le F
    have h0 : resultant F F.derivative = 0 := resultant_eq_zero_iff.mpr ⟨Or.inl hF0, hcop⟩
    have key := resultant_add_right_deg F F.derivative F.natDegree F.derivative.natDegree
      (f.natDegree - 1 - F.derivative.natDegree) le_rfl
    rw [Nat.add_sub_cancel' hd, h0, mul_zero, hdeg, show F = f.map π from rfl, derivative_map,
      resultant_map_map, resultant_deriv (natDegree_pos_iff_degree_pos.mp hpos)] at key
    simp only [map_mul, map_pow, map_neg, map_one, mul_eq_zero, pow_eq_zero_iff', neg_eq_zero,
      one_ne_zero, false_and, false_or] at key
    exact key.elim hlc hdisc

/-- Distinct irreducible factors `vᵢ, vⱼ` of a squarefree polynomial (`∏ vᵢ ∣ F`) are
coprime. -/
theorem isCoprime_of_squarefree_of_prod_dvd {K : Type*} [Field K] {ι : Type*} [Fintype ι]
    {F : K[X]} (hF : Squarefree F) {v : ι → K[X]} (hirr : ∀ i, Irreducible (v i))
    (hdvd : ∏ i, v i ∣ F) {i j : ι} (hij : i ≠ j) : IsCoprime (v i) (v j) := by
  classical
  by_contra h
  have hij' : v i ∣ v j := not_not.mp (mt (hirr i).coprime_iff_not_dvd.mpr h)
  have h2 : v i * v j ∣ F := by
    rw [← Finset.prod_pair hij]
    exact (Finset.prod_dvd_prod_of_subset _ _ v (Finset.subset_univ _)).trans hdvd
  exact (hirr i).not_isUnit (hF _ ((mul_dvd_mul_left _ hij').trans h2))

/-- Over a field, a divisor `G` of a squarefree `F = a ∏ vᵢ` with monic irreducible `vᵢ` and
`a ≠ 0` is `lc(G) ∏_{i ∈ S} vᵢ` for a set `S` of indices. -/
theorem exists_finset_eq_C_mul_prod {K : Type*} [Field K] {ι : Type*} [Fintype ι]
    {F G : K[X]} (hF : Squarefree F) {a : K} (ha : a ≠ 0) {v : ι → K[X]}
    (hmon : ∀ i, (v i).Monic) (hirr : ∀ i, Irreducible (v i)) (hFv : F = C a * ∏ i, v i)
    (hGF : G ∣ F) : ∃ S : Finset ι, G = C G.leadingCoeff * ∏ i ∈ S, v i := by
  classical
  have hcop : ∀ i j, i ≠ j → IsCoprime (v i) (v j) := fun i j hij ↦
    isCoprime_of_squarefree_of_prod_dvd hF hirr (hFv ▸ dvd_mul_left _ _) hij
  set S := Finset.univ.filter fun i ↦ v i ∣ G
  have hSG : ∏ i ∈ S, v i ∣ G := Finset.prod_dvd_of_coprime
    (fun i _ j _ hij ↦ hcop i j hij) fun i hi ↦ (Finset.mem_filter.mp hi).2
  have hGT : IsCoprime G (∏ i ∈ Sᶜ, v i) := IsCoprime.prod_right fun i hi ↦
    ((hirr i).coprime_iff_not_dvd.mpr (by simpa [S] using hi)).symm
  have hGS : G ∣ ∏ i ∈ S, v i := by
    refine (isUnit_C.mpr (Ne.isUnit ha)).dvd_mul_left.mp (hGT.dvd_of_dvd_mul_right ?_)
    rwa [mul_assoc, Finset.prod_mul_prod_compl, ← hFv]
  obtain ⟨w, hw⟩ := hSG
  have hm : (∏ i ∈ S, v i).Monic := monic_prod_of_monic _ _ fun i _ ↦ hmon i
  have hw0 : w ≠ 0 := by
    rintro rfl
    rw [mul_zero] at hw
    exact hm.ne_zero (zero_dvd_iff.mp (hw ▸ hGS))
  have hwu : w.natDegree = 0 := by
    have := natDegree_le_of_dvd hGS hm.ne_zero
    rw [hw, hm.natDegree_mul' hw0] at this
    omega
  refine ⟨S, ?_⟩
  rw [hw, eq_C_of_natDegree_eq_zero hwu, leadingCoeff_mul, hm.leadingCoeff, leadingCoeff_C,
    one_mul, mul_comm]

/-- A polynomial `a g + b xᵐ`, `m = deg g`, with `a lc(g) + b = 1` is monic. -/
theorem monic_C_mul_add_C_mul_X_pow {R : Type*} [CommRing R] {g : R[X]} {a b : R}
    (hab : a * g.leadingCoeff + b = 1) : (C a * g + C b * X ^ g.natDegree).Monic := by
  refine monic_of_natDegree_le_of_coeff_eq_one g.natDegree ((natDegree_add_le _ _).trans
    (max_le (natDegree_C_mul_le _ _) (natDegree_C_mul_X_pow_le _ _))) ?_
  rw [coeff_add, coeff_C_mul, coeff_C_mul, coeff_X_pow_self, mul_one, ← hab]
  rfl

/-- **Factors modulo `p`**: let `p ∤ lc(f)` with `f` squarefree modulo `p`, and
`f ≡ lc(f) ∏ uᵢ (mod p)` with monic `uᵢ` irreducible modulo `p`. Then every factor `g` of `f`
satisfies `g ≡ lc(g) ∏_{i ∈ S} uᵢ (mod p)` for a set `S` of indices. -/
theorem exists_finset_map_eq_C_mul_prod {p : ℕ} [Fact p.Prime] {f g : ℤ[X]} (hgf : g ∣ f)
    (hsq : Squarefree (f.map (Int.castRingHom (ZMod p)))) (hlc : ¬ (p : ℤ) ∣ f.leadingCoeff)
    {ι : Type*} [Fintype ι] {u : ι → ℤ[X]} (hmon : ∀ i, (u i).Monic)
    (hirr : ∀ i, Irreducible ((u i).map (Int.castRingHom (ZMod p))))
    (hfac : C (p : ℤ) ∣ f - C f.leadingCoeff * ∏ i, u i) :
    ∃ S : Finset ι, g.map (Int.castRingHom (ZMod p)) =
      C (Int.castRingHom (ZMod p) g.leadingCoeff) *
        ∏ i ∈ S, (u i).map (Int.castRingHom (ZMod p)) := by
  set π := Int.castRingHom (ZMod p)
  have hπ : ∀ {a : ℤ}, π a = 0 ↔ (p : ℤ) ∣ a := fun {a} ↦ ZMod.intCast_zmod_eq_zero_iff_dvd a p
  have hF : f.map π = C (π f.leadingCoeff) * ∏ i, (u i).map π := by
    rw [← sub_eq_zero, ← Polynomial.map_prod, ← map_C, ← Polynomial.map_mul, ← Polynomial.map_sub]
    exact map_eq_zero_of_C_dvd hfac
  obtain ⟨S, hS⟩ := exists_finset_eq_C_mul_prod hsq (fun h ↦ hlc (hπ.mp h))
    (fun i ↦ (hmon i).map π) hirr hF (map_dvd (mapRingHom π) hgf)
  refine ⟨S, ?_⟩
  rwa [coe_mapRingHom, leadingCoeff_map_of_leadingCoeff_ne_zero] at hS
  obtain ⟨q, rfl⟩ := hgf
  exact fun h ↦ hlc (by rw [leadingCoeff_mul]; exact dvd_mul_of_dvd_left (hπ.mp h) _)

/-- **Lifted factors**: let `p ∤ lc(f)` with `f` squarefree modulo `p`, and
`f ≡ lc(f) ∏ uᵢ (mod p^l)` with monic `uᵢ` irreducible modulo `p`. If `f = g q` in `ℤ[x]`, then
`lc(f) ∏_{i ∈ S} uᵢ ≡ lc(q) g (mod p^l)` for a set `S` of indices. This is the uniqueness of
Hensel lifting (`POLY.Polynomial.hensel_lift_int_unique`) applied to the factorization of `f`
modulo `p` determined by `g`. See von zur Gathen–Gerhard, *Modern Computer Algebra*,
Theorem 15.3, p. 437. -/
theorem exists_finset_C_pow_dvd {p : ℕ} (hp : p.Prime) {f g q : ℤ[X]} (hfgq : f = g * q)
    (hsq : Squarefree (f.map (Int.castRingHom (ZMod p)))) (hlc : ¬ (p : ℤ) ∣ f.leadingCoeff)
    {l : ℕ} {ι : Type*} [Fintype ι] {u : ι → ℤ[X]} (hmon : ∀ i, (u i).Monic)
    (hirr : ∀ i, Irreducible ((u i).map (Int.castRingHom (ZMod p))))
    (hfac : C ((p : ℤ) ^ l) ∣ f - C f.leadingCoeff * ∏ i, u i) :
    ∃ S : Finset ι, C ((p : ℤ) ^ l) ∣ C f.leadingCoeff * ∏ i ∈ S, u i - C q.leadingCoeff * g := by
  classical
  have : Fact p.Prime := ⟨hp⟩
  rcases Nat.eq_zero_or_pos l with rfl | hl
  · exact ⟨∅, by rw [pow_zero, C_1]; exact one_dvd _⟩
  set π := Int.castRingHom (ZMod p)
  have hπ : ∀ {a : ℤ}, π a = 0 ↔ (p : ℤ) ∣ a := fun {a} ↦ ZMod.intCast_zmod_eq_zero_iff_dvd a p
  have hpl : C (p : ℤ) ∣ C ((p : ℤ) ^ l) := map_dvd C (dvd_pow_self _ hl.ne')
  obtain ⟨S, hS⟩ := exists_finset_map_eq_C_mul_prod (hfgq ▸ dvd_mul_right g q) hsq hlc hmon hirr
    (hpl.trans hfac)
  set v : ι → (ZMod p)[X] := fun i ↦ (u i).map π
  have hF : f.map π = C (π f.leadingCoeff) * ∏ i, v i := by
    rw [← sub_eq_zero, ← Polynomial.map_prod, ← map_C, ← Polynomial.map_mul, ← Polynomial.map_sub]
    exact map_eq_zero_of_C_dvd (hpl.trans hfac)
  have hcop : ∀ i j, i ≠ j → IsCoprime (v i) (v j) := fun i j hij ↦
    isCoprime_of_squarefree_of_prod_dvd hsq hirr (hF ▸ dvd_mul_left _ _) hij
  -- a monic `gs ≡ a g (mod p^l)` with `a lc(g) ≡ 1 (mod p^l)`
  have hlcf : f.leadingCoeff = g.leadingCoeff * q.leadingCoeff := by rw [hfgq, leadingCoeff_mul]
  set c := g.leadingCoeff
  obtain ⟨a, b, hab⟩ : IsCoprime c ((p : ℤ) ^ l) :=
    ((Nat.prime_iff_prime_int.mp hp).irreducible.coprime_iff_not_dvd.mpr
      fun h ↦ hlc (hlcf ▸ dvd_mul_of_dvd_left h _)).pow_left.symm
  have habC : C a * C c + C b * C ((p : ℤ) ^ l) = 1 := by
    rw [← C_mul, ← C_mul, ← C_add, hab, C_1]
  set m := g.natDegree
  set gs : ℤ[X] := C a * g + C (b * (p : ℤ) ^ l) * X ^ m
  have hgsm : gs.Monic := monic_C_mul_add_C_mul_X_pow hab
  have hgs : gs = C a * g + C b * C ((p : ℤ) ^ l) * X ^ m := by rw [← C_mul]
  have hppl : π ((p : ℤ) ^ l) = 0 := hπ.mpr (dvd_pow_self _ hl.ne')
  have hac : π a * π c = 1 := by
    rw [← map_mul, ← map_one π, ← hab, map_add, map_mul (f := π) b, hppl, mul_zero, add_zero]
  have hSm : (∏ i ∈ S, u i).Monic := monic_prod_of_monic _ _ fun i _ ↦ hmon i
  have hSv : (∏ i ∈ S, u i).map π = ∏ i ∈ S, v i := Polynomial.map_prod _ _ _
  have hGs_eq : gs.map π = ∏ i ∈ S, v i := by
    rw [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_mul, map_C, map_C, map_mul, hppl,
      mul_zero, C_0, zero_mul, add_zero, hS, ← mul_assoc, ← C_mul, hac, C_1, one_mul]
  have hlcu : IsUnit (π f.leadingCoeff) := Ne.isUnit fun h ↦ hlc (hπ.mp h)
  have hcopT : IsCoprime ((C f.leadingCoeff * ∏ i ∈ Sᶜ, u i).map π) ((∏ i ∈ S, u i).map π) := by
    rw [Polynomial.map_mul, map_C, Polynomial.map_prod, hSv]
    refine (isCoprime_mul_unit_left_left (isUnit_C.mpr hlcu) _ _).mpr
      (IsCoprime.prod_left fun i hi ↦ IsCoprime.prod_right fun j hj ↦ hcop i j ?_)
    rintro rfl
    exact (Finset.mem_compl.mp hi) hj
  have h₁f : C ((p : ℤ) ^ l) ∣ f - C f.leadingCoeff * (∏ i ∈ Sᶜ, u i) * ∏ i ∈ S, u i := by
    rwa [mul_assoc, Finset.prod_compl_mul_prod]
  have h₂f : C ((p : ℤ) ^ l) ∣ f - C c * q * gs := by
    refine ⟨C b * g * q - C (c * b) * q * X ^ m, ?_⟩
    rw [hfgq, hgs, C_mul]
    linear_combination (-(g * q)) * habC
  have h₂g : C (p : ℤ) ∣ C c * q - C f.leadingCoeff * ∏ i ∈ Sᶜ, u i := by
    refine C_dvd_of_map_eq_zero ?_
    rw [Polynomial.map_sub, Polynomial.map_mul, Polynomial.map_mul, map_C, map_C, sub_eq_zero]
    refine mul_left_cancel₀ (hSm.map π).ne_zero ?_
    have e1 : f.map π = g.map π * q.map π := by rw [hfgq, Polynomial.map_mul]
    have e2 : (∏ i ∈ Sᶜ, u i).map π = ∏ i ∈ Sᶜ, v i := Polynomial.map_prod _ _ _
    linear_combination (-(q.map π)) * hS - e1 + hF - C (π f.leadingCoeff) *
      Finset.prod_mul_prod_compl S v - ((∏ i ∈ S, u i).map π * C (π f.leadingCoeff)) * e2 +
      (C (π c) * q.map π - C (π f.leadingCoeff) * ∏ i ∈ Sᶜ, v i) * hSv
  have h₂h : C (p : ℤ) ∣ gs - ∏ i ∈ S, u i :=
    C_dvd_of_map_eq_zero (by rw [Polynomial.map_sub, hGs_eq, hSv, sub_self])
  have h₂d : gs.natDegree = (∏ i ∈ S, u i).natDegree := by
    rw [← hgsm.natDegree_map π, hGs_eq, ← hSv, hSm.natDegree_map]
  obtain ⟨w, hw⟩ := (hensel_lift_int_unique hp hcopT h₁f (by rw [sub_self]; exact dvd_zero _)
    (by rw [sub_self]; exact dvd_zero _) hSm rfl h₂f h₂g h₂h hgsm h₂d).2
  refine ⟨S, C b * C q.leadingCoeff * (C c * X ^ m - g) + C f.leadingCoeff * w, ?_⟩
  rw [hgs] at hw
  rw [hlcf, C_mul]
  linear_combination (C c * C q.leadingCoeff) * hw + (C q.leadingCoeff * g) * habC

/-- **Transfer of divisibility from `p` to `p^l`**: let `p` be a prime, `f ∈ ℤ[x]` squarefree
modulo `p` and `g ∣ f` in `ℤ[x]`. If `u ∈ ℤ[x]` divides `f` modulo `p^l` and divides `g` modulo
`p`, then `u` divides `g` modulo `p^l`. Here `u` divides `v` modulo `m` if `v ≡ u w (mod m)` for
some `w ∈ ℤ[x]`. (With `f = g q`, `u` and `q` are coprime modulo `p`, so `q` is invertible
modulo the ideal `(u, p^l)`. The source takes in addition `p ∤ lc(f)`, `l ≥ 1` and `u` monic and
nonconstant.) See von zur Gathen–Gerhard, *Modern Computer Algebra*, Corollary 15.15, p. 449. -/
theorem exists_C_pow_dvd_sub_mul_of_dvd {p : ℕ} (hp : p.Prime) {f g u : ℤ[X]}
    (hsq : Squarefree (f.map (Int.castRingHom (ZMod p)))) (hgf : g ∣ f) {l : ℕ}
    (huf : ∃ w : ℤ[X], C ((p : ℤ) ^ l) ∣ f - u * w)
    (hug : ∃ w : ℤ[X], C (p : ℤ) ∣ g - u * w) :
    ∃ w : ℤ[X], C ((p : ℤ) ^ l) ∣ g - u * w := by
  have : Fact p.Prime := ⟨hp⟩
  obtain ⟨q, rfl⟩ := hgf
  obtain ⟨w₁, hw₁⟩ := huf
  obtain ⟨w₂, hw₂⟩ := hug
  have hgm : g.map (Int.castRingHom (ZMod p)) =
      u.map (Int.castRingHom (ZMod p)) * w₂.map (Int.castRingHom (ZMod p)) := by
    have := map_eq_zero_of_C_dvd hw₂
    rw [Polynomial.map_sub, Polynomial.map_mul, sub_eq_zero] at this
    exact this
  rw [Polynomial.map_mul] at hsq
  have hrel : IsRelPrime (u.map (Int.castRingHom (ZMod p))) (q.map (Int.castRingHom (ZMod p))) :=
    ((squarefree_mul_iff.mp hsq).1).of_dvd_left ⟨_, hgm⟩
  obtain ⟨s', t', hst⟩ := hrel.isCoprime
  obtain ⟨s, rfl⟩ := map_surjective (Int.castRingHom (ZMod p))
    (ZMod.ringHom_surjective (Int.castRingHom (ZMod p))) s'
  obtain ⟨t, rfl⟩ := map_surjective (Int.castRingHom (ZMod p))
    (ZMod.ringHom_surjective (Int.castRingHom (ZMod p))) t'
  obtain ⟨r, hr⟩ : C (p : ℤ) ∣ s * u + t * q - 1 := by
    apply C_dvd_of_map_eq_zero
    simp only [Polynomial.map_sub, Polynomial.map_add, Polynomial.map_mul, Polynomial.map_one,
      hst, sub_self]
  have key : g ∈ Ideal.span {u, C ((p : ℤ) ^ l)} := by
    have hu : u ∈ Ideal.span {u, C ((p : ℤ) ^ l)} := Ideal.subset_span (by simp)
    have hc : C ((p : ℤ) ^ l) ∈ Ideal.span {u, C ((p : ℤ) ^ l)} := Ideal.subset_span (by simp)
    generalize Ideal.span {u, C ((p : ℤ) ^ l)} = I at hu hc ⊢
    have hf : g * q ∈ I := by
      obtain ⟨v, hv⟩ := hw₁
      have : g * q = w₁ * u + v * C ((p : ℤ) ^ l) := by linear_combination hv
      rw [this]
      exact I.add_mem (I.mul_mem_left _ hu) (I.mul_mem_left _ hc)
    have h1 : g * (1 - (-(C (p : ℤ) * r))) ∈ I := by
      have : g * (1 - (-(C (p : ℤ) * r))) = t * (g * q) + (g * s) * u := by
        linear_combination -(g * hr)
      rw [this]
      exact I.add_mem (I.mul_mem_left _ hf) (I.mul_mem_left _ hu)
    have h2 : g * (1 - (-(C (p : ℤ) * r)) ^ l) ∈ I := by
      rw [← mul_neg_geom_sum, ← mul_assoc]
      exact I.mul_mem_right _ h1
    have h3 : g * (-(C (p : ℤ) * r)) ^ l ∈ I := by
      have : g * (-(C (p : ℤ) * r)) ^ l = (g * (-r) ^ l) * C ((p : ℤ) ^ l) := by
        rw [C_pow]
        ring
      rw [this]
      exact I.mul_mem_left _ hc
    have : g = g * (1 - (-(C (p : ℤ) * r)) ^ l) + g * (-(C (p : ℤ) * r)) ^ l := by ring
    rw [this]
    exact I.add_mem h2 h3
  obtain ⟨a, b, hab⟩ := Ideal.mem_span_pair.mp key
  exact ⟨a, b, by linear_combination -hab⟩

end Polynomial

end POLY
