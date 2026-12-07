/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import Mathlib.Algebra.Polynomial.Div
public import Mathlib.Data.ZMod.Basic
public import Mathlib.RingTheory.Coprime.Basic
import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.Polynomial.FieldDivision
import Mathlib.RingTheory.Ideal.Quotient.Basic
import Mathlib.RingTheory.Int.Basic
import Mathlib.Tactic.LinearCombination

/-!
# Hensel lifting

This file states the quadratic Hensel step for factorizations of polynomials over a commutative
ring `R` modulo an element `m`, with Bézout cofactors, and Hensel's lemma for factorizations of
integer polynomials modulo powers of a prime (synopsis item 10.5).

A congruence `u ≡ v (mod m)` of polynomials, coefficientwise, is written `C m ∣ u - v`.

TauCeti's `Ideal.existsUnique_monic_mul_eq` lifts factorizations of a monic polynomial into
coprime monic factors uniquely along every Henselian pair; the statements here cover a
non-monic `f`, whose leading coefficient may be divisible by `p`, and the quadratic step with
cofactors over an arbitrary commutative ring.

## Main results

* `POLY.Polynomial.exists_hensel_step`: the quadratic Hensel step from `m` to `m²`.
* `POLY.Polynomial.exists_hensel_lift_int`: Hensel's lemma over `ℤ`: a factorization
  `f ≡ g h (mod p)` with `h` monic and `g, h` coprime modulo `p` lifts to `f ≡ g_k h_k (mod pᵏ)`.
* `POLY.Polynomial.hensel_lift_int_unique`: the lift is unique modulo `pᵏ`.

## References

* J. von zur Gathen and J. Gerhard, *Modern Computer Algebra*, Algorithm 15.10, pp. 445–446,
  Theorem 15.11, p. 446, Theorem 15.12, p. 447, and Theorem 15.14, p. 448.
* M. Mignotte and D. Ştefănescu, *Polynomials: An Algorithmic Approach*, Theorem 4.2.3, p. 252.
-/

public section

open Polynomial

namespace POLY

namespace Polynomial

/-- **Quadratic Hensel step**: let `R` be a commutative ring, `m ∈ R`, and `f, g, h, s, t ∈ R[x]`
with `f ≡ g h` and `s g + t h ≡ 1 (mod m)`, `h` monic, `deg f = deg g + deg h`, and `lc(f)` not
a zero divisor modulo `m`. Then there are `g*, h*, s*, t*` with `f ≡ g* h*` and
`s* g* + t* h* ≡ 1 (mod m²)`, `g* ≡ g`, `h* ≡ h`, `s* ≡ s`, `t* ≡ t (mod m)`, `h*` monic,
`deg g* = deg g` and `deg h* = deg h`. (They are given by the explicit formulas of
von zur Gathen–Gerhard's Algorithm 15.10, with `g*` truncated to degree `deg g`; the degree
bounds `deg s < deg h`, `deg t < deg g` of the source are not needed.) See von zur Gathen–Gerhard,
*Modern Computer Algebra*, Theorem 15.11, p. 446. -/
theorem exists_hensel_step {R : Type*} [CommRing R] (m : R) {f g h s t : R[X]}
    (hfgh : C m ∣ f - g * h) (hst : C m ∣ s * g + t * h - 1) (hh : h.Monic)
    (hdeg : f.natDegree = g.natDegree + h.natDegree)
    (hlc : ∀ r : R, m ∣ f.leadingCoeff * r → m ∣ r) :
    ∃ g' h' s' t' : R[X], C (m ^ 2) ∣ f - g' * h' ∧ C (m ^ 2) ∣ s' * g' + t' * h' - 1 ∧
      C m ∣ g' - g ∧ C m ∣ h' - h ∧ C m ∣ s' - s ∧ C m ∣ t' - t ∧ h'.Monic ∧
      g'.natDegree = g.natDegree ∧ h'.natDegree = h.natDegree := by
  by_cases hu : IsUnit m
  · have hu' : ∀ u : R[X], C (m ^ 2) ∣ u := fun u ↦ (isUnit_C.mpr (hu.pow 2)).dvd
    exact ⟨g, h, s, t, hu' _, hu' _, by simp, by simp, by simp, by simp, hh, rfl, rfl⟩
  have hnt : Nontrivial R := by
    by_contra hR
    rw [not_nontrivial_iff_subsingleton] at hR
    exact hu (isUnit_of_subsingleton m)
  obtain ⟨e₁, he₁⟩ := hfgh
  obtain ⟨w, hw⟩ := hst
  set u := s * e₁
  set n := g.natDegree
  set g₁ := g + C m * (t * e₁ + (u /ₘ h) * g) with hg₁
  set h' := h + C m * (u %ₘ h) with hh'
  have hmod := modByMonic_add_div u h
  have hδh : (C m * (u %ₘ h)).degree < h.degree := by
    rw [C_mul']
    exact (degree_smul_le _ _).trans_lt (degree_modByMonic_lt u hh)
  have hm' : h'.Monic := hh.add_of_left hδh
  have hdh' : h'.natDegree = h.natDegree := natDegree_add_eq_left_of_degree_lt hδh
  have he' : f - g₁ * h' = C (m ^ 2) * (-(e₁ * w) - (t * e₁ + (u /ₘ h) * g) * (u %ₘ h)) := by
    rw [map_pow]
    linear_combination he₁ - C m * e₁ * hw - g * C m * hmod
  -- the coefficients of `g₁` above degree `n` are divisible by `m²`
  have hhigh : ∀ i, n < i → m ^ 2 ∣ g₁.coeff i := by
    set π := Ideal.Quotient.mk (Ideal.span {m ^ 2})
    have hπ : ∀ r, π r = 0 ↔ m ^ 2 ∣ r := fun r ↦
      Ideal.Quotient.eq_zero_iff_mem.trans Ideal.mem_span_singleton
    have : Nontrivial (R ⧸ Ideal.span {m ^ 2}) := Ideal.Quotient.nontrivial_iff.mpr (by
      rw [Ne, Ideal.span_singleton_eq_top, isUnit_pow_iff two_ne_zero]
      exact hu)
    have hmap : f.map π = h'.map π * g₁.map π := by
      rw [← Polynomial.map_mul, mul_comm, ← sub_eq_zero, ← Polynomial.map_sub, he',
        Polynomial.map_mul, map_C, (hπ _).mpr dvd_rfl, C_0, zero_mul]
    have hle : (g₁.map π).natDegree ≤ n := by
      by_cases h0 : g₁.map π = 0
      · rw [h0, natDegree_zero]
        exact Nat.zero_le _
      have := natDegree_map_le (f := π) (p := f)
      rw [hmap, (hm'.map π).natDegree_mul' h0, hm'.natDegree_map, hdh', hdeg] at this
      omega
    intro i hi
    rw [← hπ, ← coeff_map]
    exact (natDegree_le_iff_coeff_eq_zero.mp hle) i hi
  have hg₁g : C m ∣ g₁ - g := ⟨t * e₁ + (u /ₘ h) * g, by rw [hg₁]; ring⟩
  -- truncate `g₁` to degree `n`
  set g' := ∑ i ∈ Finset.range (n + 1), C (g₁.coeff i) * X ^ i
  have hcoeff : ∀ i, g'.coeff i = if i < n + 1 then g₁.coeff i else 0 := fun i ↦ by
    simp [g', Finset.mem_range]
  have htr : C (m ^ 2) ∣ g₁ - g' := by
    rw [C_dvd_iff_dvd_coeff]
    intro i
    rw [coeff_sub, hcoeff]
    split_ifs with hi
    · rw [sub_self]
      exact dvd_zero _
    · rw [sub_zero]
      exact hhigh i (by omega)
  have hg'g : C m ∣ g' - g := by
    rw [C_dvd_iff_dvd_coeff]
    intro i
    rw [coeff_sub, hcoeff]
    split_ifs with hi
    · rw [← coeff_sub]
      exact (C_dvd_iff_dvd_coeff _ _).mp hg₁g i
    · rw [zero_sub, coeff_eq_zero_of_natDegree_lt (by omega), neg_zero]
      exact dvd_zero _
  have hdg' : g'.natDegree = n := by
    refine le_antisymm (natDegree_le_iff_coeff_eq_zero.mpr fun i hi ↦ ?_)
      (le_natDegree_of_ne_zero ?_)
    · rw [hcoeff]
      exact ite_eq_right_iff.mpr fun h ↦ absurd h (by omega)
    · intro h0
      rw [hcoeff, ite_eq_right_iff] at h0
      replace h0 := h0 (by omega)
      refine hu (isUnit_of_dvd_one (hlc 1 ?_))
      have h1 : m ∣ g.leadingCoeff := by
        have := (C_dvd_iff_dvd_coeff _ _).mp hg₁g n
        rwa [coeff_sub, h0, zero_sub, dvd_neg] at this
      have h2 := (C_dvd_iff_dvd_coeff _ _).mp ⟨e₁, he₁⟩ (n + h.natDegree)
      rw [coeff_sub, coeff_mul_degree_add_degree, hh.leadingCoeff, mul_one, ← hdeg] at h2
      rw [mul_one]
      have := dvd_add h2 h1
      rwa [sub_add_cancel] at this
  -- the corrected Bézout cofactors
  obtain ⟨a, ha⟩ := hg'g
  obtain ⟨c, hc⟩ := htr
  set β := w + s * a + t * (u %ₘ h)
  have hb : s * g' + t * h' - 1 = C m * β := by
    rw [hh']
    linear_combination hw + s * ha
  refine ⟨g', h', s - s * (C m * β), t - t * (C m * β), ⟨c * h' +
      (-(e₁ * w) - (t * e₁ + (u /ₘ h) * g) * (u %ₘ h)), ?_⟩, ⟨-(β ^ 2), ?_⟩, ⟨a, ha⟩,
      ⟨u %ₘ h, by rw [hh']; ring⟩, ⟨-(s * β), by ring⟩, ⟨-(t * β), by ring⟩, hm', hdg', hdh'⟩
  · linear_combination he' + h' * hc
  · rw [map_pow]
    linear_combination (1 - C m * β) * hb

/-- A polynomial over `ℤ` whose reduction modulo `p` vanishes is divisible by `p`. -/
theorem C_dvd_of_map_eq_zero {p : ℕ} {u : ℤ[X]} (hu : u.map (Int.castRingHom (ZMod p)) = 0) :
    C (p : ℤ) ∣ u := by
  rw [C_dvd_iff_dvd_coeff]
  intro i
  rw [← ZMod.intCast_zmod_eq_zero_iff_dvd, ← eq_intCast (Int.castRingHom (ZMod p)), ← coeff_map,
    hu, coeff_zero]

/-- A polynomial over `ℤ` divisible by `p` reduces to `0` modulo `p`. -/
theorem map_eq_zero_of_C_dvd {p : ℕ} {u : ℤ[X]} (hu : C (p : ℤ) ∣ u) :
    u.map (Int.castRingHom (ZMod p)) = 0 := by
  obtain ⟨v, rfl⟩ := hu
  rw [Polynomial.map_mul, map_C, eq_intCast, Int.cast_natCast, ZMod.natCast_self, C_0, zero_mul]


/-- **Hensel's lemma over `ℤ`**: let `f, g, h ∈ ℤ[x]` and `p` a natural number with
`f ≡ g h (mod p)`, `h` monic, and `g, h` coprime in `(ℤ/p)[x]`. Then for every `k` there are
`g_k, h_k ∈ ℤ[x]` with `f ≡ g_k h_k (mod pᵏ)`, `g_k ≡ g` and `h_k ≡ h (mod p)`, `h_k` monic and
`deg h_k = deg h`. Neither `f` nor `g` need be monic, and `p` may divide `lc(f)`. (For `k = 0`
the statement is trivial. The sources take `p` prime, `p ∤ lc(f)` and `deg f = deg g + deg h`.)
The lift is constructed by linear steps from `pᵏ` to `pᵏ⁺¹`: with `f - g_k h_k = pᵏ e` and
`s g + t h ≡ 1 (mod p)`, divide `s e = q h_k + b` by the monic `h_k` and put
`h_{k+1} = h_k + pᵏ b`, `g_{k+1} = g_k + pᵏ (e t + q g)`. See von zur Gathen–Gerhard,
*Modern Computer Algebra*, Theorem 15.12, p. 447, and Mignotte–Ştefănescu, *Polynomials: An
Algorithmic Approach*, Theorem 4.2.3, p. 252. -/
theorem exists_hensel_lift_int {p : ℕ} {f g h : ℤ[X]}
    (hfgh : C (p : ℤ) ∣ f - g * h) (hh : h.Monic)
    (hcop : IsCoprime (g.map (Int.castRingHom (ZMod p))) (h.map (Int.castRingHom (ZMod p))))
    (k : ℕ) :
    ∃ gₖ hₖ : ℤ[X], C ((p : ℤ) ^ k) ∣ f - gₖ * hₖ ∧ C (p : ℤ) ∣ gₖ - g ∧
      C (p : ℤ) ∣ hₖ - h ∧ hₖ.Monic ∧ hₖ.natDegree = h.natDegree := by
  obtain ⟨s', t', hst⟩ := hcop
  obtain ⟨s, rfl⟩ := map_surjective (Int.castRingHom (ZMod p))
    (ZMod.ringHom_surjective (Int.castRingHom (ZMod p))) s'
  obtain ⟨t, rfl⟩ := map_surjective (Int.castRingHom (ZMod p))
    (ZMod.ringHom_surjective (Int.castRingHom (ZMod p))) t'
  have hst' : C (p : ℤ) ∣ s * g + t * h - 1 := by
    apply C_dvd_of_map_eq_zero
    simp only [Polynomial.map_sub, Polynomial.map_add, Polynomial.map_mul, Polynomial.map_one,
      hst, sub_self]
  rcases k with _ | k
  · exact ⟨g, h, by simp, by simp, by simp, hh, rfl⟩
  induction k with
  | zero => exact ⟨g, h, by simpa using hfgh, by simp, by simp, hh, rfl⟩
  | succ k ih =>
    obtain ⟨gk, hk, ⟨e, he⟩, hg, hh', hm, hd⟩ := ih
    obtain ⟨w1, h1⟩ := hst'
    obtain ⟨w2, h2⟩ := hg
    obtain ⟨w3, h3⟩ := hh'
    have hdiv : (s * e) %ₘ hk + hk * ((s * e) /ₘ hk) = s * e := modByMonic_add_div (s * e) hk
    have hlt : (C ((p : ℤ) ^ (k + 1)) * ((s * e) %ₘ hk)).degree < hk.degree := by
      refine lt_of_le_of_lt ?_ (degree_modByMonic_lt (s * e) hm)
      refine (degree_mul_le _ _).trans ?_
      calc (C ((p : ℤ) ^ (k + 1))).degree + ((s * e) %ₘ hk).degree
          ≤ 0 + ((s * e) %ₘ hk).degree := by gcongr; exact degree_C_le
        _ = ((s * e) %ₘ hk).degree := zero_add _
    generalize (s * e) %ₘ hk = b at hdiv hlt
    generalize (s * e) /ₘ hk = q at hdiv
    have hP1 : C ((p : ℤ) ^ (k + 1)) = C ((p : ℤ) ^ k) * C (p : ℤ) := by
      rw [← C_mul, pow_succ]
    have hP2 : C ((p : ℤ) ^ (k + 1 + 1)) = C ((p : ℤ) ^ k) * C (p : ℤ) * C (p : ℤ) := by
      rw [← C_mul, ← C_mul, pow_succ, pow_succ]
    have hc : C (p : ℤ) ∣ C ((p : ℤ) ^ (k + 1)) := ⟨C ((p : ℤ) ^ k), by rw [hP1, mul_comm]⟩
    refine ⟨gk + C ((p : ℤ) ^ (k + 1)) * (e * t + q * g), hk + C ((p : ℤ) ^ (k + 1)) * b,
      ?_, ?_, ?_, hm.add_of_left hlt, (natDegree_add_eq_left_of_degree_lt hlt).trans hd⟩
    · refine ⟨-e * (w1 + t * w3 + s * w2) + q * hk * w2 -
        C ((p : ℤ) ^ k) * (e * t + q * g) * b, ?_⟩
      rw [hP2]
      rw [hP1] at he ⊢
      linear_combination he - C ((p : ℤ) ^ k) * C (p : ℤ) * gk * hdiv +
        C ((p : ℤ) ^ k) * C (p : ℤ) * q * hk * h2 -
        C ((p : ℤ) ^ k) * C (p : ℤ) * e * (h1 + t * h3 + s * h2)
    · have e1 : gk + C ((p : ℤ) ^ (k + 1)) * (e * t + q * g) - g =
          (gk - g) + C ((p : ℤ) ^ (k + 1)) * (e * t + q * g) := by ring
      rw [e1]
      exact dvd_add ⟨w2, h2⟩ (hc.mul_right _)
    · have e1 : hk + C ((p : ℤ) ^ (k + 1)) * b - h = (hk - h) + C ((p : ℤ) ^ (k + 1)) * b := by
        ring
      rw [e1]
      exact dvd_add ⟨w3, h3⟩ (hc.mul_right _)

/-- **Uniqueness of Hensel lifting over `ℤ`**: let `p` be a prime and `g, h ∈ ℤ[x]` coprime in
`𝔽_p[x]`. Two lifts `(g_k, h_k)` and `(g'_k, h'_k)` with `f ≡ g_k h_k ≡ g'_k h'_k (mod pᵏ)`,
both congruent to `(g, h)` modulo `p`, with `h_k, h'_k` monic of degree `deg h`, agree modulo
`pᵏ`. See von zur Gathen–Gerhard, *Modern Computer Algebra*, Theorem 15.14, p. 448, and
Mignotte–Ştefănescu, *Polynomials: An Algorithmic Approach*, Theorem 4.2.3, p. 252. -/
theorem hensel_lift_int_unique {p : ℕ} (hp : p.Prime) {f g h : ℤ[X]}
    (hcop : IsCoprime (g.map (Int.castRingHom (ZMod p))) (h.map (Int.castRingHom (ZMod p))))
    {k : ℕ} {g₁ h₁ g₂ h₂ : ℤ[X]}
    (h₁f : C ((p : ℤ) ^ k) ∣ f - g₁ * h₁) (h₁g : C (p : ℤ) ∣ g₁ - g) (h₁h : C (p : ℤ) ∣ h₁ - h)
    (h₁m : h₁.Monic) (h₁d : h₁.natDegree = h.natDegree)
    (h₂f : C ((p : ℤ) ^ k) ∣ f - g₂ * h₂) (h₂g : C (p : ℤ) ∣ g₂ - g) (h₂h : C (p : ℤ) ∣ h₂ - h)
    (h₂m : h₂.Monic) (h₂d : h₂.natDegree = h.natDegree) :
    C ((p : ℤ) ^ k) ∣ g₁ - g₂ ∧ C ((p : ℤ) ^ k) ∣ h₁ - h₂ := by
  have : Fact p.Prime := ⟨hp⟩
  set π := Int.castRingHom (ZMod p)
  have hmapeq : ∀ {u v : ℤ[X]}, C (p : ℤ) ∣ u - v → u.map π = v.map π := fun huv ↦ by
    rw [← sub_eq_zero, ← Polynomial.map_sub]
    exact map_eq_zero_of_C_dvd huv
  have hg₁ := hmapeq h₁g
  have hh₁ := hmapeq h₁h
  have hg₂ := hmapeq h₂g
  have hcop' : IsCoprime (h₁.map π) (g₂.map π) := by
    rw [hh₁, hg₂]
    exact hcop.symm
  have hk : C ((p : ℤ) ^ k) ∣ g₁ * h₁ - g₂ * h₂ := by
    have := dvd_sub h₂f h₁f
    rwa [sub_sub_sub_cancel_left] at this
  have claim : ∀ i, 1 ≤ i → i ≤ k → C ((p : ℤ) ^ i) ∣ g₁ - g₂ ∧ C ((p : ℤ) ^ i) ∣ h₁ - h₂ := by
    intro i hi
    induction i, hi using Nat.le_induction with
    | base =>
      intro _
      rw [pow_one, ← sub_sub_sub_cancel_right g₁ g₂ g, ← sub_sub_sub_cancel_right h₁ h₂ h]
      exact ⟨dvd_sub h₁g h₂g, dvd_sub h₁h h₂h⟩
    | succ i hi ih =>
      intro hik
      obtain ⟨⟨U, hU⟩, ⟨V, hV⟩⟩ := ih (by omega)
      have hpi : C ((p : ℤ) ^ i) ≠ 0 := by
        rw [Ne, C_eq_zero]
        exact pow_ne_zero _ (Int.natCast_ne_zero.mpr hp.ne_zero)
      have hUV : C (p : ℤ) ∣ U * h₁ + V * g₂ := by
        have h1 : C ((p : ℤ) ^ i) * C (p : ℤ) ∣ C ((p : ℤ) ^ i) * (U * h₁ + V * g₂) := by
          rw [← map_mul, ← pow_succ]
          refine (_root_.map_dvd C (pow_dvd_pow _ hik)).trans ?_
          convert hk using 1
          linear_combination -(h₁ * hU) - g₂ * hV
        exact (mul_dvd_mul_iff_left hpi).mp h1
      have hUV' := map_eq_zero_of_C_dvd hUV
      rw [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_mul] at hUV'
      have hdV : (V.map π).degree < (h₁.map π).degree := by
        rw [h₁m.degree_map π]
        have hlt : (h₁ - h₂).degree < h₁.degree := degree_sub_lt_left
          (by rw [degree_eq_natDegree h₁m.ne_zero, degree_eq_natDegree h₂m.ne_zero, h₁d, h₂d])
          h₁m.ne_zero (by rw [h₁m.leadingCoeff, h₂m.leadingCoeff])
        rw [hV, degree_C_mul (pow_ne_zero _ (Int.natCast_ne_zero.mpr hp.ne_zero))] at hlt
        exact degree_map_le.trans_lt hlt
      have hV0 : V.map π = 0 := by
        refine eq_zero_of_dvd_of_degree_lt ?_ hdV
        refine hcop'.dvd_of_dvd_mul_right ⟨-(U.map π), ?_⟩
        linear_combination hUV'
      have hU0 : U.map π = 0 := by
        rw [hV0, zero_mul, add_zero] at hUV'
        exact (mul_eq_zero.mp hUV').resolve_right (h₁m.map π).ne_zero
      rw [pow_succ, map_mul, hU, hV]
      exact ⟨mul_dvd_mul_left _ (C_dvd_of_map_eq_zero hU0),
        mul_dvd_mul_left _ (C_dvd_of_map_eq_zero hV0)⟩
  rcases Nat.eq_zero_or_pos k with rfl | hk0
  · rw [pow_zero, map_one]
    exact ⟨one_dvd _, one_dvd _⟩
  · exact claim k hk0 le_rfl

end Polynomial

end POLY
