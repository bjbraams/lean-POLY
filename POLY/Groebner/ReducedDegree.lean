/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import TauCeti.RingTheory.MvPolynomial.Groebner.Reduced
import Mathlib.Basic.Finite.Sigma
import POLY.Groebner.SmallWeight

/-!
# From Gröbner bases of bounded degree to the reduced Gröbner basis

Let `I ⊆ F[x₁, …, xₙ]` be an ideal and `m` a monomial order. Suppose that every leading monomial
of `I` is divisible by the leading monomial of an element of `I` of total degree at most `B`,
that is, `I` has a Gröbner basis of total degree at most `B`. For a degree-compatible order the
members of the reduced Gröbner basis then also have total degree at most `B`. For other orders,
such as the lexicographic order, reducing the non-leading terms can raise the degree: the
reduced basis element with leading monomial `μ` is `X^μ` minus its normal form, and the normal
form may contain monomials of larger degree.

The degree growth is nevertheless bounded. Reduction replaces a monomial `X^γ X^ν` by the
monomials `X^γ X^u`, where `X^u` runs over the non-leading monomials of a basis element with
leading monomial `X^ν`. Choose a positive weight `w` with `w u < w ν` for all these finitely many
pairs; it can be taken with entries at most `n! (B + 1) ^ n`
(`POLY.MonomialOrder.exists_small_pos_weight_lt`). Then the potential `deg t + B · w t` does not
increase under reduction steps, and it bounds the degree of every monomial of the reduced basis
element.

## Main results

* `POLY.MonomialOrder.exists_sub_mem_forall_not_degree_le`: reduction modulo a set of reducers
  controlled by a potential function.
* `POLY.MonomialOrder.IsReducedGroebnerBasis.totalDegree_le_of_forall_exists_totalDegree_le`:
  the degree bound for the reduced Gröbner basis in terms of the degree of some Gröbner basis.

## References

* D. Cox, J. Little, D. O'Shea, *Ideals, Varieties, and Algorithms*, Chapter 2, §7
  (construction of the reduced Gröbner basis by reduction).
-/

public section

namespace POLY

namespace MonomialOrder

open _root_.MvPolynomial
open scoped _root_.MonomialOrder

variable {σ F : Type*} [Field F] {m : _root_.MonomialOrder σ}

/-- The monomials of `monomial γ c * h` are the translates by `γ` of the monomials of `h`. -/
theorem exists_eq_add_of_mem_support_monomial_mul {γ t : σ →₀ ℕ} {c : F}
    {h : MvPolynomial σ F} (ht : t ∈ (monomial γ c * h).support) :
    ∃ u ∈ h.support, t = γ + u := by
  classical
  rw [MvPolynomial.mem_support_iff, coeff_monomial_mul'] at ht
  split_ifs at ht with hγ
  · exact ⟨t - γ, MvPolynomial.mem_support_iff.2 (right_ne_zero_of_mul ht),
      (add_tsub_cancel_of_le hγ).symm⟩
  · exact absurd rfl ht

/-- One reduction step: if some monomial of `p` is divisible by the leading monomial of `h`, it
can be removed by subtracting a multiple of `h`; the new monomials are smaller in the order and
their potential is controlled. -/
theorem exists_reduction_step {h : MvPolynomial σ F} (p : MvPolynomial σ F) (hh : h ≠ 0)
    {s : σ →₀ ℕ} (hle : m.degree h ≤ s) :
    ∃ q : MvPolynomial σ F, q ∈ Ideal.span {h} ∧ s ∉ (p - q).support ∧
      ∀ t ∈ (p - q).support, t ∈ p.support ∨
        ∃ u ∈ h.support, t = (s - m.degree h) + u ∧ (u ≠ m.degree h → t ≺[m] s) := by
  classical
  set γ := s - m.degree h
  have hγ : γ + m.degree h = s := tsub_add_cancel_of_le hle
  set c := p.coeff s * (m.leadingCoeff h)⁻¹
  refine ⟨monomial γ c * h, Ideal.mul_mem_left _ _ (Ideal.mem_span_singleton_self h), ?_,
    fun t ht ↦ ?_⟩
  · rw [MvPolynomial.notMem_support_iff, coeff_sub]
    nth_rw 2 [← hγ]
    rw [coeff_monomial_mul]
    simp only [c, MonomialOrder.leadingCoeff, mul_assoc]
    rw [inv_mul_cancel₀ (m.coeff_degree_ne_zero_iff.2 hh), mul_one, sub_self]
  · by_cases htp : t ∈ p.support
    · exact .inl htp
    · right
      have ht' : t ∈ (monomial γ c * h).support := by
        rw [MvPolynomial.mem_support_iff] at ht ⊢
        rw [MvPolynomial.notMem_support_iff] at htp
        intro h0
        rw [coeff_sub, htp, h0, sub_zero] at ht
        exact ht rfl
      obtain ⟨u, hu, rfl⟩ := exists_eq_add_of_mem_support_monomial_mul ht'
      refine ⟨u, hu, rfl, fun hne ↦ ?_⟩
      rw [← hγ, map_add, map_add]
      exact add_lt_add_right (lt_of_le_of_ne (m.le_degree hu) fun h ↦ hne (m.toSyn.injective h)) _

/-- Reduction modulo a set `R ⊆ I` of nonzero reducers, controlled by a potential `P` on
monomials which does not increase when a monomial `X^γ X^{deg h}` is replaced by `X^γ X^u` for a
monomial `X^u` of a reducer `h`: every `p` whose monomials have potential at most `Q` is congruent
modulo `I` to a polynomial whose monomials have potential at most `Q` and are not divisible by
the leading monomial of any reducer. -/
theorem exists_sub_mem_forall_not_degree_le {I : Ideal (MvPolynomial σ F)}
    {R : Set (MvPolynomial σ F)} (hRI : R ⊆ I) (hR0 : ∀ h ∈ R, h ≠ 0) (P : (σ →₀ ℕ) → ℕ)
    (hP : ∀ h ∈ R, ∀ u ∈ h.support, ∀ γ, P (γ + u) ≤ P (γ + m.degree h)) (Q : ℕ)
    (p : MvPolynomial σ F) (hp : ∀ t ∈ p.support, P t ≤ Q) :
    ∃ r, p - r ∈ I ∧ ∀ t ∈ r.support, (∀ h ∈ R, ¬ m.degree h ≤ t) ∧ P t ≤ Q := by
  classical
  -- `Φ p`: the conclusion for `p`; `NS t`: the monomial `t` is reducible.
  let Φ : MvPolynomial σ F → Prop := fun p ↦
    ∃ r, p - r ∈ I ∧ ∀ t ∈ r.support, (∀ h ∈ R, ¬ m.degree h ≤ t) ∧ P t ≤ Q
  let NS : (σ →₀ ℕ) → Prop := fun t ↦ ∃ h ∈ R, m.degree h ≤ t
  have hbase (p : MvPolynomial σ F) (hp : ∀ t ∈ p.support, P t ≤ Q)
      (hN : ∀ t ∈ p.support, ¬ NS t) : Φ p :=
    ⟨p, by simp, fun t ht ↦ ⟨fun h hR hle ↦ hN t ht ⟨h, hR, hle⟩, hp t ht⟩⟩
  have key : ∀ a : m.syn, ∀ p : MvPolynomial σ F, (∀ t ∈ p.support, P t ≤ Q) →
      (∀ t ∈ p.support, NS t → m.toSyn t ≤ a) → Φ p := by
    intro a
    induction a using WellFoundedLT.induction with
    | ind a ih =>
    -- Polynomials whose reducible monomials lie strictly below `a`.
    have hlt (p : MvPolynomial σ F) (hp : ∀ t ∈ p.support, P t ≤ Q)
        (hN : ∀ t ∈ p.support, NS t → m.toSyn t < a) : Φ p := by
      by_cases hne : (p.support.filter NS).Nonempty
      · obtain ⟨t₀, ht₀, hmax⟩ := (p.support.filter NS).exists_max_image m.toSyn hne
        rw [Finset.mem_filter] at ht₀
        exact ih _ (hN t₀ ht₀.1 ht₀.2) p hp fun t ht hNS ↦
          hmax t (Finset.mem_filter.2 ⟨ht, hNS⟩)
      · exact hbase p hp fun t ht hNS ↦ hne ⟨t, Finset.mem_filter.2 ⟨ht, hNS⟩⟩
    intro p hp hN
    set s := m.toSyn.symm a
    by_cases hs : s ∈ p.support ∧ NS s
    · obtain ⟨hsp, h, hR, hle⟩ := hs
      obtain ⟨q, hq, hsq, hsupp⟩ := exists_reduction_step (m := m) p (hR0 h hR) hle
      have hPs : P (s - m.degree h + m.degree h) ≤ Q := by
        rw [tsub_add_cancel_of_le hle]
        exact hp s hsp
      have hPq (t) (ht : t ∈ (p - q).support) : P t ≤ Q := by
        rcases hsupp t ht with ht | ⟨u, hu, rfl, -⟩
        · exact hp t ht
        · exact (hP h hR u hu _).trans hPs
      have hNq (t) (ht : t ∈ (p - q).support) (hNS : NS t) : m.toSyn t < a := by
        have hts : t ≠ s := fun h ↦ hsq (h ▸ ht)
        rcases hsupp t ht with ht | ⟨u, hu, rfl, hlt⟩
        · exact lt_of_le_of_ne (hN t ht hNS) fun h ↦ hts (by simp [s, ← h])
        · refine lt_of_lt_of_eq (hlt fun hu' ↦ hts ?_) (by simp [s])
          rw [hu', tsub_add_cancel_of_le hle]
      obtain ⟨r, hr, hr'⟩ := hlt (p - q) hPq hNq
      refine ⟨r, ?_, hr'⟩
      have : p - r = (p - q - r) + q := by ring
      rw [this]
      exact I.add_mem hr ((Ideal.span_singleton_le_iff_mem I).2 (hRI hR) hq)
    · refine hlt p hp fun t ht hNS ↦ lt_of_le_of_ne (hN t ht hNS) fun h ↦ hs ?_
      have : t = s := by simp [s, ← h]
      exact this ▸ ⟨ht, hNS⟩
  by_cases hne : (p.support.filter NS).Nonempty
  · obtain ⟨t₀, -, hmax⟩ := (p.support.filter NS).exists_max_image m.toSyn hne
    exact key _ p hp fun t ht hNS ↦ hmax t (Finset.mem_filter.2 ⟨ht, hNS⟩)
  · exact hbase p hp fun t ht hNS ↦ hne ⟨t, Finset.mem_filter.2 ⟨ht, hNS⟩⟩

/-- The total degree is the maximum of `Finsupp.degree` over the support. -/
theorem degree_le_totalDegree {p : MvPolynomial σ F} {t : σ →₀ ℕ} (ht : t ∈ p.support) :
    t.degree ≤ p.totalDegree :=
  le_totalDegree ht

/-- A polynomial whose monomials have degree at most `D` has total degree at most `D`. -/
theorem totalDegree_le_of_forall_degree_le {p : MvPolynomial σ F} {D : ℕ}
    (h : ∀ t ∈ p.support, t.degree ≤ D) : p.totalDegree ≤ D :=
  Finset.sup_le h

/-- The weight of an exponent is at most its degree times the largest weight. -/
theorem weight_le_mul_degree {w : σ → ℕ} {M : ℕ} (hw : ∀ i, w i ≤ M) (t : σ →₀ ℕ) :
    Finsupp.weight w t ≤ M * t.degree := by
  rw [Finsupp.weight_apply, Finsupp.degree_apply, Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  simp only [smul_eq_mul]
  rw [mul_comm]
  exact Nat.mul_le_mul_right _ (hw i)

/-- In a reduced Gröbner basis, the monomials other than the leading one of a basis element are
not divisible by the leading monomial of any basis element. -/
theorem IsReducedGroebnerBasis.not_degree_le_of_ne {m : _root_.MonomialOrder σ}
    {G : Set (MvPolynomial σ F)} {I : Ideal (MvPolynomial σ F)} (hG : m.IsReducedGroebnerBasis G I)
    {g : MvPolynomial σ F} (hg : g ∈ G) {t : σ →₀ ℕ} (ht : t ∈ g.support) (hne : t ≠ m.degree g)
    {h : MvPolynomial σ F} (hh : h ∈ G) : ¬ m.degree h ≤ t := by
  by_cases hhg : h = g
  · subst hhg
    intro hle
    exact hne (m.toSyn.injective (le_antisymm (m.le_degree ht) (m.toSyn_monotone hle)))
  · exact hG.not_degree_le g hg t ht h hh hhg

/-- **Degree of the reduced Gröbner basis from a Gröbner basis of bounded degree.** Let `G` be the
reduced Gröbner basis of `I ⊆ F[x₁, …, xₙ]` for an arbitrary monomial order, and suppose that the
leading monomial of every nonzero element of `I` is divisible by the leading monomial of a nonzero
element of `I` of total degree at most `B`. Then every member of `G` has total degree at most
`B + B · (B · n! (B + 1) ^ n)`. -/
theorem IsReducedGroebnerBasis.totalDegree_le_of_forall_exists_totalDegree_le {n : ℕ}
    {m : _root_.MonomialOrder (Fin n)} {G : Set (MvPolynomial (Fin n) F)}
    {I : Ideal (MvPolynomial (Fin n) F)} (hG : m.IsReducedGroebnerBasis G I) {B : ℕ}
    (hB : ∀ f ∈ I, f ≠ 0 → ∃ g ∈ I, g ≠ 0 ∧ g.totalDegree ≤ B ∧ m.degree g ≤ m.degree f)
    {g : MvPolynomial (Fin n) F} (hg : g ∈ G) :
    g.totalDegree ≤ B + B * (B * (n.factorial * (B + 1) ^ n)) := by
  classical
  -- For each basis element a reducer of degree at most `B` with the same leading monomial.
  have hex (g : MvPolynomial (Fin n) F) (hg : g ∈ G) :
      ∃ f ∈ I, f ≠ 0 ∧ f.totalDegree ≤ B ∧ m.degree f = m.degree g := by
    obtain ⟨f, hfI, hf0, hfB, hfle⟩ :=
      hB g (hG.isGroebnerBasis.subset hg) (hG.ne_zero g hg)
    obtain ⟨g', hg', -, hg'f⟩ := hG.isGroebnerBasis.exists_degree_le_degree hfI hf0
    have := hG.eq_of_degree_le hg hg' (hg'f.trans hfle)
    subst this
    exact ⟨f, hfI, hf0, hfB, le_antisymm hfle hg'f⟩
  choose! f hfI hf0 hfB hfdeg using hex
  have hdegB (g : MvPolynomial (Fin n) F) (hg : g ∈ G) {u : Fin n →₀ ℕ}
      (hu : u ∈ (f g).support) : u.degree ≤ B :=
    (degree_le_totalDegree hu).trans (hfB g hg)
  have hνsupp (g : MvPolynomial (Fin n) F) (hg : g ∈ G) : m.degree g ∈ (f g).support :=
    hfdeg g hg ▸ m.degree_mem_support (hf0 g hg)
  -- A small weight separating the non-leading monomials of the reducers from their leading ones.
  have : Finite G := hG.finite.to_subtype
  let ι := {p : Σ g : G, (f g).support //
    (p.2 : Fin n →₀ ℕ) ≠ m.degree (p.1 : MvPolynomial (Fin n) F)}
  obtain ⟨w, hw0, hwM, hw⟩ := MonomialOrder.exists_small_pos_weight_lt m (ι := ι) (K := B)
    (a := fun p ↦ (p.1.2 : Fin n →₀ ℕ)) (b := fun p ↦ m.degree (p.1.1 : MvPolynomial (Fin n) F))
    (fun p ↦ by
      obtain ⟨⟨⟨g, hg⟩, ⟨u, hu⟩⟩, hne⟩ := p
      have hle := m.le_degree hu
      rw [hfdeg g hg] at hle
      exact lt_of_le_of_ne hle fun h ↦ hne (m.toSyn.injective h))
    (fun p i ↦ (Finsupp.le_degree i _).trans (hdegB _ p.1.1.2 p.1.2.2))
    (fun p i ↦ (Finsupp.le_degree i _).trans (hdegB _ p.1.1.2 (hνsupp _ p.1.1.2)))
  set M := n.factorial * (B + 1) ^ n
  -- The potential `deg t + B · w t` does not increase under reduction.
  let P : (Fin n →₀ ℕ) → ℕ := fun t ↦ t.degree + B * Finsupp.weight w t
  have hP : ∀ h ∈ f '' G, ∀ u ∈ h.support, ∀ γ, P (γ + u) ≤ P (γ + m.degree h) := by
    rintro _ ⟨g, hg, rfl⟩ u hu γ
    rw [hfdeg g hg]
    by_cases hne : u = m.degree g
    · rw [hne]
    have hlt := hw ⟨⟨⟨g, hg⟩, ⟨u, hu⟩⟩, hne⟩
    have hdu := hdegB g hg hu
    simp only [P, map_add] at hlt ⊢
    have : B * Finsupp.weight w u + B ≤ B * Finsupp.weight w (m.degree g) := by
      rw [← mul_add_one]
      exact Nat.mul_le_mul_left _ hlt
    nlinarith
  set ν := m.degree g
  obtain ⟨r, hrI, hr⟩ := exists_sub_mem_forall_not_degree_le (m := m) (I := I) (R := f '' G)
    (by rintro _ ⟨g, hg, rfl⟩; exact hfI g hg) (by rintro _ ⟨g, hg, rfl⟩; exact hf0 g hg) P hP
    (P ν) (monomial ν 1) (fun t ht ↦ by
      rw [support_monomial, ite_eq_right one_ne_zero, Finset.mem_singleton] at ht
      rw [ht])
  have hrstd (t) (ht : t ∈ r.support) (h : MvPolynomial (Fin n) F) (hh : h ∈ G) :
      ¬ m.degree h ≤ t := by
    rw [← hfdeg h hh]
    exact (hr t ht).1 _ ⟨h, hh, rfl⟩
  -- `g` is `X^ν - r`.
  have hgeq : g = monomial ν 1 - r := by
    set D := g - (monomial ν 1 - r)
    have hDI : D ∈ I := by
      have := I.sub_mem (hG.isGroebnerBasis.subset hg) hrI
      simpa [D, sub_sub, add_comm] using this
    by_contra hne
    have hD0 : D ≠ 0 := sub_ne_zero.2 hne
    obtain ⟨h, hh, -, hle⟩ := hG.isGroebnerBasis.exists_degree_le_degree hDI hD0
    have ht := m.degree_mem_support hD0
    set t := m.degree D
    rw [MvPolynomial.mem_support_iff] at ht
    by_cases hrt : r.coeff t = 0
    · have hgt : g.coeff t ≠ (monomial ν (1 : F)).coeff t := by
        intro heq
        apply ht
        simp [D, heq, hrt]
      by_cases htν : t = ν
      · apply hgt
        rw [htν, coeff_monomial, ite_eq_left rfl]
        exact (hG.monic g hg).coeff_degree
      · rw [coeff_monomial, ite_eq_right (Ne.symm htν)] at hgt
        exact IsReducedGroebnerBasis.not_degree_le_of_ne hG hg
          (MvPolynomial.mem_support_iff.2 hgt) htν hh hle
    · exact hrstd t (MvPolynomial.mem_support_iff.2 hrt) h hh hle
  -- The degree bound.
  have hνB : ν.degree ≤ B := hdegB g hg (hνsupp g hg)
  have hPν : P ν ≤ B + B * (B * M) := by
    have := weight_le_mul_degree hwM ν
    simp only [P]
    have : Finsupp.weight w ν ≤ B * M :=
      this.trans (by rw [mul_comm]; exact Nat.mul_le_mul_right _ hνB)
    nlinarith
  refine (totalDegree_le_of_forall_degree_le fun t ht ↦ ?_).trans hPν
  rw [hgeq] at ht
  have ht' := support_sub _ _ _ ht
  rw [Finset.mem_union, support_monomial, ite_eq_right one_ne_zero, Finset.mem_singleton] at ht'
  rcases ht' with rfl | ht'
  · exact Nat.le_add_right _ _
  · exact (Nat.le_add_right _ _).trans (hr t ht').2

end MonomialOrder

end POLY
