/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import POLY.Groebner.ConeDecomposition
public import POLY.Groebner.MonomialCount
public import Mathlib.RingTheory.MvPolynomial.Ideal
public import Mathlib.RingTheory.Polynomial.Basic
public import Mathlib.RingTheory.PrincipalIdealDomain

/-!
# Standard cone decompositions of the standard monomials of a monomial ideal

Let `U ⊆ ℕ^σ` be an upward closed set of exponents: the exponents of the monomials of a monomial
ideal. Dubé's algorithm SPLIT decomposes the cone `x^h F[x_i : i ∈ u]` into cones contained in the
ideal and cones disjoint from it. If the cone meets the ideal and `h` is not in it, choose a set
`s ⊆ u` of maximal size such that `x^h F[x_i : i ∈ s]` avoids the ideal and a variable `i ∈ u \ s`,
and split `x^h F[u] = x^h F[u \ {i}] ⊕ x_i x^h F[u]`. The cones disjoint from the ideal produced by
the recursion form a `deg h`-standard family, and every minimal exponent of `U` in the cone,
other than `h`, has degree at most one more than the degree of some cone of the family.

The recursion terminates because the second branch strictly enlarges the colon `{c | h + c ∈ U}`,
by the maximality of `s`, and by Dickson's lemma (here: Hilbert's basis theorem applied to the
monomial ideals of these colons). Only the degrees and dimensions of the cones are kept, as in
`POLY.Cone.hilbertFn`.

## Main definitions

* `POLY.Cone.InCone h u a`: the exponent `a` lies in the cone `x^h F[x_i : i ∈ u]`.

## Main results

* `POLY.Cone.card_inCone`: the number of exponents of degree `z` in a cone.
* `POLY.Cone.exists_isStandard_hilbertFn_eq`: the exponents outside `U` have a `0`-standard cone
  decomposition, and every minimal nonzero exponent of `U` has degree at most one more than the
  degree of one of its cones (Dubé, Lemma 4.8 and Theorem 4.11).

## References

* T. W. Dubé, *The structure of polynomial ideals and Gröbner bases*, SIAM J. Comput. 19 (1990),
  750–773, §4.
* Y. Liang, *Degree bounds for Gröbner bases of modules*, arXiv:1905.07517 (2020), Algorithm 1,
  Lemma 18 and Lemma 19.
-/

public section

namespace POLY

namespace Cone

open Finset _root_.Finsupp

open scoped Classical

variable {σ : Type*}

/-- The exponent `a` lies in the cone `x^h F[x_i : i ∈ u]`. -/
def InCone (h : σ →₀ ℕ) (u : Finset σ) (a : σ →₀ ℕ) : Prop := h ≤ a ∧ ∀ i ∉ u, a i = h i

theorem inCone_empty {h a : σ →₀ ℕ} : InCone h ∅ a ↔ a = h := by
  constructor
  · rintro ⟨-, h2⟩
    ext i
    exact h2 i (Finset.notMem_empty i)
  · rintro rfl
    exact ⟨le_rfl, fun _ _ ↦ rfl⟩

theorem inCone_zero_univ [Fintype σ] (a : σ →₀ ℕ) : InCone 0 univ a :=
  ⟨Finsupp.le_def.2 fun _ ↦ Nat.zero_le _, fun i hi ↦ absurd (mem_univ i) hi⟩

theorem InCone.degree_le {h a : σ →₀ ℕ} {u : Finset σ} (ha : InCone h u a) :
    h.degree ≤ a.degree :=
  Finsupp.degree_mono ha.1

theorem InCone.mono {h a : σ →₀ ℕ} {u v : Finset σ} (ha : InCone h u a) (huv : u ⊆ v) :
    InCone h v a :=
  ⟨ha.1, fun i hi ↦ ha.2 i fun h' ↦ hi (huv h')⟩

/-- **Splitting a cone along a variable.** `x^h F[u] = x^h F[u \ {i}] ⊕ x_i x^h F[u]`. -/
theorem inCone_iff_or {h a : σ →₀ ℕ} {u : Finset σ} {i : σ} (hi : i ∈ u) :
    InCone h u a ↔ InCone h (u.erase i) a ∨ InCone (h + single i 1) u a := by
  constructor
  · rintro ⟨hle, hout⟩
    by_cases hai : a i = h i
    · refine Or.inl ⟨hle, fun j hj ↦ ?_⟩
      by_cases hji : j = i
      · rw [hji, hai]
      · exact hout j fun hju ↦ hj (mem_erase.2 ⟨hji, hju⟩)
    · refine Or.inr ⟨Finsupp.le_def.2 fun j ↦ ?_, fun j hj ↦ ?_⟩
      · have := Finsupp.le_def.1 hle j
        have := Finsupp.le_def.1 hle i
        by_cases hji : j = i
        · subst hji
          simp only [Finsupp.add_apply, single_eq_same]
          omega
        · simp only [Finsupp.add_apply, single_apply, Ne.symm hji, ↓reduceIte, add_zero]
          exact Finsupp.le_def.1 hle j
      · have hji : i ≠ j := fun h' ↦ hj (h' ▸ hi)
        simp [hout j hj, hji]
  · rintro (⟨hle, hout⟩ | ⟨hle, hout⟩)
    · exact ⟨hle, fun j hj ↦ hout j fun h' ↦ hj (mem_of_mem_erase h')⟩
    · refine ⟨le_trans le_self_add hle, fun j hj ↦ ?_⟩
      have hji : i ≠ j := fun h' ↦ hj (h' ▸ hi)
      simp [hout j hj, hji]

theorem not_inCone_of_inCone_erase {h a : σ →₀ ℕ} {u : Finset σ} {i : σ}
    (ha : InCone h (u.erase i) a) : ¬ InCone (h + single i 1) u a := by
  rintro ⟨hle, -⟩
  have h1 := ha.2 i (notMem_erase i u)
  have h2 := Finsupp.le_def.1 hle i
  simp only [Finsupp.add_apply, single_eq_same] at h2
  omega

/-- The exponents of degree `z` in the cone `x^h F[x_i : i ∈ u]` number
`#u multichoose (z - deg h)`. -/
theorem card_inCone [Fintype σ] (u : Finset σ) : ∀ (h : σ →₀ ℕ) (z : ℕ),
    #{a ∈ (univ : Finset σ).finsuppAntidiag z | InCone h u a} = coneHF h.degree u.card z := by
  induction u using Finset.induction_on with
  | empty =>
    intro h z
    rw [filter_congr fun a _ ↦ inCone_empty, Finset.filter_eq', Finset.card_empty, coneHF_zero]
    by_cases hz : z = h.degree
    · rw [ite_eq_left (POLY.Finsupp.mem_univ_finsuppAntidiag.2 hz.symm), ite_eq_left hz,
        card_singleton]
    · rw [ite_eq_right (fun h' ↦ hz (POLY.Finsupp.mem_univ_finsuppAntidiag.1 h').symm),
        ite_eq_right hz, Finset.card_empty]
  | insert i u hi ih =>
    intro h z
    generalize hn : z + 1 - h.degree = n
    induction n generalizing h with
    | zero =>
      rw [coneHF_of_lt (by omega), card_eq_zero, filter_eq_empty_iff]
      intro a ha hca
      have := hca.degree_le
      rw [POLY.Finsupp.mem_univ_finsuppAntidiag] at ha
      omega
    | succ n ihn =>
      have hsplit : {a ∈ (univ : Finset σ).finsuppAntidiag z | InCone h (insert i u) a} =
          {a ∈ (univ : Finset σ).finsuppAntidiag z | InCone h u a} ∪
            {a ∈ (univ : Finset σ).finsuppAntidiag z | InCone (h + single i 1) (insert i u) a} := by
        rw [← filter_or]
        refine filter_congr fun a _ ↦ ?_
        rw [inCone_iff_or (mem_insert_self i u), erase_insert hi]
      have hdisj : Disjoint {a ∈ (univ : Finset σ).finsuppAntidiag z | InCone h u a}
          {a ∈ (univ : Finset σ).finsuppAntidiag z | InCone (h + single i 1) (insert i u) a} := by
        refine disjoint_filter.2 fun a _ ha ↦ ?_
        rw [← erase_insert hi] at ha
        exact not_inCone_of_inCone_erase ha
      have hdeg : (h + single i 1).degree = h.degree + 1 := by
        rw [map_add, Finsupp.degree_single]
      rw [hsplit, card_union_of_disjoint hdisj, ih h z, ihn (h + single i 1) (by omega), hdeg,
        card_insert_of_notMem hi, coneHF_succ h.degree (#u) z]

/-- The cone `x^h F[x_i : i ∈ v]` avoids `U`. -/
def Avoids (U : Set (σ →₀ ℕ)) (h : σ →₀ ℕ) (v : Finset σ) : Prop := ∀ a, InCone h v a → a ∉ U

variable {U : Set (σ →₀ ℕ)}

/-- If a cone avoids an upward closed set, so does the cone with the same variables at a lower
vertex. -/
theorem Avoids.of_le (hU : ∀ a ∈ U, ∀ b, a ≤ b → b ∈ U) {h h' : σ →₀ ℕ} {v : Finset σ}
    (hav : Avoids U h' v) (hh : h ≤ h') : Avoids U h v := by
  intro a ha haU
  refine hav (a + (h' - h)) ⟨?_, fun i hi ↦ ?_⟩ (hU a haU _ le_self_add)
  · rw [Finsupp.le_def]
    intro i
    have := Finsupp.le_def.1 ha.1 i
    have := Finsupp.le_def.1 hh i
    simp only [Finsupp.add_apply, Finsupp.tsub_apply]
    omega
  · have := Finsupp.le_def.1 hh i
    simp only [Finsupp.add_apply, Finsupp.tsub_apply, ha.2 i hi]
    omega

/-- The monomial ideal of the colon `{c | h + c ∈ U}`, over `ℚ`; it measures the recursion. -/
noncomputable def colonIdeal (U : Set (σ →₀ ℕ)) (h : σ →₀ ℕ) : Ideal (MvPolynomial σ ℚ) :=
  Ideal.span ((fun c ↦ MvPolynomial.monomial c (1 : ℚ)) '' {c | h + c ∈ U})

theorem monomial_mem_colonIdeal (hU : ∀ a ∈ U, ∀ b, a ≤ b → b ∈ U) {h c : σ →₀ ℕ} :
    MvPolynomial.monomial c (1 : ℚ) ∈ colonIdeal U h ↔ h + c ∈ U := by
  rw [colonIdeal, MvPolynomial.mem_ideal_span_monomial_image, MvPolynomial.support_monomial,
    ite_eq_right one_ne_zero]
  simp only [mem_singleton, forall_eq, Set.mem_ofPred_eq]
  exact ⟨fun ⟨s, hs, hsc⟩ ↦ hU _ hs _ (add_le_add le_rfl hsc), fun hc ↦ ⟨c, hc, le_rfl⟩⟩

/-- Moving the vertex of a cone strictly enlarges the colon, unless the move does not change the
colon at all. -/
theorem colonIdeal_lt (hU : ∀ a ∈ U, ∀ b, a ≤ b → b ∈ U) {h : σ →₀ ℕ} {i : σ}
    (hc : ∃ c, h + single i 1 + c ∈ U ∧ h + c ∉ U) :
    colonIdeal U h < colonIdeal U (h + single i 1) := by
  refine lt_of_le_of_ne (Ideal.span_mono ?_) fun heq ↦ ?_
  · rintro _ ⟨c, hc, rfl⟩
    refine ⟨c, ?_, rfl⟩
    simp only [Set.mem_ofPred_eq] at hc ⊢
    exact hU _ hc _ (by rw [add_right_comm]; exact le_self_add)
  · obtain ⟨c, hc1, hc2⟩ := hc
    rw [← monomial_mem_colonIdeal hU, heq, monomial_mem_colonIdeal hU] at hc2
    exact hc2 hc1

/-- If moving the vertex along `x_i` does not change the colon, a cone avoiding `U` stays
avoiding after adjoining the variable `x_i`. -/
theorem Avoids.insert_of_colon {h : σ →₀ ℕ} {s : Finset σ} {i : σ} (hav : Avoids U h s)
    (hcol : ∀ c, h + single i 1 + c ∈ U → h + c ∈ U) : Avoids U h (insert i s) := by
  have key : ∀ n a, a i = h i + n → InCone h (insert i s) a → a ∉ U := by
    intro n
    induction n with
    | zero =>
      intro a hai ha
      refine hav a ⟨ha.1, fun j hj ↦ ?_⟩
      by_cases hji : j = i
      · rw [hji, hai, add_zero]
      · exact ha.2 j fun h' ↦ hj ((mem_insert.1 h').resolve_left hji)
    | succ n ih =>
      intro a hai ha haU
      have hle := Finsupp.le_def.1 ha.1
      set a' := a - single i 1
      have ha'h : h ≤ a' := Finsupp.le_def.2 fun j ↦ by
        have := hle j
        by_cases hji : j = i
        · subst hji
          simp only [a', Finsupp.tsub_apply, single_eq_same]
          omega
        · simp [a', Ne.symm hji, this]
      have hsum : h + single i 1 + (a' - h) = a := by
        ext j
        have := hle j
        have := Finsupp.le_def.1 ha'h j
        by_cases hji : j = i
        · subst hji
          simp only [a', Finsupp.add_apply, Finsupp.tsub_apply, single_eq_same] at this ⊢
          omega
        · simp only [a', Finsupp.add_apply, Finsupp.tsub_apply, single_apply, Ne.symm hji,
            ↓reduceIte] at this ⊢
          omega
      have ha'U : a' ∈ U := by
        have := hcol (a' - h) (hsum ▸ haU)
        rwa [add_tsub_cancel_of_le ha'h] at this
      refine ih a' (by simp [a', hai]) ⟨ha'h, fun j hj ↦ ?_⟩ ha'U
      have hji : j ≠ i := fun h' ↦ hj (h' ▸ mem_insert_self i s)
      simp [a', Ne.symm hji, ha.2 j hj]
  intro a ha
  exact key (a i - h i) a (by have := Finsupp.le_def.1 ha.1 i; omega) ha

/-- The invariant of Dubé's algorithm SPLIT for the cone `x^h F[x_i : i ∈ u]`: a `deg h`-standard
family `Q` of cones decomposing the exponents of the cone outside `U`, each cone of the
dimension of a subcone avoiding `U`, with a cone of degree `deg h` dominating the dimensions of all
such subcones, and with the minimal exponents of `U` in the cone controlled by the degrees. -/
private def SplitSpec [Fintype σ] (U : Set (σ →₀ ℕ)) (h : σ →₀ ℕ) (u : Finset σ) : Prop :=
  ∃ Q : Multiset (ℕ × ℕ),
    (∀ z, #{a ∈ (univ : Finset σ).finsuppAntidiag z | InCone h u a ∧ a ∉ U} = hilbertFn Q z) ∧
    IsStandard h.degree Q ∧ (∀ C ∈ Q, ∃ v ⊆ u, v.card = C.2 ∧ Avoids U h v) ∧
    (h ∉ U → ∀ v ⊆ u, Avoids U h v → ∃ C ∈ Q, C.1 = h.degree ∧ v.card ≤ C.2) ∧
    (∀ f ∈ U, (∀ g ∈ U, g ≤ f → g = f) → InCone h u f → f ≠ h → ∃ C ∈ Q, f.degree ≤ C.1 + 1)

private theorem splitSpec_of_mem [Fintype σ] (hU : ∀ a ∈ U, ∀ b, a ≤ b → b ∈ U)
    {h : σ →₀ ℕ} {u : Finset σ} (hh : h ∈ U) : SplitSpec U h u := by
  refine ⟨0, fun z ↦ ?_, isStandard_zero _, by simp, fun h' ↦ absurd hh h',
    fun f _ hmin hfc hfh ↦ absurd (hmin h hh hfc.1).symm hfh⟩
  rw [hilbertFn_zero, card_eq_zero, filter_eq_empty_iff]
  exact fun a _ ha ↦ ha.2 (hU h hh a ha.1.1)

private theorem splitSpec_of_avoids [Fintype σ] {h : σ →₀ ℕ} {u : Finset σ}
    (hav : Avoids U h u) : SplitSpec U h u := by
  refine ⟨{(h.degree, u.card)}, fun z ↦ ?_, ?_, ?_, ?_, fun f hf _ hfc _ ↦ absurd hf (hav f hfc)⟩
  · rw [hilbertFn_singleton, ← card_inCone u h z]
    congr 1
    exact filter_congr fun a _ ↦ ⟨fun h' ↦ h'.1, fun h' ↦ ⟨h', hav a h'⟩⟩
  · intro C hC _
    rw [Multiset.mem_singleton] at hC
    subst hC
    exact ⟨le_rfl, fun a h1 h2 ↦ ⟨_, Multiset.mem_singleton_self _, by simp only at h2 ⊢; omega,
      le_rfl⟩⟩
  · intro C hC
    rw [Multiset.mem_singleton] at hC
    subst hC
    exact ⟨u, subset_rfl, rfl, hav⟩
  · intro _ v hv _
    exact ⟨_, Multiset.mem_singleton_self _, rfl, card_le_card hv⟩

/-- The recursive step of SPLIT. -/
private theorem splitSpec_of_split [Fintype σ] (hU : ∀ a ∈ U, ∀ b, a ≤ b → b ∈ U)
    {h : σ →₀ ℕ} {u s : Finset σ} {i : σ} (hh : h ∉ U) (hs : s ⊆ u.erase i) (has : Avoids U h s)
    (hmax : ∀ v ⊆ u, Avoids U h v → v.card ≤ s.card) (hi : i ∈ u)
    (h1 : SplitSpec U h (u.erase i)) (h2 : SplitSpec U (h + single i 1) u) : SplitSpec U h u := by
  obtain ⟨Q₁, hf₁, hs₁, hd₁, hm₁, hg₁⟩ := h1
  obtain ⟨Q₂, hf₂, hs₂, hd₂, -, hg₂⟩ := h2
  obtain ⟨C₀, hC₀, hC₀d, hC₀s⟩ := hm₁ hh s hs has
  have hdeg : (h + single i 1).degree = h.degree + 1 := by rw [map_add, Finsupp.degree_single]
  have hd₂' : ∀ C ∈ Q₂, C.2 ≤ s.card := fun C hC ↦ by
    obtain ⟨v, hv, hvC, hav⟩ := hd₂ C hC
    exact hvC ▸ hmax v hv (hav.of_le hU le_self_add)
  have hl : ∀ {C}, C ∈ Q₁ → C ∈ Q₁ + Q₂ := fun hC ↦ Multiset.mem_add.2 (Or.inl hC)
  have hr : ∀ {C}, C ∈ Q₂ → C ∈ Q₁ + Q₂ := fun hC ↦ Multiset.mem_add.2 (Or.inr hC)
  refine ⟨Q₁ + Q₂, fun z ↦ ?_, ?_, ?_, fun _ v hv hav ↦
    ⟨C₀, hl hC₀, hC₀d, (hmax v hv hav).trans hC₀s⟩, ?_⟩
  · have hdisj : Disjoint {a ∈ (univ : Finset σ).finsuppAntidiag z | InCone h (u.erase i) a ∧ a ∉ U}
        {a ∈ (univ : Finset σ).finsuppAntidiag z | InCone (h + single i 1) u a ∧ a ∉ U} :=
      disjoint_filter.2 fun a _ ha hb ↦ not_inCone_of_inCone_erase ha.1 hb.1
    rw [hilbertFn_add, ← hf₁ z, ← hf₂ z, ← card_union_of_disjoint hdisj, ← filter_or]
    congr 1
    refine filter_congr fun a _ ↦ ?_
    rw [inCone_iff_or hi]
    tauto
  · intro C hC hpos
    rcases Multiset.mem_add.1 hC with hC | hC
    · obtain ⟨hq, hw⟩ := hs₁ C hC hpos
      refine ⟨hq, fun a ha haC ↦ ?_⟩
      obtain ⟨W, hW, hWa, hWC⟩ := hw a ha haC
      exact ⟨W, hl hW, hWa, hWC⟩
    · obtain ⟨hq, hw⟩ := hs₂ C hC hpos
      rw [hdeg] at hq hw
      refine ⟨by omega, fun a ha haC ↦ ?_⟩
      rcases eq_or_lt_of_le ha with rfl | hlt
      · exact ⟨C₀, hl hC₀, hC₀d, (hd₂' C hC).trans hC₀s⟩
      · obtain ⟨W, hW, hWa, hWC⟩ := hw a hlt haC
        exact ⟨W, hr hW, hWa, hWC⟩
  · intro C hC
    rcases Multiset.mem_add.1 hC with hC | hC
    · obtain ⟨v, hv, hvC, hav⟩ := hd₁ C hC
      exact ⟨v, hv.trans (erase_subset i u), hvC, hav⟩
    · obtain ⟨v, hv, hvC, hav⟩ := hd₂ C hC
      exact ⟨v, hv, hvC, hav.of_le hU le_self_add⟩
  · intro f hf hmin hfc hfh
    rcases (inCone_iff_or hi).1 hfc with hfc | hfc
    · obtain ⟨C, hC, hle⟩ := hg₁ f hf hmin hfc hfh
      exact ⟨C, hl hC, hle⟩
    · by_cases hfe : f = h + single i 1
      · exact ⟨C₀, hl hC₀, by rw [hfe, hdeg, hC₀d]⟩
      · obtain ⟨C, hC, hle⟩ := hg₂ f hf hmin hfc hfe
        exact ⟨C, hr hC, hle⟩

/-- **Dubé's algorithm SPLIT** (Dubé, Lemmas 4.3–4.10; Liang, Lemmas 18 and 19), as an
existence statement proved by well-founded recursion on the colon of the vertex and the number of
variables. -/
private theorem splitSpec [Fintype σ] (hU : ∀ a ∈ U, ∀ b, a ≤ b → b ∈ U) :
    ∀ p : (σ →₀ ℕ) × Finset σ, SplitSpec U p.1 p.2 := by
  have wf := InvImage.wf (fun p : (σ →₀ ℕ) × Finset σ ↦ (colonIdeal U p.1, p.2.card))
    (WellFounded.prod_lex (wellFounded_gt (α := Ideal (MvPolynomial σ ℚ))) wellFounded_lt)
  intro p
  refine wf.induction (C := fun p ↦ SplitSpec U p.1 p.2) p ?_
  rintro ⟨h, u⟩ ih
  by_cases hh : h ∈ U
  · exact splitSpec_of_mem hU hh
  by_cases hav : Avoids U h u
  · exact splitSpec_of_avoids hav
  obtain ⟨s, hsmem, hsmax⟩ := (u.powerset.filter (Avoids U h)).exists_max_image card
    ⟨∅, mem_filter.2 ⟨empty_mem_powerset u, fun a ha ↦ by rw [inCone_empty.1 ha]; exact hh⟩⟩
  obtain ⟨hsu, has⟩ := mem_filter.1 hsmem
  rw [mem_powerset] at hsu
  have hmax : ∀ v ⊆ u, Avoids U h v → v.card ≤ s.card := fun v hv hav' ↦
    hsmax v (mem_filter.2 ⟨mem_powerset.2 hv, hav'⟩)
  obtain ⟨i, hiu, his⟩ : ∃ i ∈ u, i ∉ s := by
    by_contra hcon
    push Not at hcon
    exact hav (subset_antisymm hsu hcon ▸ has)
  have hlt : colonIdeal U h < colonIdeal U (h + single i 1) := by
    refine colonIdeal_lt hU ?_
    by_contra hcon
    push Not at hcon
    have := hmax (insert i s) (insert_subset hiu hsu) (has.insert_of_colon hcon)
    rw [card_insert_of_notMem his] at this
    omega
  refine splitSpec_of_split hU hh
    (fun j hj ↦ mem_erase.2 ⟨fun h' ↦ his (by rw [← h']; exact hj), hsu hj⟩) has
    hmax hiu (ih (h, u.erase i) ?_) (ih (h + single i 1, u) ?_)
  · exact Prod.Lex.right _ (card_erase_lt_of_mem hiu)
  · exact Prod.Lex.left _ _ hlt

/-- **Standard cone decomposition of the standard monomials** (Dubé, Lemma 4.8 and
Theorem 4.11; Liang, Theorem 20). Let `U ⊆ ℕ^σ` be upward closed. There is a `0`-standard family
of cones whose Hilbert function counts the exponents of each degree outside `U`, such that every
minimal nonzero member of `U` has degree at most one more than the degree of one of its cones. -/
theorem exists_isStandard_hilbertFn_eq [Fintype σ] (hU : ∀ a ∈ U, ∀ b, a ≤ b → b ∈ U) :
    ∃ Q : Multiset (ℕ × ℕ), IsStandard 0 Q ∧
      (∀ z, #{a ∈ (univ : Finset σ).finsuppAntidiag z | a ∉ U} = hilbertFn Q z) ∧
      ∀ f ∈ U, (∀ g ∈ U, g ≤ f → g = f) → f ≠ 0 → ∃ C ∈ Q, f.degree ≤ C.1 + 1 := by
  obtain ⟨Q, hf, hs, -, -, hg⟩ := splitSpec hU (0, univ)
  refine ⟨Q, by simpa using hs, fun z ↦ ?_, fun f hf' hmin hf0 ↦
    hg f hf' hmin (inCone_zero_univ f) hf0⟩
  rw [← hf z]
  congr 1
  exact filter_congr fun a _ ↦ ⟨fun h ↦ ⟨inCone_zero_univ a, h⟩, fun h ↦ h.2⟩

end Cone

end POLY
