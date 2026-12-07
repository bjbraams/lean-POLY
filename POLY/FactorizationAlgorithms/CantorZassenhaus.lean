/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import Mathlib.FieldTheory.Finite.Basic
public import Mathlib.RingTheory.Polynomial.Basic
public import Mathlib.RingTheory.Polynomial.UniqueFactorization
import POLY.FactorizationAlgorithms.Basic
public import POLY.FactorizationAlgorithms.ChineseRemainder

/-!
# Equal-degree splitting (Cantor–Zassenhaus)

Let `q` be odd and `f = f₁ ⋯ f_r ∈ 𝔽_q[x]` a product of `r ≥ 2` distinct monic irreducible
polynomials of the same degree `d`. For `a` coprime to `f` and `e = (q^d - 1)/2`, each
`εᵢ ≡ a^e (mod fᵢ)` is `±1`, and `gcd(a^e - 1, f)` is the product of the `fᵢ` with `εᵢ = 1`.
As `a` runs over the residue classes modulo `f` that are coprime to `f`, the sign vector
`(ε₁, …, ε_r)` is equidistributed over `{±1}^r`. This file states these facts (synopsis
item 10.4); gcds are the normalized (monic) gcds of `K[X]`.

Residue classes modulo `f` are represented by the polynomials of degree less than `n = deg f`,
the finite set `POLY.Polynomial.residues K n`. A sign vector is recorded by the set `S` of
irreducible factors with `εᵢ = 1`.

The expected running times of the source (`O~(n² log q)` operations, and `O~(n² + n log q)` with
the iterated Frobenius algorithm of von zur Gathen and Shoup) concern a probabilistic cost model
that is not formalized here.

## Main definitions

* `POLY.Polynomial.residues K n`: the finite set of polynomials of degree less than `n`.

## Main results

* `POLY.Polynomial.xor_dvd_pow_sub_one_dvd_pow_add_one`: each `εᵢ` is exactly one of `1`, `-1`.
* `POLY.Polynomial.gcd_pow_sub_one_eq_prod`: `gcd(a^e - 1, f) = ∏_{εᵢ = 1} fᵢ`.
* `POLY.Polynomial.natCard_pow_half_eq_one`: in a finite field of odd order `Q`, exactly
  `(Q-1)/2` nonzero elements satisfy `y^{(Q-1)/2} = 1`.
* `POLY.Polynomial.card_residues_filter_crtAlgHom`: counting residues through the Chinese
  remainder isomorphism.
* `POLY.Polynomial.card_residues_filter_isCoprime`: the number of residue classes coprime to
  `f` is `∏ᵢ (q^{deg fᵢ} - 1)`.
* `POLY.Polynomial.card_residues_filter_signs_mul_two_pow`: each sign vector occurs for the
  same number of residue classes coprime to `f`.
* `POLY.Polynomial.card_residues_filter_proper_mul_two_pow`: the gcd is a proper factor of `f`
  for exactly a proportion `1 - 2^{1-r}` of these classes.

## References

* J. von zur Gathen and J. Gerhard, *Modern Computer Algebra*, Lemma 14.7, p. 384, and the
  computation of the failure probability on p. 385.
-/

public section

open Polynomial UniqueFactorizationMonoid

namespace POLY

namespace Polynomial

variable (K : Type*) [Field K] [Fintype K]

/-- Over a finite field there are finitely many polynomials of degree less than `n`. -/
theorem finite_degreeLT (n : ℕ) : (degreeLT K n : Set K[X]).Finite := by
  have : Finite (degreeLT K n) := Finite.of_equiv _ (degreeLTEquiv K n).toEquiv.symm
  exact Set.toFinite _

/-- The finite set of polynomials of degree less than `n` over the finite field `K`, a set of
representatives of the residue classes modulo any polynomial of degree `n`. -/
noncomputable def residues (n : ℕ) : Finset K[X] :=
  (finite_degreeLT K n).toFinset

variable {K}

/-- A polynomial lies in `residues K n` if and only if its degree is less than `n`. -/
theorem mem_residues {n : ℕ} {a : K[X]} : a ∈ residues K n ↔ a.degree < n := by
  rw [residues, Set.Finite.mem_toFinset, SetLike.mem_coe, mem_degreeLT]

/-- **The signs are `±1`**: let `q` be odd, `g ∈ 𝔽_q[x]` irreducible of degree `d` and `a` not
divisible by `g`. Then `g` divides exactly one of `a^{(q^d - 1)/2} - 1` and
`a^{(q^d - 1)/2} + 1`. (The source states this for the irreducible factors `g`, all of degree
`d`, of a monic squarefree `f` and `a` coprime to `f`.) See von zur Gathen–Gerhard,
*Modern Computer Algebra*, Lemma 14.7, p. 384. -/
theorem xor_dvd_pow_sub_one_dvd_pow_add_one (hq : Odd (Fintype.card K)) {g a : K[X]}
    (hg : Irreducible g) (ha : ¬ g ∣ a) :
    Xor (g ∣ a ^ ((Fintype.card K ^ g.natDegree - 1) / 2) - 1)
      (g ∣ a ^ ((Fintype.card K ^ g.natDegree - 1) / 2) + 1) := by
  obtain ⟨m, hm⟩ : Odd (Fintype.card K ^ g.natDegree) := hq.pow
  have hexp : (Fintype.card K ^ g.natDegree - 1) / 2 = m := by omega
  have h1 := dvd_pow_card_pow_natDegree_sub_one_sub_one hg ha
  have hfac : a ^ (Fintype.card K ^ g.natDegree - 1) - 1 = (a ^ m - 1) * (a ^ m + 1) := by
    rw [hm, Nat.add_sub_cancel, pow_mul]
    ring
  rw [hexp]
  rw [hfac] at h1
  have h2ne : (2 : K) ≠ 0 := by
    intro h2
    have hd : ringChar K ∣ 2 := by
      have := (ringChar.spec K 2).mp (by exact_mod_cast h2)
      exact this
    have hr : ringChar K = 2 := by
      rcases (Nat.dvd_prime Nat.prime_two).mp hd with h | h
      · exact absurd h (CharP.ringChar_ne_one)
      · exact h
    have := FiniteField.even_card_of_char_two hr
    rcases hq with ⟨t, ht⟩
    omega
  have h2 : ¬ (g ∣ a ^ m - 1 ∧ g ∣ a ^ m + 1) := by
    rintro ⟨h3, h4⟩
    have h5 : g ∣ C (2 : K) := by
      have := dvd_sub h4 h3
      have e : a ^ m + 1 - (a ^ m - 1) = C (2 : K) := by
        rw [show (C (2 : K) : K[X]) = 2 from rfl]
        ring
      rwa [e] at this
    exact hg.not_isUnit (isUnit_of_dvd_unit h5 (isUnit_C.mpr (IsUnit.mk0 2 h2ne)))
  rcases hg.prime.dvd_or_dvd h1 with h | h
  · exact Or.inl ⟨h, fun h' ↦ h2 ⟨h, h'⟩⟩
  · exact Or.inr ⟨h, fun h' ↦ h2 ⟨h', h⟩⟩

variable [DecidableEq K]

open scoped Classical in
/-- **The splitting gcd**: for squarefree `f`, `gcd(a^{(q^d-1)/2} - 1, f)` is the product of the
irreducible factors `g` of `f` with `a^{(q^d-1)/2} ≡ 1 (mod g)`. (The source states this for
monic `f` with all irreducible factors of degree `d` and `a` coprime to `f`; only squarefreeness
is needed.) See von zur Gathen–Gerhard,
*Modern Computer Algebra*, Lemma 14.7, p. 384. -/
theorem gcd_pow_sub_one_eq_prod {f : K[X]} (hsq : Squarefree f) (a : K[X]) (d : ℕ) :
    gcd (a ^ ((Fintype.card K ^ d - 1) / 2) - 1) f =
      ((normalizedFactors f).filter (· ∣ a ^ ((Fintype.card K ^ d - 1) / 2) - 1)).prod :=
  gcd_eq_prod_filter_normalizedFactors hsq _

/-- In a finite field `L` of odd order `Q`, exactly `(Q - 1)/2` elements satisfy
`y^{(Q-1)/2} = 1` and exactly `(Q - 1)/2` nonzero elements do not. -/
theorem natCard_pow_half_eq_one {L : Type*} [Field L] [Finite L] (hQ : Odd (Nat.card L)) :
    Nat.card {y : L // y ≠ 0 ∧ y ^ ((Nat.card L - 1) / 2) = 1} = (Nat.card L - 1) / 2 ∧
      Nat.card {y : L // y ≠ 0 ∧ y ^ ((Nat.card L - 1) / 2) ≠ 1} = (Nat.card L - 1) / 2 := by
  classical
  let _ := Fintype.ofFinite L
  set e := (Nat.card L - 1) / 2
  have hQ1 : 1 < Nat.card L := Finite.one_lt_card
  have he : Nat.card L - 1 = 2 * e := by
    obtain ⟨m, hm⟩ := hQ
    omega
  have he0 : 0 < e := by
    obtain ⟨m, hm⟩ := hQ
    omega
  have hchar : (-1 : L) ≠ 1 := by
    rw [Ne, neg_one_eq_one_iff, FiniteField.even_card_iff_char_two, Fintype.card_eq_nat_card]
    obtain ⟨m, hm⟩ := hQ
    omega
  have hsq : ∀ y : L, y ≠ 0 → y ^ e = 1 ∨ y ^ e = -1 := fun y hy ↦ by
    have := FiniteField.pow_card_sub_one_eq_one y hy
    rw [Fintype.card_eq_nat_card, he, pow_mul', sq] at this
    exact mul_self_eq_one_iff.mp this
  -- counts
  set A := Finset.univ.filter fun y : L ↦ y ≠ 0 ∧ y ^ e = 1
  set B := Finset.univ.filter fun y : L ↦ y ≠ 0 ∧ y ^ e ≠ 1
  have hA : A.card ≤ e := by
    refine (Finset.card_le_card fun y hy ↦ ?_).trans
      ((Multiset.toFinset_card_le _).trans (card_nthRoots e (1 : L)))
    rw [Multiset.mem_toFinset, mem_nthRoots he0]
    exact (Finset.mem_filter.mp hy).2.2
  have hB : B.card ≤ e := by
    refine (Finset.card_le_card fun y hy ↦ ?_).trans
      ((Multiset.toFinset_card_le _).trans (card_nthRoots e (-1 : L)))
    rw [Multiset.mem_toFinset, mem_nthRoots he0]
    obtain ⟨-, hy0, hy1⟩ := Finset.mem_filter.mp hy
    exact (hsq y hy0).resolve_left hy1
  have hAB : A.card + B.card = Nat.card L - 1 := by
    rw [← Finset.card_union_of_disjoint (Finset.disjoint_filter.mpr fun y _ h₁ h₂ ↦ h₂.2 h₁.2)]
    have : A ∪ B = Finset.univ.filter fun y : L ↦ y ≠ 0 := by
      ext y
      simp only [A, B, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
      tauto
    rw [this, Finset.filter_ne' Finset.univ 0, Finset.card_erase_of_mem (Finset.mem_univ _),
      Finset.card_univ, Fintype.card_eq_nat_card]
  refine ⟨?_, ?_⟩
  · rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
    convert (by omega : A.card = e)
  · rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
    convert (by omega : B.card = e)

omit [Fintype K] in
/-- For `f ≠ 0`, `a` is coprime to `f` if and only if no irreducible factor of `f` divides `a`. -/
theorem isCoprime_iff_forall_not_dvd {f : K[X]} (hf : f ≠ 0) (a : K[X]) :
    IsCoprime a f ↔ ∀ g ∈ normalizedFactors f, ¬ g ∣ a := by
  refine ⟨fun h g hg hga ↦ (irreducible_of_normalized_factor g hg).not_isUnit
    (h.isUnit_of_dvd' hga (dvd_of_mem_normalizedFactors hg)), fun h ↦ ?_⟩
  refine isCoprime_of_irreducible_dvd (fun h0 ↦ hf h0.2) fun z hz hza hzf ↦ ?_
  obtain ⟨g, hg, hzg⟩ := exists_mem_normalizedFactors_of_dvd hf hz hzf
  exact h g hg (hzg.symm.dvd.trans hza)

/-- Counting residues through the Chinese remainder isomorphism: for monic squarefree `f`, the
number of residues `a` of degree `< deg f` whose image in `∏ᵢ K[x]/(fᵢ)` satisfies `P` is the
number of elements of `∏ᵢ K[x]/(fᵢ)` satisfying `P`. -/
theorem card_residues_filter_crtAlgHom {f : K[X]} (hf : f.Monic) (hsq : Squarefree f)
    (P : ((g : (normalizedFactors f).toFinset) → AdjoinRoot (g : K[X])) → Prop)
    [DecidablePred P] :
    {a ∈ residues K f.natDegree | P (crtAlgHom f (AdjoinRoot.mk f a))}.card =
      Nat.card {x // P x} := by
  have key : ∀ y, (crtAlgEquiv hf hsq).symm (crtAlgHom f y) = y := fun y ↦ by
    rw [← coe_crtAlgEquiv hf hsq]
    exact AlgEquiv.symm_apply_apply _ _
  have key' : ∀ x, crtAlgHom f ((crtAlgEquiv hf hsq).symm x) = x := fun x ↦ by
    rw [← coe_crtAlgEquiv hf hsq]
    exact AlgEquiv.apply_symm_apply _ _
  rw [← Fintype.card_coe, ← Nat.card_eq_fintype_card]
  refine Nat.card_congr
    { toFun := fun a ↦ ⟨crtAlgHom f (AdjoinRoot.mk f a), (Finset.mem_filter.mp a.2).2⟩
      invFun := fun x ↦ ⟨AdjoinRoot.modByMonicHom hf ((crtAlgEquiv hf hsq).symm x), ?_⟩
      left_inv := fun a ↦ ?_
      right_inv := fun x ↦ ?_ }
  · rw [Finset.mem_filter, mem_residues, AdjoinRoot.mk_leftInverse hf, key']
    refine ⟨?_, x.2⟩
    obtain ⟨y, hy⟩ := AdjoinRoot.mk_surjective ((crtAlgEquiv hf hsq).symm x)
    rw [← hy, AdjoinRoot.modByMonicHom_mk, ← degree_eq_natDegree hf.ne_zero]
    exact degree_modByMonic_lt _ hf
  · refine Subtype.ext ?_
    simp only
    rw [key, AdjoinRoot.modByMonicHom_mk, (modByMonic_eq_self_iff hf).mpr]
    rw [degree_eq_natDegree hf.ne_zero]
    exact mem_residues.mp (Finset.mem_filter.mp a.2).1
  · refine Subtype.ext ?_
    simp only
    rw [AdjoinRoot.mk_leftInverse hf, key']

omit [Fintype K] in
/-- For `f ≠ 0`, `a` is coprime to `f` if and only if every Chinese remainder component of
`a mod f` is nonzero. -/
theorem isCoprime_iff_forall_crtAlgHom_ne_zero {f : K[X]} (hf : f ≠ 0) (a : K[X]) :
    IsCoprime a f ↔ ∀ g, crtAlgHom f (AdjoinRoot.mk f a) g ≠ 0 := by
  rw [isCoprime_iff_forall_not_dvd hf]
  refine ⟨fun h γ ↦ ?_, fun h g hg ↦ ?_⟩
  · rw [crtAlgHom_mk, Ne, AdjoinRoot.mk_eq_zero]
    exact h γ (Multiset.mem_toFinset.mp γ.2)
  · have := h ⟨g, Multiset.mem_toFinset.mpr hg⟩
    rwa [crtAlgHom_mk, Ne, AdjoinRoot.mk_eq_zero] at this

/-- In a finite field `L`, `#{y ≠ 0} = |L| - 1`. -/
theorem natCard_ne_zero_eq {L : Type*} [Field L] [Finite L] :
    Nat.card {y : L // y ≠ 0} = Nat.card L - 1 := by
  classical
  let _ := Fintype.ofFinite L
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype, Finset.filter_ne' Finset.univ 0,
    Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_eq_nat_card]

open scoped Classical in
/-- **The number of coprime residues**: for monic squarefree `f ∈ 𝔽_q[x]` the number of residues
`a` modulo `f` that are coprime to `f` is `∏_g (q^{deg g} - 1)`, the product over the irreducible
factors `g` of `f`. For `f = 1` both sides are `1`. -/
theorem card_residues_filter_isCoprime {f : K[X]} (hm : f.Monic) (hsq : Squarefree f) :
    {a ∈ residues K f.natDegree | IsCoprime a f}.card =
      ((normalizedFactors f).map fun g ↦ Fintype.card K ^ g.natDegree - 1).prod := by
  set G := (normalizedFactors f).toFinset
  have hirr : ∀ γ : G, Irreducible (γ : K[X]) := fun γ ↦
    irreducible_of_normalized_factor _ (Multiset.mem_toFinset.mp γ.2)
  have hfact : ∀ γ : G, Fact (Irreducible (γ : K[X])) := fun γ ↦ ⟨hirr γ⟩
  have hfin : ∀ γ : G, Finite (AdjoinRoot (γ : K[X])) := fun γ ↦
    have := finite_adjoinRoot_of_mem γ
    Module.finite_of_finite K
  rw [Finset.filter_congr fun a _ ↦ isCoprime_iff_forall_crtAlgHom_ne_zero hm.ne_zero a,
    card_residues_filter_crtAlgHom hm hsq (fun x : (γ : G) → AdjoinRoot (γ : K[X]) ↦
      ∀ γ, x γ ≠ 0),
    Nat.card_congr (Equiv.subtypePiEquivPi (β := fun γ : G ↦ AdjoinRoot (γ : K[X]))
      (p := fun _ y ↦ y ≠ 0)), Nat.card_pi,
    Finset.prod_congr rfl fun γ _ ↦ by rw [natCard_ne_zero_eq, natCard_adjoinRoot (hirr γ).ne_zero],
    Finset.prod_coe_sort G fun g ↦ Fintype.card K ^ g.natDegree - 1,
    Finset.prod_eq_multiset_prod, Multiset.toFinset_val,
    ((squarefree_iff_nodup_normalizedFactors hsq.ne_zero).mp hsq).dedup]

open scoped Classical in
/-- **Equidistribution of the signs**: let `q` be odd and `f` monic squarefree of degree `n`
with `r` irreducible factors, all of degree `d`. For every finite set `S` of polynomials (only
the irreducible factors of `f` in `S` matter), the residues `a` modulo `f` coprime to `f` with
`a^{(q^d-1)/2} ≡ 1` exactly modulo the factors in `S` make up the fraction `2^{-r}` of all
residues coprime to `f`. See von zur Gathen–Gerhard, *Modern Computer Algebra*, Lemma 14.7,
p. 384, and p. 385. -/
theorem card_residues_filter_signs_mul_two_pow (hq : Odd (Fintype.card K)) {f : K[X]} {d : ℕ}
    (hm : f.Monic) (hsq : Squarefree f) (hdeg : ∀ g ∈ normalizedFactors f, g.natDegree = d)
    (S : Finset K[X]) :
    {a ∈ residues K f.natDegree | IsCoprime a f ∧ ∀ g ∈ (normalizedFactors f).toFinset,
        (g ∈ S ↔ g ∣ a ^ ((Fintype.card K ^ d - 1) / 2) - 1)}.card *
        2 ^ (normalizedFactors f).card =
      {a ∈ residues K f.natDegree | IsCoprime a f}.card := by
  set G := (normalizedFactors f).toFinset
  set e := (Fintype.card K ^ d - 1) / 2
  have hmem : ∀ γ : G, (γ : K[X]) ∈ normalizedFactors f := fun γ ↦ Multiset.mem_toFinset.mp γ.2
  have hfact : ∀ γ : G, Fact (Irreducible (γ : K[X])) := fun γ ↦
    ⟨irreducible_of_normalized_factor _ (hmem γ)⟩
  have hfin : ∀ γ : G, Finite (AdjoinRoot (γ : K[X])) := fun γ ↦
    have := finite_adjoinRoot_of_mem γ
    Module.finite_of_finite K
  have hcard : ∀ γ : G, Nat.card (AdjoinRoot (γ : K[X])) = Fintype.card K ^ d := fun γ ↦ by
    rw [natCard_adjoinRoot (irreducible_of_normalized_factor _ (hmem γ)).ne_zero, hdeg _ (hmem γ)]
  have hodd : Odd (Fintype.card K ^ d) := hq.pow
  have hcop : ∀ a, IsCoprime a f ↔ ∀ γ : G, crtAlgHom f (AdjoinRoot.mk f a) γ ≠ 0 :=
    isCoprime_iff_forall_crtAlgHom_ne_zero hm.ne_zero
  have hdvd : ∀ a (γ : G), (γ : K[X]) ∣ a ^ e - 1 ↔
      crtAlgHom f (AdjoinRoot.mk f a) γ ^ e = 1 := fun a γ ↦ by
    rw [crtAlgHom_mk, ← map_pow, ← sub_eq_zero, ← map_one (AdjoinRoot.mk _), ← map_sub,
      AdjoinRoot.mk_eq_zero]
  have hL : {a ∈ residues K f.natDegree | IsCoprime a f ∧ ∀ g ∈ G, (g ∈ S ↔ g ∣ a ^ e - 1)} =
      {a ∈ residues K f.natDegree | (fun x : (γ : G) → AdjoinRoot (γ : K[X]) ↦
        ∀ γ, x γ ≠ 0 ∧ ((γ : K[X]) ∈ S ↔ x γ ^ e = 1)) (crtAlgHom f (AdjoinRoot.mk f a))} := by
    refine Finset.filter_congr fun a _ ↦ ?_
    simp only [hcop, ← hdvd, forall_and]
    exact and_congr_right' ⟨fun h γ ↦ h γ γ.2, fun h g hg ↦ h ⟨g, hg⟩⟩
  have hR : {a ∈ residues K f.natDegree | IsCoprime a f} =
      {a ∈ residues K f.natDegree | (fun x : (γ : G) → AdjoinRoot (γ : K[X]) ↦
        ∀ γ, x γ ≠ 0) (crtAlgHom f (AdjoinRoot.mk f a))} :=
    Finset.filter_congr fun a _ ↦ hcop a
  rw [hL, hR, card_residues_filter_crtAlgHom hm hsq (fun x : (γ : G) → AdjoinRoot (γ : K[X]) ↦
      ∀ γ, x γ ≠ 0 ∧ ((γ : K[X]) ∈ S ↔ x γ ^ e = 1)),
    card_residues_filter_crtAlgHom hm hsq (fun x : (γ : G) → AdjoinRoot (γ : K[X]) ↦
      ∀ γ, x γ ≠ 0),
    Nat.card_congr (Equiv.subtypePiEquivPi (β := fun γ : G ↦ AdjoinRoot (γ : K[X]))
      (p := fun γ y ↦ y ≠ 0 ∧ ((γ : K[X]) ∈ S ↔ y ^ e = 1))),
    Nat.card_congr (Equiv.subtypePiEquivPi (β := fun γ : G ↦ AdjoinRoot (γ : K[X]))
      (p := fun _ y ↦ y ≠ 0)), Nat.card_pi, Nat.card_pi]
  have h1 : ∀ γ : G, Nat.card {y : AdjoinRoot (γ : K[X]) //
      y ≠ 0 ∧ ((γ : K[X]) ∈ S ↔ y ^ e = 1)} = e := fun γ ↦ by
    have := natCard_pow_half_eq_one (L := AdjoinRoot (γ : K[X])) (by rw [hcard]; exact hodd)
    rw [hcard] at this
    by_cases hγ : (γ : K[X]) ∈ S
    · simpa only [hγ, true_iff] using this.1
    · simpa only [hγ, false_iff] using this.2
  have h2 : ∀ γ : G, Nat.card {y : AdjoinRoot (γ : K[X]) // y ≠ 0} = 2 * e := fun γ ↦ by
    rw [natCard_ne_zero_eq, hcard]
    obtain ⟨m, hm⟩ := hodd
    omega
  rw [Finset.prod_congr rfl fun γ _ ↦ h1 γ, Finset.prod_congr rfl fun γ _ ↦ h2 γ,
    Finset.prod_const, Finset.prod_const, Finset.card_univ, Fintype.card_coe,
    Multiset.toFinset_card_of_nodup ((squarefree_iff_nodup_normalizedFactors hsq.ne_zero).mp hsq),
    mul_pow, mul_comm]

omit [Fintype K] in
/-- For monic squarefree `f`, `gcd(P, f) = f` if and only if every irreducible factor of `f`
divides `P`. -/
theorem gcd_eq_self_iff {f : K[X]} (hm : f.Monic) (hsq : Squarefree f) (P : K[X]) :
    gcd P f = f ↔ ∀ g ∈ normalizedFactors f, g ∣ P := by
  refine ⟨fun h g hg ↦ (dvd_of_mem_normalizedFactors hg).trans (h ▸ gcd_dvd_left P f),
    fun h ↦ ?_⟩
  classical
  have key := prod_filter_normalizedFactors_dvd hsq P
  rw [Multiset.filter_eq_self.mpr h] at key
  have hfP : f ∣ P := (prod_normalizedFactors hsq.ne_zero).symm.dvd.trans key
  rw [gcd_eq_normalize (gcd_dvd_right P f) (dvd_gcd hfP dvd_rfl), hm.normalize_eq_self]

omit [Fintype K] in
/-- For squarefree `f`, `gcd(P, f) = 1` if and only if no irreducible factor of `f` divides `P`. -/
theorem gcd_eq_one_iff {f : K[X]} (hsq : Squarefree f) (P : K[X]) :
    gcd P f = 1 ↔ ∀ g ∈ normalizedFactors f, ¬ g ∣ P := by
  classical
  refine ⟨fun h g hg hgP ↦ (irreducible_of_normalized_factor g hg).not_isUnit
    (isUnit_of_dvd_one (h ▸ dvd_gcd hgP (dvd_of_mem_normalizedFactors hg))), fun h ↦ ?_⟩
  rw [gcd_eq_prod_filter_normalizedFactors hsq, Multiset.filter_eq_nil.mpr h, Multiset.prod_zero]

omit [Fintype K] in
/-- A monic squarefree `f` with at most one irreducible factor has no proper gcd: `gcd(P, f)` is
`1` or `f` for every `P`. -/
theorem gcd_eq_one_or_gcd_eq_self_of_card_normalizedFactors_le_one {f : K[X]} (hm : f.Monic)
    (hsq : Squarefree f) (hr : (normalizedFactors f).card ≤ 1) (P : K[X]) :
    gcd P f = 1 ∨ gcd P f = f := by
  rw [gcd_eq_one_iff hsq, gcd_eq_self_iff hm hsq]
  by_contra! H
  obtain ⟨⟨g₁, hg₁, hd₁⟩, g₂, hg₂, hd₂⟩ := H
  obtain ⟨g, hg⟩ := Multiset.card_eq_one.mp
    (le_antisymm hr (Multiset.card_pos_iff_exists_mem.mpr ⟨g₁, hg₁⟩))
  rw [hg, Multiset.mem_singleton] at hg₁ hg₂
  exact hd₂ (hg₂ ▸ hg₁ ▸ hd₁)

open scoped Classical in
/-- **Success probability**: let `q` be odd and `f` monic squarefree with `r` irreducible
factors, all of degree `d`. Among the residues `a` modulo `f` coprime to `f`, the gcd
`gcd(a^{(q^d-1)/2} - 1, f)` is a proper factor of `f` (neither `1` nor `f`) for exactly the
proportion `1 - 2^{1-r}`, which is at least `1/2` for `r ≥ 2`; for `r ≤ 1` no gcd is proper,
and the statement reads `0 = 0`. See von zur Gathen–Gerhard, *Modern Computer Algebra*,
p. 385. -/
theorem card_residues_filter_proper_mul_two_pow (hq : Odd (Fintype.card K)) {f : K[X]} {d : ℕ}
    (hm : f.Monic) (hsq : Squarefree f) (hdeg : ∀ g ∈ normalizedFactors f, g.natDegree = d) :
    {a ∈ residues K f.natDegree | IsCoprime a f ∧
        gcd (a ^ ((Fintype.card K ^ d - 1) / 2) - 1) f ≠ 1 ∧
        gcd (a ^ ((Fintype.card K ^ d - 1) / 2) - 1) f ≠ f}.card *
        2 ^ ((normalizedFactors f).card - 1) =
      (2 ^ ((normalizedFactors f).card - 1) - 1) *
        {a ∈ residues K f.natDegree | IsCoprime a f}.card := by
  rcases Nat.lt_or_ge (normalizedFactors f).card 2 with hr | hr
  · rw [show (normalizedFactors f).card - 1 = 0 by omega, pow_zero, Nat.sub_self, zero_mul,
      mul_one, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    rintro a - ⟨-, h1, h2⟩
    exact (gcd_eq_one_or_gcd_eq_self_of_card_normalizedFactors_le_one hm hsq
      (Nat.lt_succ_iff.mp hr) _).elim h1 h2
  set G := (normalizedFactors f).toFinset
  set e := (Fintype.card K ^ d - 1) / 2
  set r := (normalizedFactors f).card
  set C := {a ∈ residues K f.natDegree | IsCoprime a f}
  obtain ⟨g₀, hg₀⟩ : G.Nonempty := by
    rw [Multiset.toFinset_nonempty, ← Multiset.card_pos]
    omega
  have hX : ∀ a, gcd (a ^ e - 1) f = f ↔ ∀ g ∈ G, g ∣ a ^ e - 1 := fun a ↦ by
    simp only [G, Multiset.mem_toFinset]
    exact gcd_eq_self_iff hm hsq _
  have hY : ∀ a, gcd (a ^ e - 1) f = 1 ↔ ∀ g ∈ G, ¬ g ∣ a ^ e - 1 := fun a ↦ by
    simp only [G, Multiset.mem_toFinset]
    exact gcd_eq_one_iff hsq _
  have hAG := card_residues_filter_signs_mul_two_pow hq hm hsq hdeg G
  have hA0 := card_residues_filter_signs_mul_two_pow hq hm hsq hdeg ∅
  have eG : {a ∈ residues K f.natDegree | IsCoprime a f ∧ ∀ g ∈ G, (g ∈ G ↔ g ∣ a ^ e - 1)} =
      C.filter fun a ↦ gcd (a ^ e - 1) f = f := by
    rw [Finset.filter_filter]
    exact Finset.filter_congr fun a _ ↦ and_congr_right' (by
      rw [hX]
      exact forall₂_congr fun g hg ↦ by simp only [hg, true_iff])
  have e0 : {a ∈ residues K f.natDegree | IsCoprime a f ∧
      ∀ g ∈ G, (g ∈ (∅ : Finset K[X]) ↔ g ∣ a ^ e - 1)} =
      C.filter fun a ↦ gcd (a ^ e - 1) f = 1 := by
    rw [Finset.filter_filter]
    exact Finset.filter_congr fun a _ ↦ and_congr_right' (by
      rw [hY]
      exact forall₂_congr fun g _ ↦ by simp only [Finset.notMem_empty, false_iff])
  rw [eG] at hAG
  rw [e0] at hA0
  have hsplit₁ := Finset.card_filter_add_card_filter_not
    (s := C) (fun a ↦ gcd (a ^ e - 1) f = f)
  have hsplit₂ := Finset.card_filter_add_card_filter_not
    (s := C.filter fun a ↦ ¬ gcd (a ^ e - 1) f = f) (fun a ↦ gcd (a ^ e - 1) f = 1)
  have hYX : (C.filter fun a ↦ ¬ gcd (a ^ e - 1) f = f).filter (fun a ↦ gcd (a ^ e - 1) f = 1) =
      C.filter fun a ↦ gcd (a ^ e - 1) f = 1 := by
    rw [Finset.filter_filter]
    refine Finset.filter_congr fun a _ ↦ ⟨fun h ↦ h.2, fun h ↦ ⟨fun h' ↦ ?_, h⟩⟩
    exact (hY a).mp h g₀ hg₀ ((hX a).mp h' g₀ hg₀)
  have hP : (C.filter fun a ↦ ¬ gcd (a ^ e - 1) f = f).filter
      (fun a ↦ ¬ gcd (a ^ e - 1) f = 1) =
      {a ∈ residues K f.natDegree | IsCoprime a f ∧ gcd (a ^ e - 1) f ≠ 1 ∧
        gcd (a ^ e - 1) f ≠ f} := by
    rw [Finset.filter_filter, Finset.filter_filter]
    exact Finset.filter_congr fun a _ ↦ by tauto
  rw [hYX, hP] at hsplit₂
  -- arithmetic
  obtain ⟨t, ht⟩ : ∃ t, 2 ^ (r - 1) = t := ⟨_, rfl⟩
  have h2r : 2 ^ r = 2 * t := by
    rw [← ht, ← pow_succ']
    congr 1
    omega
  have ht1 : 1 ≤ t := ht ▸ Nat.one_le_two_pow
  rw [ht]
  rw [h2r] at hAG hA0
  set A := (C.filter fun a ↦ gcd (a ^ e - 1) f = f).card
  set A' := (C.filter fun a ↦ gcd (a ^ e - 1) f = 1).card
  have hAA : A' = A := by
    have : A' * (2 * t) = A * (2 * t) := hA0.trans hAG.symm
    exact Nat.eq_of_mul_eq_mul_right (by omega) this
  rw [hAA] at hsplit₂
  have hprop : {a ∈ residues K f.natDegree | IsCoprime a f ∧ gcd (a ^ e - 1) f ≠ 1 ∧
      gcd (a ^ e - 1) f ≠ f}.card = 2 * A * (t - 1) := by
    rw [Nat.mul_sub_one]
    have h1 : C.card = 2 * A * t := by rw [← hAG]; ring
    omega
  rw [hprop, ← hAG]
  ring

end Polynomial

end POLY
