/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import Mathlib.FieldTheory.Finite.Basic
public import Mathlib.NumberTheory.ArithmeticFunction.Moebius
public import Mathlib.RingTheory.Polynomial.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import TauCeti.FieldTheory.Finite.Irreducible
import Mathlib.FieldTheory.Finite.Extension

/-!
# Irreducible polynomials over a finite field

Let `K` be a finite field with `q` elements. This file introduces the finite set of monic
irreducible polynomials of degree `d` over `K` and states the product formula for `x^{q^n} - x`,
the factorization of an irreducible polynomial over a finite extension (synopsis item 9.2), and
Gauss's formula for the number `N_q(n)` of monic irreducible polynomials of degree `n` with its
bounds (synopsis item 9.3).

The lower bound `N_q(n) ≥ 1` is TauCeti's `TauCeti.exists_monic_irreducible_natDegree_eq`. The
product formula rests on Mathlib's criterion
`Irreducible.natDegree_dvd_iff_dvd_X_pow_card_pow_sub_X` (an irreducible `g` divides
`x^{q^n} - x` if and only if `deg g ∣ n`), and the same criterion over the extension gives the
degrees of the factors in Theorem 3.46.

## Main definitions

* `POLY.Polynomial.monicIrreducibleOfDegree K d`: the finite set of monic irreducible
  polynomials of degree `d` in `K[X]`.

## Main results

* `POLY.Polynomial.X_pow_card_pow_sub_X_eq_prod`: `x^{q^n} - x` is the product of the monic
  irreducible polynomials whose degree divides `n`.
* `POLY.Polynomial.card_normalizedFactors_map_of_irreducible`,
  `POLY.Polynomial.natDegree_of_mem_normalizedFactors_map`,
  `POLY.Polynomial.irreducible_map_iff_coprime`: over an extension of degree `k`, an
  irreducible `f` of degree `m` splits into `gcd(k, m)` irreducible factors of degree
  `m / gcd(k, m)`; it stays irreducible if and only if `gcd(k, m) = 1`.
* `POLY.Polynomial.sum_divisors_mul_card_monicIrreducibleOfDegree`:
  `∑_{d ∣ n} d N_q(d) = q^n`.
* `POLY.Polynomial.mul_card_monicIrreducibleOfDegree_eq_sum_moebius`:
  `n N_q(n) = ∑_{d ∣ n} μ(d) q^{n/d}`.
* `POLY.Polynomial.one_le_card_monicIrreducibleOfDegree`: `N_q(n) ≥ 1` for `n ≥ 1`.
* `POLY.Polynomial.card_pow_le_mul_card_monicIrreducibleOfDegree_add`:
  `q^n ≤ n N_q(n) + 2 q^{⌊n/2⌋}`.
* `POLY.Polynomial.mul_card_monicIrreducibleOfDegree_le` and
  `POLY.Polynomial.le_mul_card_monicIrreducibleOfDegree`:
  `q^n - 2 q^{n/2} ≤ n N_q(n) ≤ q^n`.
* `POLY.Polynomial.tendsto_mul_card_monicIrreducibleOfDegree_div`: `n N_q(n) / q^n → 1`.

## References

* R. Lidl and H. Niederreiter, *Finite Fields*, Theorem 3.20 and Corollary 3.21, p. 91,
  Theorem 3.25, p. 93, and Theorem 3.46, p. 106, with Corollary 3.47, p. 107.
* J. von zur Gathen and J. Gerhard, *Modern Computer Algebra*, Theorem 14.2, p. 380, and
  Lemma 14.38, p. 409.
-/

public section

open Polynomial Filter Topology

namespace POLY

namespace Polynomial

variable (K : Type*) [Field K] [Fintype K]

/-- The monic irreducible polynomials of degree `d` over a finite field form a finite set: they
lie in the finite space of polynomials of degree less than `d + 1`. -/
theorem finite_setOf_monic_irreducible_natDegree_eq (d : ℕ) :
    {g : K[X] | g.Monic ∧ Irreducible g ∧ g.natDegree = d}.Finite := by
  have : Finite (degreeLT K (d + 1)) :=
    Finite.of_equiv _ (degreeLTEquiv K (d + 1)).toEquiv.symm
  refine (Set.toFinite (degreeLT K (d + 1) : Set K[X])).subset ?_
  rintro g ⟨-, -, hg⟩
  rw [SetLike.mem_coe, mem_degreeLT]
  calc g.degree ≤ g.natDegree := degree_le_natDegree
    _ < ↑(d + 1) := by rw [hg]; exact_mod_cast Nat.lt_succ_self d

/-- The finite set of monic irreducible polynomials of degree `d` over the finite field `K`.
Its cardinality is the number `N_q(d)` of Gauss's formula. -/
noncomputable def monicIrreducibleOfDegree (d : ℕ) : Finset K[X] :=
  (finite_setOf_monic_irreducible_natDegree_eq K d).toFinset

variable {K}

/-- A polynomial lies in `monicIrreducibleOfDegree K d` if and only if it is monic,
irreducible and of degree `d`. -/
@[simp]
theorem mem_monicIrreducibleOfDegree {d : ℕ} {g : K[X]} :
    g ∈ monicIrreducibleOfDegree K d ↔ g.Monic ∧ Irreducible g ∧ g.natDegree = d := by
  simp [monicIrreducibleOfDegree]

/-- There are no monic irreducible polynomials of degree `0`. -/
@[simp]
theorem monicIrreducibleOfDegree_zero : monicIrreducibleOfDegree K 0 = ∅ := by
  ext g
  rw [mem_monicIrreducibleOfDegree]
  simp only [Finset.notMem_empty, iff_false, not_and]
  intro hm hi hd
  exact hi.not_isUnit (hm.isUnit_iff.mpr ((Monic.natDegree_eq_zero hm).mp hd))

open scoped Classical in
/-- A polynomial lies in the union of the sets `monicIrreducibleOfDegree K d` over the divisors
`d` of `n ≥ 1` if and only if it is a monic irreducible divisor of `x^{q^n} - x`. -/
theorem mem_biUnion_monicIrreducibleOfDegree {n : ℕ} (hn : n ≠ 0) {g : K[X]} :
    g ∈ n.divisors.biUnion (monicIrreducibleOfDegree K) ↔
      g.Monic ∧ Irreducible g ∧ g ∣ X ^ Fintype.card K ^ n - X := by
  simp only [Finset.mem_biUnion, Nat.mem_divisors, mem_monicIrreducibleOfDegree]
  constructor
  · rintro ⟨d, ⟨hd, -⟩, hm, hi, rfl⟩
    exact ⟨hm, hi, by rwa [← Nat.card_eq_fintype_card,
      ← hi.natDegree_dvd_iff_dvd_X_pow_card_pow_sub_X]⟩
  · rintro ⟨hm, hi, hd⟩
    rw [← Nat.card_eq_fintype_card, ← hi.natDegree_dvd_iff_dvd_X_pow_card_pow_sub_X] at hd
    exact ⟨_, ⟨hd, hn⟩, hm, hi, rfl⟩

/-- The sets of monic irreducible polynomials of different degrees are disjoint. -/
theorem pairwiseDisjoint_monicIrreducibleOfDegree (s : Set ℕ) :
    s.PairwiseDisjoint (monicIrreducibleOfDegree K) := by
  intro d _ d' _ hdd'
  refine Finset.disjoint_left.mpr fun g hg hg' ↦ hdd' ?_
  rw [mem_monicIrreducibleOfDegree] at hg hg'
  exact hg.2.2.symm.trans hg'.2.2

/-- For `n ≥ 1` the polynomial `x^{q^n} - x` over `𝔽_q` is squarefree, its derivative being
`-1`. -/
theorem squarefree_X_pow_card_pow_sub_X {n : ℕ} (hn : n ≠ 0) :
    Squarefree (X ^ Fintype.card K ^ n - X : K[X]) := by
  refine (galois_poly_separable (ringChar K) _ ?_).squarefree
  rw [← CharP.cast_eq_zero_iff K (ringChar K), Nat.cast_pow, FiniteField.cast_card_eq_zero,
    zero_pow hn]

/-- **Product formula**: for `n ≥ 1`, `x^{q^n} - x` is the product of all monic irreducible
polynomials over `𝔽_q` whose degree divides `n`. See Lidl–Niederreiter, *Finite Fields*,
Theorem 3.20, p. 91, and von zur Gathen–Gerhard, *Modern Computer Algebra*, Theorem 14.2,
p. 380. -/
theorem X_pow_card_pow_sub_X_eq_prod {n : ℕ} (hn : 0 < n) :
    (X ^ Fintype.card K ^ n - X : K[X]) =
      ∏ d ∈ n.divisors, ∏ g ∈ monicIrreducibleOfDegree K d, g := by
  classical
  rw [← Finset.prod_biUnion (pairwiseDisjoint_monicIrreducibleOfDegree _)]
  set T := n.divisors.biUnion (monicIrreducibleOfDegree K)
  have hT := fun g ↦ mem_biUnion_monicIrreducibleOfDegree (K := K) (g := g) hn.ne'
  have hq : 1 < Fintype.card K ^ n := Nat.one_lt_pow hn.ne' Fintype.one_lt_card
  have hPm : (X ^ Fintype.card K ^ n - X : K[X]).Monic :=
    monic_X_pow_sub ((degree_X_le (R := K)).trans_lt (by exact_mod_cast hq))
  have hdvd : ∏ g ∈ T, g ∣ X ^ Fintype.card K ^ n - X := by
    refine Finset.prod_dvd_of_coprime (fun g hg g' hg' hne ↦ ?_) fun g hg ↦ ((hT g).mp hg).2.2
    have hg := (hT g).mp hg
    have hg' := (hT g').mp hg'
    refine (hg.2.1.coprime_iff_not_dvd).mpr fun h ↦ hne ?_
    exact eq_of_monic_of_associated hg.1 hg'.1 (hg.2.1.associated_of_dvd hg'.2.1 h)
  obtain ⟨h, hh⟩ := hdvd
  have hprod : (∏ g ∈ T, g).Monic := monic_prod_of_monic _ _ fun g hg ↦ ((hT g).mp hg).1
  have hhm : h.Monic := hprod.of_mul_monic_left (hh ▸ hPm)
  by_cases hu : IsUnit h
  · rw [hh, hhm.isUnit_iff.mp hu, mul_one]
  obtain ⟨g, hgm, hgi, hgh⟩ := exists_monic_irreducible_factor h hu
  have hgP : g ∣ X ^ Fintype.card K ^ n - X := hgh.trans (Dvd.intro_left _ hh.symm)
  have hgT : g ∣ ∏ g ∈ T, g := Finset.dvd_prod_of_mem _ ((hT g).mpr ⟨hgm, hgi, hgP⟩)
  have := squarefree_X_pow_card_pow_sub_X (K := K) hn.ne' g (hh ▸ mul_dvd_mul hgT hgh)
  exact absurd this hgi.not_isUnit

/-- Let `L` be a finite extension of degree `k` of the finite field `K` and `f` irreducible of
degree `m` over `K`. Every irreducible factor `g` of `f` over `L` satisfies `deg g ∣ j` if and
only if `m ∣ k j`: both say that `g`, respectively `f`, divides `x^{q^{kj}} - x`. -/
theorem natDegree_dvd_iff_of_dvd_map (L : Type*) [Field L] [Fintype L] [Algebra K L]
    {f : K[X]} (hf : Irreducible f) {g : L[X]} (hg : Irreducible g)
    (hgf : g ∣ f.map (algebraMap K L)) (j : ℕ) :
    g.natDegree ∣ j ↔ f.natDegree ∣ Module.finrank K L * j := by
  rw [hg.natDegree_dvd_iff_dvd_X_pow_card_pow_sub_X,
    hf.natDegree_dvd_iff_dvd_X_pow_card_pow_sub_X, Nat.card_eq_fintype_card,
    Nat.card_eq_fintype_card, Module.card_eq_pow_finrank (K := K), ← pow_mul]
  have hmap : (X ^ Fintype.card K ^ (Module.finrank K L * j) - X : K[X]).map (algebraMap K L) =
      X ^ Fintype.card K ^ (Module.finrank K L * j) - X := by
    simp
  constructor
  · intro h
    by_contra hn
    have hc := ((hf.coprime_iff_not_dvd).mpr hn).map (mapRingHom (algebraMap K L))
    rw [coe_mapRingHom, hmap] at hc
    exact hg.not_isUnit (hc.isUnit_of_dvd' hgf h)
  · intro h
    exact hgf.trans (hmap ▸ Polynomial.map_dvd _ h)

private theorem eq_div_gcd_of_forall_dvd_iff {a k m : ℕ} (hm : 0 < m)
    (h : ∀ j, a ∣ j ↔ m ∣ k * j) : a = m / Nat.gcd k m := by
  obtain ⟨k', m', hcop, hk, hm'⟩ := Nat.exists_coprime k m
  have hd : 0 < Nat.gcd k m := Nat.gcd_pos_of_pos_right _ hm
  generalize Nat.gcd k m = d at hk hm' hd
  subst hk hm'
  rw [Nat.mul_div_cancel _ hd]
  refine Nat.dvd_antisymm ((h _).mpr ⟨k', by ring⟩) ?_
  have h1 := (h a).mp dvd_rfl
  rw [show k' * d * a = (k' * a) * d by ring] at h1
  exact hcop.symm.dvd_of_dvd_mul_left (Nat.dvd_of_mul_dvd_mul_right hd h1)

/-- **Factorization over an extension, degrees of the factors**: let `L` be an extension of
degree `k` of the finite field `K` and `f` irreducible of degree `m` over `K`. Then every
irreducible factor of `f` over `L` has degree `m / gcd(k, m)`. See Lidl–Niederreiter,
*Finite Fields*, Theorem 3.46, p. 106. -/
theorem natDegree_of_mem_normalizedFactors_map (L : Type*) [Field L] [Fintype L]
    [DecidableEq L] [Algebra K L] {f : K[X]} (hf : Irreducible f) {g : L[X]}
    (hg : g ∈ UniqueFactorizationMonoid.normalizedFactors (f.map (algebraMap K L))) :
    g.natDegree = f.natDegree / Nat.gcd (Module.finrank K L) f.natDegree :=
  eq_div_gcd_of_forall_dvd_iff hf.natDegree_pos (natDegree_dvd_iff_of_dvd_map L hf
    (UniqueFactorizationMonoid.irreducible_of_normalized_factor g hg)
    (UniqueFactorizationMonoid.dvd_of_mem_normalizedFactors hg))

/-- **Factorization over an extension, number of factors**: let `L` be an extension of degree
`k` of the finite field `K` and `f` irreducible of degree `m` over `K`. Then `f` has exactly
`gcd(k, m)` monic irreducible factors over `L`. See Lidl–Niederreiter, *Finite Fields*,
Theorem 3.46, p. 106. -/
theorem card_normalizedFactors_map_of_irreducible (L : Type*) [Field L] [Fintype L]
    [DecidableEq L] [Algebra K L] {f : K[X]} (hf : Irreducible f) :
    (UniqueFactorizationMonoid.normalizedFactors (f.map (algebraMap K L))).card =
      Nat.gcd (Module.finrank K L) f.natDegree := by
  have hf0 : f.map (algebraMap K L) ≠ 0 := Polynomial.map_ne_zero hf.ne_zero
  have h := natDegree_eq_of_degree_eq (degree_eq_degree_of_associated
    (UniqueFactorizationMonoid.prod_normalizedFactors hf0))
  rw [natDegree_multiset_prod _ (UniqueFactorizationMonoid.zero_notMem_normalizedFactors _),
    natDegree_map,
    Multiset.map_congr rfl fun g hg ↦ natDegree_of_mem_normalizedFactors_map L hf hg,
    Multiset.map_const', Multiset.sum_replicate, smul_eq_mul] at h
  have hm : 0 < f.natDegree := hf.natDegree_pos
  have hd : 0 < Nat.gcd (Module.finrank K L) f.natDegree := Nat.gcd_pos_of_pos_right _ hm
  have hm' := Nat.mul_div_cancel' (Nat.gcd_dvd_right (Module.finrank K L) f.natDegree)
  have hpos : 0 < f.natDegree / Nat.gcd (Module.finrank K L) f.natDegree :=
    Nat.div_pos (Nat.gcd_le_right _ hm) hd
  refine Nat.eq_of_mul_eq_mul_right hpos ?_
  rw [h, hm']

/-- An irreducible polynomial of degree `m` over the finite field `K` stays irreducible over an
extension of degree `k` if and only if `gcd(k, m) = 1`. See Lidl–Niederreiter, *Finite Fields*,
Corollary 3.47, p. 107. -/
theorem irreducible_map_iff_coprime (L : Type*) [Field L] [Fintype L] [Algebra K L]
    {f : K[X]} (hf : Irreducible f) :
    Irreducible (f.map (algebraMap K L)) ↔ Nat.Coprime (Module.finrank K L) f.natDegree := by
  classical
  rw [Nat.Coprime, ← card_normalizedFactors_map_of_irreducible L hf]
  constructor
  · intro h
    rw [UniqueFactorizationMonoid.normalizedFactors_irreducible h, Multiset.card_singleton]
  · intro h
    obtain ⟨g, hg⟩ := Multiset.card_eq_one.mp h
    have hf0 : f.map (algebraMap K L) ≠ 0 := Polynomial.map_ne_zero hf.ne_zero
    have ha := UniqueFactorizationMonoid.prod_normalizedFactors hf0
    rw [hg, Multiset.prod_singleton] at ha
    exact ha.irreducible (UniqueFactorizationMonoid.irreducible_of_normalized_factor g
      (by rw [hg]; exact Multiset.mem_singleton_self g))

variable (K)

/-- **Gauss's formula, additive form**: for `n ≥ 1`, `∑_{d ∣ n} d N_q(d) = q^n`, where `N_q(d)`
is the number of monic irreducible polynomials of degree `d` over `𝔽_q`. See Lidl–Niederreiter,
*Finite Fields*, Corollary 3.21, p. 91. -/
theorem sum_divisors_mul_card_monicIrreducibleOfDegree {n : ℕ} (hn : 0 < n) :
    ∑ d ∈ n.divisors, d * (monicIrreducibleOfDegree K d).card = Fintype.card K ^ n := by
  have h := congrArg natDegree (X_pow_card_pow_sub_X_eq_prod (K := K) hn)
  rw [natDegree_X_pow_sub_X (Nat.one_lt_pow hn.ne' Fintype.one_lt_card),
    natDegree_prod_of_monic _ _ fun d _ ↦ monic_prod_of_monic _ _ fun g hg ↦
      (mem_monicIrreducibleOfDegree.mp hg).1] at h
  rw [h]
  refine Finset.sum_congr rfl fun d _ ↦ ?_
  rw [natDegree_prod_of_monic _ _ fun g hg ↦ (mem_monicIrreducibleOfDegree.mp hg).1,
    Finset.sum_congr rfl fun g hg ↦ (mem_monicIrreducibleOfDegree.mp hg).2.2,
    Finset.sum_const, smul_eq_mul, mul_comm]

/-- **Gauss's formula**: for `n ≥ 1`, `n N_q(n) = ∑_{d ∣ n} μ(d) q^{n/d}`. See Lidl–Niederreiter,
*Finite Fields*, Theorem 3.25, p. 93. -/
theorem mul_card_monicIrreducibleOfDegree_eq_sum_moebius {n : ℕ} (hn : 0 < n) :
    (n * (monicIrreducibleOfDegree K n).card : ℤ) =
      ∑ d ∈ n.divisors, ArithmeticFunction.moebius d * (Fintype.card K : ℤ) ^ (n / d) := by
  have h := (ArithmeticFunction.sum_eq_iff_sum_mul_moebius_eq
    (f := fun d ↦ (d * (monicIrreducibleOfDegree K d).card : ℤ))
    (g := fun n ↦ (Fintype.card K : ℤ) ^ n)).mp (fun m hm ↦ by
      exact_mod_cast sum_divisors_mul_card_monicIrreducibleOfDegree K hm) n hn
  simp only [Int.cast_id] at h
  rw [← h, Nat.sum_divisorsAntidiagonal (fun a b ↦ (ArithmeticFunction.moebius a : ℤ) *
    (Fintype.card K : ℤ) ^ b)]

/-- For every `n ≥ 1` there is a monic irreducible polynomial of degree `n` over `𝔽_q`, so
`N_q(n) ≥ 1`. See Lidl–Niederreiter, *Finite Fields*, the remark after Example 3.26, p. 93. -/
theorem one_le_card_monicIrreducibleOfDegree {n : ℕ} (hn : 0 < n) :
    1 ≤ (monicIrreducibleOfDegree K n).card := by
  obtain ⟨f, hf⟩ := TauCeti.exists_monic_irreducible_natDegree_eq K n hn
  exact Finset.card_pos.mpr ⟨f, mem_monicIrreducibleOfDegree.mpr hf⟩

/-- Upper bound: `n N_q(n) ≤ q^n`. See von zur Gathen–Gerhard, *Modern Computer Algebra*,
Lemma 14.38, p. 409. -/
theorem mul_card_monicIrreducibleOfDegree_le (n : ℕ) :
    n * (monicIrreducibleOfDegree K n).card ≤ Fintype.card K ^ n := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  rw [← sum_divisors_mul_card_monicIrreducibleOfDegree K hn]
  exact Finset.single_le_sum (f := fun d ↦ d * (monicIrreducibleOfDegree K d).card)
    (fun _ _ ↦ Nat.zero_le _) (Nat.mem_divisors_self n hn.ne')

private theorem sum_Icc_pow_le {q : ℕ} (hq : 2 ≤ q) (k : ℕ) :
    ∑ d ∈ Finset.Icc 1 k, q ^ d ≤ 2 * q ^ k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_Icc_succ_top (by lia), pow_succ]
    nlinarith [pow_pos (by lia : 0 < q) k]

private theorem le_div_two_of_mem_properDivisors {n d : ℕ} (hd : d ∈ n.properDivisors) :
    d ≤ n / 2 := by
  obtain ⟨⟨k, rfl⟩, hlt⟩ := Nat.mem_properDivisors.mp hd
  rw [Nat.le_div_iff_mul_le two_pos]
  have : 2 ≤ k := by
    rcases k with _ | _ | k
    · lia
    · lia
    · lia
  exact Nat.mul_le_mul_left d this

/-- The bound behind the lower estimate of Gauss's formula, in integers:
`q^n ≤ n N_q(n) + 2 q^{⌊n/2⌋}`. The proper divisors `d` of `n` satisfy `d ≤ n/2` and contribute
at most `q^d` each to `∑_{d ∣ n} d N_q(d) = q^n`. -/
theorem card_pow_le_mul_card_monicIrreducibleOfDegree_add (n : ℕ) :
    Fintype.card K ^ n ≤
      n * (monicIrreducibleOfDegree K n).card + 2 * Fintype.card K ^ (n / 2) := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  rw [← sum_divisors_mul_card_monicIrreducibleOfDegree K hn,
    ← Nat.cons_self_properDivisors hn.ne', Finset.sum_cons]
  gcongr
  calc ∑ d ∈ n.properDivisors, d * (monicIrreducibleOfDegree K d).card
      ≤ ∑ d ∈ n.properDivisors, Fintype.card K ^ d :=
        Finset.sum_le_sum fun d _ ↦ mul_card_monicIrreducibleOfDegree_le K d
    _ ≤ ∑ d ∈ Finset.Icc 1 (n / 2), Fintype.card K ^ d := by
        refine Finset.sum_le_sum_of_subset fun d hd ↦ Finset.mem_Icc.mpr
          ⟨Nat.pos_of_mem_properDivisors hd, le_div_two_of_mem_properDivisors hd⟩
    _ ≤ 2 * Fintype.card K ^ (n / 2) := sum_Icc_pow_le Fintype.one_lt_card _

/-- Lower bound: `q^n - 2 q^{n/2} ≤ n N_q(n)`, with real exponent `n/2`. See von zur
Gathen–Gerhard, *Modern Computer Algebra*, Lemma 14.38, p. 409. -/
theorem le_mul_card_monicIrreducibleOfDegree (n : ℕ) :
    (Fintype.card K : ℝ) ^ n - 2 * (Fintype.card K : ℝ) ^ ((n : ℝ) / 2) ≤
      n * (monicIrreducibleOfDegree K n).card := by
  have h : ((Fintype.card K ^ n : ℕ) : ℝ) ≤
      ((n * (monicIrreducibleOfDegree K n).card + 2 * Fintype.card K ^ (n / 2) : ℕ) : ℝ) := by
    exact_mod_cast card_pow_le_mul_card_monicIrreducibleOfDegree_add K n
  push_cast at h
  have hq : (1 : ℝ) ≤ Fintype.card K := by exact_mod_cast Fintype.card_pos
  have h2 : (Fintype.card K : ℝ) ^ (n / 2) ≤ (Fintype.card K : ℝ) ^ ((n : ℝ) / 2) := by
    rw [← Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_le hq (Nat.cast_div_le)
  linarith

/-- Asymptotics: `N_q(n) ∼ q^n / n`, in the form `n N_q(n) / q^n → 1` as `n → ∞` for a fixed
finite field. (Uniformly in `q`, the two bounds give `|n N_q(n) / q^n - 1| ≤ 2 q^{-n/2}`.)
See von zur Gathen–Gerhard, *Modern Computer Algebra*, Lemma 14.38, p. 409. -/
theorem tendsto_mul_card_monicIrreducibleOfDegree_div :
    Tendsto (fun n : ℕ ↦ (n * (monicIrreducibleOfDegree K n).card : ℝ) /
      (Fintype.card K : ℝ) ^ n) atTop (𝓝 1) := by
  have hq1 : (1 : ℝ) < Fintype.card K := by exact_mod_cast Fintype.one_lt_card (α := K)
  have hq0 : (0 : ℝ) < Fintype.card K := by linarith
  have hm : Tendsto (fun n : ℕ ↦ n - n / 2) atTop atTop :=
    tendsto_atTop_atTop.mpr fun b ↦ ⟨2 * b, fun n hn ↦ by lia⟩
  have hu : Tendsto (fun n : ℕ ↦ 1 - 2 * ((Fintype.card K : ℝ)⁻¹) ^ (n - n / 2)) atTop
      (𝓝 1) := by
    simpa using tendsto_const_nhds.sub (((tendsto_pow_atTop_nhds_zero_of_lt_one
      (by positivity) (inv_lt_one_of_one_lt₀ hq1)).comp hm).const_mul 2)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le hu tendsto_const_nhds (fun n ↦ ?_)
    (fun n ↦ ?_)
  · have h : ((Fintype.card K ^ n : ℕ) : ℝ) ≤
        ((n * (monicIrreducibleOfDegree K n).card + 2 * Fintype.card K ^ (n / 2) : ℕ) : ℝ) := by
      exact_mod_cast card_pow_le_mul_card_monicIrreducibleOfDegree_add K n
    push_cast at h
    have hsplit : (Fintype.card K : ℝ) ^ n =
        (Fintype.card K : ℝ) ^ (n - n / 2) * (Fintype.card K : ℝ) ^ (n / 2) := by
      rw [← pow_add]; congr 1; lia
    have key : ((Fintype.card K : ℝ)⁻¹) ^ (n - n / 2) * (Fintype.card K : ℝ) ^ n =
        (Fintype.card K : ℝ) ^ (n / 2) := by
      rw [hsplit, inv_pow, inv_mul_cancel_left₀ (pow_pos hq0 _).ne']
    rw [le_div_iff₀ (pow_pos hq0 n), sub_mul, one_mul, mul_assoc, key]
    linarith
  · rw [div_le_one (pow_pos hq0 n)]
    exact_mod_cast mul_card_monicIrreducibleOfDegree_le K n

end Polynomial

end POLY
