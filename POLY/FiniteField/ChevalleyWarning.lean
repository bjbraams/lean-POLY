/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import Mathlib.FieldTheory.ChevalleyWarning
public import Mathlib.RingTheory.MvPolynomial.Homogeneous
public import Mathlib.RingTheory.Norm.Basic
public import Mathlib.Algebra.MvPolynomial.Monad
public import Mathlib.FieldTheory.Finiteness
public import Mathlib.LinearAlgebra.LinearIndependent.Lemmas
import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.FieldTheory.Finite.Extension
import TauCeti.Algebra.MvPolynomial.Monad

/-!
# Chevalley's theorem and Warning's second theorem

Let `K = 𝔽_q` and let `f₁, …, f_r` be polynomials in `n` variables over `K` with
`d = deg f₁ + ⋯ + deg f_r < n` (total degrees). Mathlib's `char_dvd_card_solutions_of_sum_lt`
is Warning's first theorem: the characteristic `p` divides the number `N` of common zeros. This
file adds Chevalley's corollary, Warning's second theorem `N ≥ q^{n-d}` when `N ≥ 1`, and the
sharpness of the hypothesis `d < n` (synopsis item 9.10).

The source assumes the `fᵢ` nonzero. The statements here do not need this: a zero polynomial
has total degree `0` and vanishes everywhere, so it changes neither `d` nor `N`.

## Main results

* `POLY.MvPolynomial.exists_ne_zero_forall_eval_eq_zero` (Chevalley): if all `fᵢ` vanish at
  `0`, they have a common zero other than `0`.
* `POLY.MvPolynomial.card_pow_le_card_solutions` (Warning's second theorem): if `N ≥ 1`, then
  `N ≥ q^{n-d}`.
* `POLY.MvPolynomial.exists_isHomogeneous_eval_eq_zero_iff`: for every `n ≥ 1` there is a form
  of degree `n` in `n` variables whose only zero is `0`, so `d < n` cannot be weakened to
  `d ≤ n`. The form is the norm form `det(∑ xᵢ Mᵢ)` of a basis of `𝔽_{q^n}` over `𝔽_q`
  (`POLY.MvPolynomial.normFormMatrix`), with `Mᵢ` the matrices of multiplication by the basis
  vectors; the extension is Mathlib's `FiniteField.Extension`.

Warning's second theorem follows Lidl–Niederreiter. Affine subspaces `a + span(v)` are
parametrized by `y ↦ a + ∑ⱼ yⱼ vⱼ`, and `POLY.MvPolynomial.affineZeroCount` counts the zeros of the
pulled-back system; by TauCeti's `MvPolynomial.totalDegree_bind₁_le` the pullback does not raise
total degrees. Warning's first theorem then shows that the count on a subspace of dimension
`> d` is divisible by `p`, and Mathlib's `MvPolynomial.sum_eval_eq_zero` applied to
`∏ (1 - fᵢ^{q-1}) · (y₀^{q-1} - (y₀ - 1)^{q-1})` shows that parallel subspaces of dimension
`≥ d` have congruent counts (`POLY.MvPolynomial.cast_affineZeroCount_add`, Lemma 6.10). Take an
`m`-dimensional subspace `U` with count prime to `p` and `m` maximal; then `m ≤ d`. If `m = d`,
all `q^{n-d}` translates of `U` meet the zero set. If `m < d`, every `(m+1)`-dimensional subspace
through `U` contains a zero outside `U`, and there are at least `q^{n-m-1} ≥ q^{n-d}` of them,
meeting pairwise only in `U`.

## References

* R. Lidl and H. Niederreiter, *Finite Fields*, Theorem 6.5 and Corollary 6.6, p. 272,
  Example 6.7, pp. 272–273, Theorem 6.8 and Corollary 6.9, p. 273, Lemma 6.10, p. 273, and
  Theorem 6.11, p. 274.
-/

public section

open MvPolynomial

namespace POLY

namespace MvPolynomial

section AffineZeroCount

variable {K σ ι : Type*} [Field K]

/-- The affine substitution `x = a + ∑ⱼ yⱼ vⱼ`. -/
noncomputable def affineSubst {m : ℕ} (a : σ → K) (v : Fin m → σ → K) :
    σ → MvPolynomial (Fin m) K :=
  fun t ↦ C (a t) + ∑ j, C (v j t) * X j

/-- Evaluating the substituted polynomial at `y` is evaluating `f` at `a + ∑ⱼ yⱼ vⱼ`. -/
theorem eval_bind₁_affineSubst {m : ℕ} (a : σ → K) (v : Fin m → σ → K) (f : MvPolynomial σ K)
    (y : Fin m → K) : eval y (bind₁ (affineSubst a v) f) = eval (a + ∑ j, y j • v j) f := by
  rw [eval, eval₂Hom_bind₁, eval]
  congr 2
  funext t
  simp [affineSubst, Finset.sum_apply, mul_comm]

/-- The substituted coordinates are polynomials of total degree at most `1`. -/
theorem totalDegree_affineSubst_le {m : ℕ} (a : σ → K) (v : Fin m → σ → K) (t : σ) :
    (affineSubst a v t).totalDegree ≤ 1 := by
  refine (totalDegree_add _ _).trans (max_le (by simp) ?_)
  refine (totalDegree_finsetSum _ _).trans (Finset.sup_le fun j _ ↦ ?_)
  refine (totalDegree_mul _ _).trans ?_
  rw [totalDegree_C, totalDegree_X, zero_add]

variable [Fintype K] [DecidableEq K]

/-- The number of `y ∈ K^m` at which all `fᵢ`, `i ∈ s`, vanish at `a + ∑ⱼ yⱼ vⱼ`. -/
noncomputable def affineZeroCount (s : Finset ι) (f : ι → MvPolynomial σ K) {m : ℕ}
    (a : σ → K) (v : Fin m → σ → K) : ℕ :=
  (Finset.univ.filter fun y : Fin m → K ↦ ∀ i ∈ s, eval (a + ∑ j, y j • v j) (f i) = 0).card

/-- **Warning's first theorem on an affine subspace**: if `∑ deg fᵢ < m`, the characteristic
divides the zero count on `a + span(v)`, `v` a family of `m` vectors. -/
theorem ringChar_dvd_affineZeroCount {s : Finset ι} {f : ι → MvPolynomial σ K} {m : ℕ}
    (h : ∑ i ∈ s, (f i).totalDegree < m) (a : σ → K) (v : Fin m → σ → K) :
    ringChar K ∣ affineZeroCount s f a v := by
  have h' : ∑ i ∈ s, (bind₁ (affineSubst a v) (f i)).totalDegree < Fintype.card (Fin m) := by
    rw [Fintype.card_fin]
    exact (Finset.sum_le_sum fun i _ ↦
      (MvPolynomial.totalDegree_bind₁_le (totalDegree_affineSubst_le a v) _).trans_eq
      (mul_one _)).trans_lt h
  have := char_dvd_card_solutions_of_sum_lt (ringChar K) h'
  simp only [eval_bind₁_affineSubst] at this
  rwa [Fintype.card_subtype] at this

/-- In `𝔽_q`, `1 - x^{q-1}` is the indicator of `x = 0`. -/
theorem one_sub_pow_card_sub_one (x : K) :
    1 - x ^ (Fintype.card K - 1) = if x = 0 then 1 else 0 := by
  have hq : Fintype.card K - 1 ≠ 0 := by have := Fintype.one_lt_card (α := K); lia
  split_ifs with hx
  · rw [hx, zero_pow hq, sub_zero]
  · rw [FiniteField.pow_card_sub_one_eq_one x hx, sub_self]

/-- The zero count on `a + span(v)`, cast to `K`, as a sum of products of `1 - fᵢ^{q-1}`. -/
theorem cast_affineZeroCount (s : Finset ι) (f : ι → MvPolynomial σ K) {m : ℕ}
    (a : σ → K) (v : Fin m → σ → K) :
    (affineZeroCount s f a v : K) = ∑ y : Fin m → K,
      ∏ i ∈ s, (1 - eval (a + ∑ j, y j • v j) (f i) ^ (Fintype.card K - 1)) := by
  rw [affineZeroCount, Finset.natCast_card_filter]
  refine Finset.sum_congr rfl fun y _ ↦ ?_
  simp_rw [one_sub_pow_card_sub_one]
  rw [Finset.prod_ite_zero]
  simp

/-- Splitting the zero count of `a + span(u, v)` along the parallel slices `a + c u + span(v)`. -/
theorem cast_affineZeroCount_cons (s : Finset ι) (f : ι → MvPolynomial σ K) {m : ℕ}
    (a u : σ → K) (v : Fin m → σ → K) :
    (affineZeroCount s f a (Fin.cons u v : Fin (m + 1) → σ → K) : K) =
      ∑ c : K, (affineZeroCount s f (a + c • u) v : K) := by
  simp_rw [cast_affineZeroCount]
  rw [← (Fin.consEquiv fun _ ↦ K).sum_comp, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun c _ ↦ Finset.sum_congr rfl fun y _ ↦ ?_
  simp [Fin.consEquiv, Fin.sum_univ_succ, add_assoc]

omit [Fintype K] [DecidableEq K] in
/-- `xᵢ^{k+1} - (xᵢ - 1)^{k+1}` has total degree at most `k`. -/
theorem totalDegree_X_pow_sub_X_sub_one_pow_le {τ : Type*} (i : τ) (k : ℕ) :
    ((X i : MvPolynomial τ K) ^ (k + 1) - (X i - 1) ^ (k + 1)).totalDegree ≤ k := by
  have h := add_pow (X i : MvPolynomial τ K) (-1) (k + 1)
  rw [Finset.sum_range_succ, Nat.sub_self, pow_zero, mul_one, Nat.choose_self, Nat.cast_one,
    mul_one, ← sub_eq_add_neg] at h
  have h' : (X i : MvPolynomial τ K) ^ (k + 1) - (X i - 1) ^ (k + 1) =
      -∑ j ∈ Finset.range (k + 1), X i ^ j * C ((-1) ^ (k + 1 - j) * ((k + 1).choose j : K)) := by
    rw [h]
    simp only [map_mul, map_pow, map_neg, map_one, map_natCast, mul_assoc]
    ring
  rw [h', totalDegree_neg]
  refine (totalDegree_finsetSum _ _).trans (Finset.sup_le fun j hj ↦ ?_)
  refine (totalDegree_mul _ _).trans ?_
  rw [totalDegree_C, totalDegree_X_pow, add_zero]
  exact Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)

/-- **Parallel slices**: if `∑ deg fᵢ ≤ m`, the numbers of common zeros of the `fᵢ` on the
parallel affine subspaces `a + span(v)` and `a + u + span(v)` (counted with multiplicity of the
parametrization `y ↦ a + ∑ yⱼ vⱼ`) are congruent modulo the characteristic.
See Lidl–Niederreiter, *Finite Fields*, Lemma 6.10, p. 273. -/
theorem cast_affineZeroCount_add {s : Finset ι} {f : ι → MvPolynomial σ K} {m : ℕ}
    (h : ∑ i ∈ s, (f i).totalDegree ≤ m) (a u : σ → K) (v : Fin m → σ → K) :
    (affineZeroCount s f (a + u) v : K) = affineZeroCount s f a v := by
  set q := Fintype.card K
  have hq : 1 < q := Fintype.one_lt_card
  set w : Fin (m + 1) → σ → K := Fin.cons u v
  set P := ∏ i ∈ s, (1 - bind₁ (affineSubst a w) (f i) ^ (q - 1))
  set H : MvPolynomial (Fin (m + 1)) K := X 0 ^ (q - 1) - (X 0 - 1) ^ (q - 1)
  have hP : P.totalDegree ≤ (q - 1) * m := by
    refine (totalDegree_finsetProd _ _).trans ?_
    calc _ ≤ ∑ i ∈ s, (q - 1) * (f i).totalDegree := Finset.sum_le_sum fun i _ ↦
          (totalDegree_sub _ _).trans (max_le (by simp) ((totalDegree_pow _ _).trans
            (Nat.mul_le_mul_left _ ((MvPolynomial.totalDegree_bind₁_le
              (totalDegree_affineSubst_le a w) _).trans_eq (mul_one _)))))
      _ = (q - 1) * ∑ i ∈ s, (f i).totalDegree := (Finset.mul_sum ..).symm
      _ ≤ _ := Nat.mul_le_mul_left _ h
  have hH : H.totalDegree ≤ q - 2 := by
    have := totalDegree_X_pow_sub_X_sub_one_pow_le (K := K) (0 : Fin (m + 1)) (q - 2)
    rwa [show q - 2 + 1 = q - 1 by lia] at this
  have hdeg : (P * H).totalDegree < (q - 1) * Fintype.card (Fin (m + 1)) := by
    refine (totalDegree_mul _ _).trans_lt ?_
    rw [Fintype.card_fin, mul_add, mul_one]
    lia
  have hsum := sum_eval_eq_zero (P * H) hdeg
  have key : ∀ c, ∑ y : Fin m → K, eval (Fin.cons c y : Fin (m + 1) → K) P =
      (affineZeroCount s f (a + c • u) v : K) := by
    intro c
    rw [cast_affineZeroCount]
    simp [P, w, q, eval_bind₁_affineSubst, Fin.sum_univ_succ, add_assoc]
  have hH' : ∀ c (y : Fin m → K), eval (Fin.cons c y : Fin (m + 1) → K) H =
      (if c = 1 then 1 else 0) - (if c = 0 then 1 else 0) := by
    intro c y
    simp only [← sub_eq_zero (a := c) (b := 1), ← one_sub_pow_card_sub_one, H, map_sub, map_pow,
      eval_X, map_one, Fin.cons_zero]
    ring
  rw [← (Fin.consEquiv fun _ ↦ K).sum_comp, Fintype.sum_prod_type] at hsum
  have hsplit : ∀ c : K, ∑ y : Fin m → K, eval (Fin.consEquiv (fun _ ↦ K) (c, y)) (P * H) =
      (affineZeroCount s f (a + c • u) v : K) *
        ((if c = 1 then 1 else 0) - (if c = 0 then 1 else 0)) := fun c ↦ by
    simp only [Fin.consEquiv, Equiv.coe_fn_mk, map_mul, hH']
    rw [← Finset.sum_mul, key]
  simp only [hsplit, mul_sub, mul_ite, mul_one, mul_zero, Finset.sum_sub_distrib,
    Finset.sum_ite_eq', Finset.mem_univ, ite_true, one_smul, zero_smul, add_zero] at hsum
  exact sub_eq_zero.mp hsum

omit [DecidableEq K] in
/-- If a map `F : Z → Q` into a vector space of dimension `r + 1` over `K = 𝔽_q` meets every
line through `0` outside `0`, then `Z` has at least `q^r` elements. -/
theorem pow_le_natCard_of_forall_exists_smul {Q Z : Type*} [AddCommGroup Q] [Module K Q]
    [Finite Z] {r : ℕ} (hQ : Module.finrank K Q = r + 1) (F : Z → Q)
    (hF : ∀ x : Q, x ≠ 0 → ∃ c : K, c ≠ 0 ∧ ∃ z, F z = c • x) :
    Fintype.card K ^ r ≤ Nat.card Z := by
  have : Module.Finite K Q := Module.finite_of_finrank_pos (by lia)
  let b := Module.finBasisOfFinrankEq K Q hQ
  have hx : ∀ w : Fin r → K, b.equivFun.symm (Fin.cons 1 w) ≠ 0 := fun w h ↦ by
    have := congrFun (b.equivFun.symm.injective (h.trans (map_zero _).symm)) 0
    simp at this
  choose c hc z hz using fun w ↦ hF _ (hx w)
  have hinj : Function.Injective z := by
    intro w w' h
    have h1 := congrArg b.equivFun (((hz w).symm.trans (congrArg F h)).trans (hz w'))
    simp only [map_smul, LinearEquiv.apply_symm_apply] at h1
    have h0 : c w = c w' := by simpa using congrFun h1 0
    funext i
    have hi := congrFun h1 i.succ
    simp only [Pi.smul_apply, Fin.cons_succ, smul_eq_mul, h0] at hi
    exact mul_left_cancel₀ (hc w') hi
  calc Fintype.card K ^ r = Nat.card (Fin r → K) := by simp
    _ ≤ Nat.card Z := Nat.card_le_card_of_injective z hinj

omit [Fintype K] [DecidableEq K] in
/-- The quotient of `σ → K` by the span of `m` linearly independent vectors has dimension
`|σ| - m`. -/
theorem finrank_quotient_span {σ : Type*} [Fintype σ] {m : ℕ} {v : Fin m → σ → K}
    (hv : LinearIndependent K v) :
    Module.finrank K ((σ → K) ⧸ Submodule.span K (Set.range v)) = Fintype.card σ - m := by
  have h := Submodule.finrank_quotient_add_finrank (Submodule.span K (Set.range v))
  rw [finrank_span_eq_card hv, Fintype.card_fin, Module.finrank_fintype_fun_eq_card] at h
  lia

variable [Fintype σ] [DecidableEq σ]

/-- If every translate `a + u + span(v)` of an `m`-dimensional affine subspace contains a common
zero of the `fᵢ`, there are at least `q^{n - m}` common zeros. -/
theorem pow_le_card_of_forall_affineZeroCount_ne_zero {s : Finset ι} {f : ι → MvPolynomial σ K}
    {m : ℕ} (a : σ → K) {v : Fin m → σ → K} (hv : LinearIndependent K v)
    (h : ∀ u, affineZeroCount s f (a + u) v ≠ 0) :
    Fintype.card K ^ (Fintype.card σ - m) ≤
      Fintype.card {x : σ → K // ∀ i ∈ s, eval x (f i) = 0} := by
  set W := Submodule.span K (Set.range v)
  let F : {x : σ → K // ∀ i ∈ s, eval x (f i) = 0} → (σ → K) ⧸ W := fun z ↦ W.mkQ (z.1 - a)
  have hF : Function.Surjective F := by
    intro x
    obtain ⟨u, rfl⟩ := W.mkQ_surjective x
    obtain ⟨y, hy⟩ := Finset.card_ne_zero.mp (h u)
    refine ⟨⟨a + u + ∑ j, y j • v j, (Finset.mem_filter.mp hy).2⟩, ?_⟩
    simp only [F, Submodule.mkQ_apply]
    rw [Submodule.Quotient.eq,
      show a + u + ∑ j, y j • v j - a - u = ∑ j, y j • v j by abel]
    exact W.sum_mem fun j _ ↦ W.smul_mem _ (Submodule.subset_span ⟨j, rfl⟩)
  rw [← Nat.card_eq_fintype_card, ← finrank_quotient_span hv, ← Nat.card_eq_fintype_card,
    ← Module.natCard_eq_pow_finrank]
  exact Nat.card_le_card_of_surjective F hF

/-- Let `a + span(v)` be an `m`-dimensional affine subspace, `m < n`, whose zero count is not
divisible by the characteristic, while the zero count of every `(m + 1)`-dimensional affine
subspace `a + span(u, v)` containing it is. Then there are at least `q^{n - m - 1}` common
zeros: every such subspace contains a zero outside `a + span(v)`. -/
theorem pow_le_card_of_forall_cast_affineZeroCount_cons_eq_zero {s : Finset ι}
    {f : ι → MvPolynomial σ K} {m : ℕ} (a : σ → K) {v : Fin m → σ → K}
    (hv : LinearIndependent K v) (hm : m < Fintype.card σ)
    (h0 : (affineZeroCount s f a v : K) ≠ 0)
    (h : ∀ u, u ∉ Submodule.span K (Set.range v) →
      (affineZeroCount s f a (Fin.cons u v : Fin (m + 1) → σ → K) : K) = 0) :
    Fintype.card K ^ (Fintype.card σ - (m + 1)) ≤
      Fintype.card {x : σ → K // ∀ i ∈ s, eval x (f i) = 0} := by
  set W := Submodule.span K (Set.range v)
  have hQ : Module.finrank K ((σ → K) ⧸ W) = Fintype.card σ - (m + 1) + 1 := by
    rw [finrank_quotient_span hv]
    lia
  rw [← Nat.card_eq_fintype_card (α := {x : σ → K // _})]
  refine pow_le_natCard_of_forall_exists_smul hQ
    (fun z : {x : σ → K // ∀ i ∈ s, eval x (f i) = 0} ↦ W.mkQ (z.1 - a)) fun x hx ↦ ?_
  obtain ⟨u, rfl⟩ := W.mkQ_surjective x
  have hu : u ∉ W := fun hu ↦ hx ((Submodule.Quotient.mk_eq_zero W).mpr hu)
  have h1 := h u hu
  rw [cast_affineZeroCount_cons, ← Finset.add_sum_erase _ _ (Finset.mem_univ 0), zero_smul,
    add_zero] at h1
  obtain ⟨c, hc, hc0⟩ : ∃ c ∈ (Finset.univ : Finset K).erase 0,
      (affineZeroCount s f (a + c • u) v : K) ≠ 0 := by
    by_contra! hall
    rw [Finset.sum_eq_zero hall, add_zero] at h1
    exact h0 h1
  have hc0' : affineZeroCount s f (a + c • u) v ≠ 0 := fun h ↦ hc0 (by rw [h, Nat.cast_zero])
  obtain ⟨y, hy⟩ := Finset.card_ne_zero.mp hc0'
  refine ⟨c, Finset.ne_of_mem_erase hc, ⟨a + c • u + ∑ j, y j • v j, (Finset.mem_filter.mp hy).2⟩,
    ?_⟩
  simp only [Submodule.mkQ_apply]
  rw [← Submodule.Quotient.mk_smul, Submodule.Quotient.eq,
    show a + c • u + ∑ j, y j • v j - a - c • u = ∑ j, y j • v j by abel]
  exact W.sum_mem fun j _ ↦ W.smul_mem _ (Submodule.subset_span ⟨j, rfl⟩)

end AffineZeroCount

variable {K σ ι : Type*} [Field K] [Fintype K] [DecidableEq K] [Fintype σ] [DecidableEq σ]

/-- **Chevalley's theorem**: let `f_i`, `i ∈ s`, be polynomials over a finite field in the
variables `σ` whose total degrees add up to less than the number of variables. If all `f_i`
vanish at `0`, they have a common zero other than `0`. See Lidl–Niederreiter,
*Finite Fields*, Corollaries 6.6 and 6.9, pp. 272–273. -/
theorem exists_ne_zero_forall_eval_eq_zero {s : Finset ι} {f : ι → MvPolynomial σ K}
    (h : ∑ i ∈ s, (f i).totalDegree < Fintype.card σ) (h0 : ∀ i ∈ s, eval 0 (f i) = 0) :
    ∃ x : σ → K, x ≠ 0 ∧ ∀ i ∈ s, eval x (f i) = 0 := by
  have hdvd := char_dvd_card_solutions_of_sum_lt (ringChar K) h
  have hp := (CharP.char_is_prime K (ringChar K)).two_le
  let z : {x : σ → K // ∀ i ∈ s, eval x (f i) = 0} := ⟨0, h0⟩
  have hpos : 0 < Fintype.card {x : σ → K // ∀ i ∈ s, eval x (f i) = 0} :=
    Fintype.card_pos_iff.mpr ⟨z⟩
  obtain ⟨y, hy⟩ := Fintype.exists_ne_of_one_lt_card
    (lt_of_lt_of_le (by lia) ((Nat.le_of_dvd hpos hdvd).trans' hp)) z
  exact ⟨y.1, fun h ↦ hy (Subtype.ext h), y.2⟩

/-- **Warning's second theorem**: let `f_i`, `i ∈ s`, be polynomials over `𝔽_q` in `n` variables
with `d = ∑ deg f_i < n`. If they have a common zero, then the number `N` of their common zeros
satisfies `N ≥ q^{n-d}`. See Lidl–Niederreiter, *Finite Fields*, Theorem 6.11, p. 274. -/
theorem card_pow_le_card_solutions {s : Finset ι} {f : ι → MvPolynomial σ K}
    (h : ∑ i ∈ s, (f i).totalDegree < Fintype.card σ)
    (hN : Nonempty {x : σ → K // ∀ i ∈ s, eval x (f i) = 0}) :
    Fintype.card K ^ (Fintype.card σ - ∑ i ∈ s, (f i).totalDegree) ≤
      Fintype.card {x : σ → K // ∀ i ∈ s, eval x (f i) = 0} := by
  classical
  set d := ∑ i ∈ s, (f i).totalDegree
  obtain ⟨⟨x₀, hx₀⟩⟩ := hN
  let good : ℕ → Prop := fun m ↦ ∃ (a : σ → K) (v : Fin m → σ → K),
    LinearIndependent K v ∧ (affineZeroCount s f a v : K) ≠ 0
  have hgood0 : good 0 := ⟨x₀, Fin.elim0, linearIndependent_empty_type, by
    rw [affineZeroCount, Finset.filter_true_of_mem fun y _ ↦ by simpa using hx₀]
    simp⟩
  set m := Nat.findGreatest good d
  obtain ⟨a, v, hv, hav⟩ := Nat.findGreatest_spec (Nat.zero_le d) hgood0
  have hmd : m ≤ d := Nat.findGreatest_le d
  rcases hmd.lt_or_eq with hlt | heq
  · refine (Nat.pow_le_pow_right Fintype.card_pos (by lia)).trans
      (pow_le_card_of_forall_cast_affineZeroCount_cons_eq_zero a hv (by lia) hav fun u hu ↦ ?_)
    by_contra hne
    exact Nat.findGreatest_is_greatest (Nat.lt_succ_self m) hlt
      ⟨a, Fin.cons u v, linearIndependent_finCons.mpr ⟨hv, hu⟩, hne⟩
  · rw [← heq]
    refine pow_le_card_of_forall_affineZeroCount_ne_zero a hv fun u h0 ↦ hav ?_
    rw [← cast_affineZeroCount_add heq.ge a u v, h0, Nat.cast_zero]

section NormForm

variable {F L : Type*} [Field F] [Field L] [Algebra F L]

/-- The matrix of the norm form of a basis `b` of `L` over `F`: its `(j, k)` entry is the linear
form `∑ᵢ Mᵢ(j, k) xᵢ`, where `Mᵢ` is the matrix of multiplication by `bᵢ`. Its determinant is
`N_{L/F}(∑ xᵢ bᵢ)` (`POLY.MvPolynomial.eval_det_normFormMatrix`). -/
noncomputable def normFormMatrix {n : ℕ} (b : Module.Basis (Fin n) F L) :
    Matrix (Fin n) (Fin n) (MvPolynomial (Fin n) F) :=
  fun j k ↦ ∑ i, C (LinearMap.toMatrix b b (Algebra.lmul F L (b i)) j k) * X i

/-- The norm form of a basis of `L` over `F` with `n` elements is homogeneous of degree `n`. -/
theorem isHomogeneous_det_normFormMatrix {n : ℕ} (b : Module.Basis (Fin n) F L) :
    (normFormMatrix b).det.IsHomogeneous n := by
  rw [Matrix.det_apply]
  refine IsHomogeneous.sum _ _ _ fun σ _ ↦ ?_
  rw [Units.smul_def, zsmul_eq_mul, ← map_intCast (C (σ := Fin n) (R := F))]
  have := IsHomogeneous.prod Finset.univ (fun i ↦ normFormMatrix b (σ i) i) (fun _ ↦ 1)
    fun i _ ↦ IsHomogeneous.sum _ _ _ fun k _ ↦ isHomogeneous_C_mul_X _ _
  have h2 := this.C_mul (((Equiv.Perm.sign σ : ℤ)) : F)
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, mul_one] at h2
  exact h2

/-- The norm form of a basis `b` evaluates to the norm: `N(x) = N_{L/F}(∑ xᵢ bᵢ)`. -/
theorem eval_det_normFormMatrix {n : ℕ} (b : Module.Basis (Fin n) F L) (x : Fin n → F) :
    eval x (normFormMatrix b).det = Algebra.norm F (∑ i, x i • b i) := by
  rw [RingHom.map_det, Algebra.norm_apply, ← LinearMap.det_toMatrix b]
  congr 1
  ext j k
  simp only [RingHom.mapMatrix_apply, Matrix.map_apply, normFormMatrix, map_sum, map_mul,
    eval_C, eval_X]
  simp only [map_smul, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, mul_comm]

end NormForm

omit [DecidableEq K] in
/-- **Sharpness of `d < n`**: for every `n ≥ 1` there is a homogeneous polynomial of degree
`n` in `n` variables over `𝔽_q` (the norm form of `𝔽_{q^n}` over `𝔽_q` in a basis) whose only
zero is `0`. Its number of zeros is `1`, which the characteristic does not divide.
See Lidl–Niederreiter, *Finite Fields*, Example 6.7, pp. 272–273. -/
theorem exists_isHomogeneous_eval_eq_zero_iff {n : ℕ} (hn : 1 ≤ n) :
    ∃ f : MvPolynomial (Fin n) K, f.IsHomogeneous n ∧ f.totalDegree = n ∧
      ∀ x : Fin n → K, eval x f = 0 ↔ x = 0 := by
  have := Fact.mk (CharP.char_is_prime K (ringChar K))
  have : NeZero n := ⟨by lia⟩
  let b : Module.Basis (Fin n) K (FiniteField.Extension K (ringChar K) n) :=
    Module.finBasisOfFinrankEq K _ (FiniteField.finrank_extension K (ringChar K) n)
  have key : ∀ x, eval x (normFormMatrix b).det = 0 ↔ x = 0 := by
    intro x
    rw [eval_det_normFormMatrix, Algebra.norm_eq_zero_iff]
    constructor
    · intro h
      exact funext (Fintype.linearIndependent_iff.mp b.linearIndependent x h)
    · rintro rfl
      simp
  have hne : (normFormMatrix b).det ≠ 0 := by
    intro h
    have h1 := (key (Pi.single ⟨0, by lia⟩ 1)).mp (by rw [h, map_zero])
    have h2 := congrFun h1 ⟨0, by lia⟩
    simp at h2
  exact ⟨_, isHomogeneous_det_normFormMatrix b,
    (isHomogeneous_det_normFormMatrix b).totalDegree hne, key⟩

end MvPolynomial

end POLY
