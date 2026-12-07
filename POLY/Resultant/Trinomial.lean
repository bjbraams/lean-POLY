/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import Mathlib.FieldTheory.IsAlgClosed.Basic
public import Mathlib.RingTheory.Polynomial.Resultant.Basic
import Mathlib.RingTheory.RootsOfUnity.AlgebraicallyClosed
import TauCeti.RingTheory.Polynomial.Resultant.Discriminant

/-!
# The discriminant of a trinomial

For `0 < k < n`, `d = gcd(n, k)`, `n = n₁ d` and `k = k₁ d`, Swan's formula
`Disc(Xⁿ + a Xᵏ + b) = (-1)^(n(n-1)/2) b^(k-1)
  [n^n₁ b^(n₁-k₁) + (-1)^(n₁+1) (n-k)^(n₁-k₁) k^k₁ a^n₁]^d`
holds as an identity of integer polynomials in `a, b`, hence for `a, b` in every commutative
ring (synopsis item 4.8). Its special case `k = 1` is
`Disc(Xⁿ + a X + b) = (-1)^(n(n-1)/2) [nⁿ b^(n-1) + (-1)^(n+1) (n-1)^(n-1) aⁿ]`.
The discriminant is Mathlib's `Polynomial.discr`.

## Main results

* `POLY.Polynomial.discr_X_pow_add_C_mul_X_pow_add_C`: Swan's formula.
* `POLY.Polynomial.discr_X_pow_add_C_mul_X_add_C`: the case `k = 1`.
* `POLY.Polynomial.discr_X_pow_add_C_mul_X_pow_add_C_of_isAlgClosed`: Swan's formula over an
  algebraically closed field of characteristic zero with `a b ≠ 0`, from which the general case
  follows by specializing the universal trinomial over `ℤ[a, b]`.
* `POLY.Polynomial.prod_nthRoots_pow_add`: the product of `βⁿ + s` over the `k`-th roots `β` of
  `γ`, the binomial product on which the formula rests.

## Implementation notes

The proof follows Swan's argument. Over an algebraically closed field of characteristic zero, the
discriminant of the monic trinomial `f` is `(-1)^(n(n-1)/2) ∏ f'(α)` over its roots
(`Polynomial.Monic.prod_roots_eval_derivative`, from TauCeti). At a root, `α f'(α) =
-((n-k) a αᵏ + n b)`, and `∏ α = (-1)ⁿ b`, so `b ∏ f'(α)` is a product of the binomial
`(n-k) a Xᵏ + n b` over the roots of `f`. Exchanging the roles of the two polynomials turns it into
a product of `f` over the `k`-th roots of `γ = -n b / ((n-k) a)`, which a primitive `k`-th root of
unity evaluates. The universal identity over `ℤ[a, b]` follows by embedding `ℤ[a, b]` into the
algebraic closure of its fraction field, and the general case by specialization along
`Polynomial.Monic.discr_map` (TauCeti).

## References

* V. V. Prasolov, *Polynomials*, Exercises 1.3.10–1.3.11, p. 26.
* I. M. Gelfand, M. M. Kapranov, A. V. Zelevinsky, *Discriminants, Resultants, and
  Multidimensional Determinants*, Ch. 12, (1.33)–(1.37), pp. 405–406 (with their sign
  convention).
* R. G. Swan, *Factorization of polynomials over finite fields*, Pacific J. Math. 12 (1962),
  1099–1106, Theorem 2.
-/

public section

open Finset Polynomial

namespace POLY

/-- If `ωᵐ = 1`, then a product of values `φ (ωⁱ)` over `i < m d` is the `d`-th power of the
product over `i < m`. -/
theorem prod_range_mul_eq_pow_of_pow_eq_one {M R : Type*} [CommMonoid M] [Monoid R]
    (φ : R → M) {ω : R} {m : ℕ} (hω : ω ^ m = 1) (d : ℕ) :
    ∏ i ∈ range (m * d), φ (ω ^ i) = (∏ i ∈ range m, φ (ω ^ i)) ^ d := by
  induction d with
  | zero => simp
  | succ d ih =>
    rw [Nat.mul_succ, prod_range_add, ih, pow_succ]
    congr 1
    refine prod_congr rfl fun i _ ↦ ?_
    rw [pow_add, pow_mul, hω, one_pow, one_mul]

namespace Polynomial

/-- For `k < n`, the trinomial `Xⁿ + a Xᵏ + b` is monic. -/
theorem monic_X_pow_add_C_mul_X_pow_add_C {R : Type*} [CommRing R] {n k : ℕ} (hkn : k < n)
    (a b : R) : (X ^ n + C a * X ^ k + C b).Monic := by
  nontriviality R
  rw [add_assoc]
  refine monic_X_pow_add (lt_of_le_of_lt (b := (k : WithBot ℕ)) (by compute_degree!) ?_)
  exact_mod_cast hkn

/-- For `k < n`, the trinomial `Xⁿ + a Xᵏ + b` over a nontrivial ring has degree `n`. -/
theorem natDegree_X_pow_add_C_mul_X_pow_add_C {R : Type*} [CommRing R] [Nontrivial R] {n k : ℕ}
    (hkn : k < n) (a b : R) : (X ^ n + C a * X ^ k + C b).natDegree = n := by
  have hlt : (C a * X ^ k + C b).degree < (X ^ n : R[X]).degree :=
    lt_of_le_of_lt (b := (k : WithBot ℕ)) (by compute_degree!)
      (by rw [degree_X_pow]; exact_mod_cast hkn)
  rw [add_assoc, natDegree_add_eq_left_of_degree_lt hlt, natDegree_X_pow]

/-- For `0 < k < n` and a root `α` of `f = Xⁿ + a Xᵏ + b` over a commutative ring,
`α f'(α) = -((n - k) a αᵏ + n b)`. -/
theorem mul_eval_derivative_of_eval_eq_zero {R : Type*} [CommRing R] {n k : ℕ} (hk : 0 < k)
    (hkn : k < n) {a b α : R} (hα : eval α (X ^ n + C a * X ^ k + C b) = 0) :
    α * eval α (derivative (X ^ n + C a * X ^ k + C b)) =
      -(((n - k : ℕ) : R) * a * α ^ k + n * b) := by
  have hr : α ^ n + a * α ^ k + b = 0 := by simpa using hα
  have en : α ^ n = α * α ^ (n - 1) := by rw [← pow_succ', Nat.sub_add_cancel (by omega)]
  have ek : α ^ k = α * α ^ (k - 1) := by rw [← pow_succ', Nat.sub_add_cancel hk]
  have hnk : ((n - k : ℕ) : R) = n - k := Nat.cast_sub hkn.le
  simp only [derivative_add, derivative_X_pow, derivative_mul, derivative_C, zero_mul, zero_add,
    add_zero, eval_add, eval_mul, eval_C, eval_pow, eval_X]
  linear_combination (n : R) * hr - (n : R) * en - a * k * ek + a * α ^ k * hnk

/-- For monic polynomials `f` and `g` over a domain that both split, the product of `g` over the
roots of `f` is `(-1)^(deg f · deg g)` times the product of `f` over the roots of `g`. -/
theorem prod_roots_map_eval_eq_neg_one_pow_mul {R : Type*} [CommRing R] [IsDomain R]
    {f g : R[X]} (hf : f.Monic) (hg : g.Monic) (hfs : f.Splits) (hgs : g.Splits) :
    (f.roots.map g.eval).prod =
      (-1) ^ (f.natDegree * g.natDegree) * (g.roots.map f.eval).prod := by
  rw [← map_sub_sprod_roots_eq_prod_map_eval _ g hg hgs,
    map_sub_roots_sprod_eq_prod_map_eval _ f hf hfs, ← hfs.natDegree_eq_card_roots,
    ← hgs.natDegree_eq_card_roots, mul_comm g.natDegree]

variable {K : Type*} [Field K] [IsAlgClosed K]

/-- Over an algebraically closed field, for `l > 0`, the product of `δ + s` over the `l`-th roots
`δ` of `x` is `(-1)^l ((-s)^l - x)`. -/
theorem prod_nthRoots_add {l : ℕ} (hl : 0 < l) (x s : K) :
    ((nthRoots l x).map (· + s)).prod = (-1) ^ l * ((-s) ^ l - x) := by
  have hm : (X ^ l - C x).Monic := monic_X_pow_sub_C x hl.ne'
  have hs := IsAlgClosed.splits (X ^ l - C x)
  have hcard : Multiset.card (nthRoots l x) = l := by
    rw [nthRoots, ← hs.natDegree_eq_card_roots, natDegree_X_pow_sub_C]
  have he := hs.eval_eq_prod_roots_of_monic hm (-s)
  rw [← nthRoots] at he
  have hneg : (nthRoots l x).map (fun δ ↦ -s - δ) = ((nthRoots l x).map (· + s)).map Neg.neg := by
    rw [Multiset.map_map]
    exact Multiset.map_congr rfl fun _ _ ↦ by simp only [Function.comp_apply]; ring
  rw [hneg, Multiset.prod_map_neg, Multiset.card_map, hcard] at he
  simp only [eval_sub, eval_pow, eval_X, eval_C] at he
  rw [he, ← mul_assoc, ← pow_add, ← two_mul, pow_mul, neg_one_sq, one_pow, one_mul]

variable [CharZero K]

/-- **The binomial product.** Over an algebraically closed field of characteristic zero, let
`n = d n₁` and `k = d k₁` with `d, k₁ > 0` and `n₁, k₁` coprime. Then the product of `βⁿ + s`
over the `k`-th roots `β` of `γ` is `((-1)^k₁ ((-s)^k₁ - γ^n₁))^d`. -/
theorem prod_nthRoots_pow_add {n k d n₁ k₁ : ℕ} (hn : n = d * n₁) (hk : k = d * k₁)
    (hd : 0 < d) (hk₁ : 0 < k₁) (hcop : n₁.Coprime k₁) (γ s : K) :
    ((nthRoots k γ).map fun β ↦ β ^ n + s).prod = ((-1) ^ k₁ * ((-s) ^ k₁ - γ ^ n₁)) ^ d := by
  have hk0 : 0 < k := hk ▸ Nat.mul_pos hd hk₁
  have : NeZero (k : K) := ⟨Nat.cast_ne_zero.2 hk0.ne'⟩
  obtain ⟨ζ, hζ⟩ := HasEnoughRootsOfUnity.exists_isPrimitiveRoot K k
  obtain ⟨α, hα⟩ := IsAlgClosed.exists_pow_nat_eq γ hk0
  have hgcd : k.gcd n = d := by
    rw [hk, hn, Nat.gcd_mul_left, Nat.Coprime.gcd_eq_one hcop.symm, mul_one]
  have hω : IsPrimitiveRoot (ζ ^ n) k₁ := by
    have := hζ.pow_div_gcd n (by omega)
    rwa [hgcd, hk, Nat.mul_div_cancel_left _ hd] at this
  have hA : (α ^ n) ^ k₁ = γ ^ n₁ := by
    rw [← hα, ← pow_mul, ← pow_mul, hn, hk]; ring_nf
  rw [hζ.nthRoots_eq hα, Multiset.map_map, ← prod_nthRoots_add hk₁, hω.nthRoots_eq hA,
    Multiset.map_map, ← Finset.range_val, Finset.prod_map_val,
    ← Finset.range_val, Finset.prod_map_val, hk, mul_comm d]
  simp only [Function.comp_apply]
  rw [← prod_range_mul_eq_pow_of_pow_eq_one (fun x ↦ x * α ^ n + s) hω.pow_eq_one d]
  refine prod_congr rfl fun i _ ↦ ?_
  rw [mul_pow, ← pow_mul, ← pow_mul, mul_comm i n]


/-- Over an algebraically closed field of characteristic zero, for `0 < k < n` and `a ≠ 0`, with
`c = (n - k) a`, `b` times the product of `f'` over the roots of `f = Xⁿ + a Xᵏ + b` is `cⁿ`
times the product of `Xᵏ - γ`, `γ = -n b / c`, over the same roots. -/
theorem mul_prod_roots_eval_derivative {n k : ℕ} (hk : 0 < k) (hkn : k < n) {a : K}
    (ha : a ≠ 0) (b : K) :
    b * ((X ^ n + C a * X ^ k + C b).roots.map
        fun α ↦ eval α (derivative (X ^ n + C a * X ^ k + C b))).prod =
      (((n - k : ℕ) : K) * a) ^ n * ((X ^ n + C a * X ^ k + C b).roots.map
        fun α ↦ eval α (X ^ k - C (-(n * b) / (((n - k : ℕ) : K) * a)))).prod := by
  obtain ⟨f, hf_def⟩ : ∃ f : K[X], f = X ^ n + C a * X ^ k + C b := ⟨_, rfl⟩
  obtain ⟨c, hc_def⟩ : ∃ c : K, c = ((n - k : ℕ) : K) * a := ⟨_, rfl⟩
  obtain ⟨γ, hγ_def⟩ : ∃ γ : K, γ = -(n * b) / c := ⟨_, rfl⟩
  rw [← hf_def, ← hc_def, ← hγ_def]
  have hmon : f.Monic := hf_def ▸ monic_X_pow_add_C_mul_X_pow_add_C hkn a b
  have hdeg : f.natDegree = n := hf_def ▸ natDegree_X_pow_add_C_mul_X_pow_add_C hkn a b
  have hs := IsAlgClosed.splits f
  have hcard : Multiset.card f.roots = n := by rw [← hs.natDegree_eq_card_roots, hdeg]
  have hc : c ≠ 0 := hc_def ▸ mul_ne_zero (Nat.cast_ne_zero.2 (by omega)) ha
  have hcγ : c * γ = -(n * b) := by rw [hγ_def]; field_simp
  have h2 : f.roots.prod = (-1) ^ n * b := by
    have := hs.coeff_zero_eq_prod_roots_of_monic hmon
    have hcoeff : f.coeff 0 = b := by
      simp only [hf_def, coeff_add, coeff_X_pow, coeff_C_mul, coeff_C_zero,
        ite_eq_right (by omega : ¬0 = n), ite_eq_right (by omega : ¬0 = k), mul_zero, zero_add]
    rw [hdeg, hcoeff] at this
    rw [this, ← mul_assoc, ← pow_add, ← two_mul, pow_mul, neg_one_sq, one_pow, one_mul]
  have h3 (α : K) (hα : α ∈ f.roots) :
      α * eval α (derivative f) = -(c * eval α (X ^ k - C γ)) := by
    have hr := ((mem_roots hmon.ne_zero).1 hα).eq_zero
    rw [hf_def] at hr ⊢
    rw [mul_eval_derivative_of_eval_eq_zero hk hkn hr]
    simp only [eval_sub, eval_pow, eval_X, eval_C]
    linear_combination α ^ k * hc_def - hcγ
  have h4 : f.roots.prod * (f.roots.map fun α ↦ eval α (derivative f)).prod =
      (-1) ^ n * c ^ n * (f.roots.map fun α ↦ eval α (X ^ k - C γ)).prod := by
    calc _ = (f.roots.map fun α ↦ α * eval α (derivative f)).prod := by
          rw [Multiset.prod_map_mul, Multiset.map_id']
      _ = (f.roots.map fun α ↦ -(c * eval α (X ^ k - C γ))).prod :=
          congrArg _ (Multiset.map_congr rfl h3)
      _ = _ := by
          simp_rw [← neg_mul]
          rw [Multiset.prod_map_mul, Multiset.map_const', Multiset.prod_replicate, hcard, neg_pow]
  rw [h2] at h4
  refine mul_left_cancel₀ (pow_ne_zero n (neg_ne_zero.2 (one_ne_zero (α := K)))) ?_
  linear_combination h4

/-- The sign exponent of Swan's computation is even: for coprime `n₁, k₁`,
`(k₁ d n₁ + k₁ + n₁ + 1) d` is even. -/
private theorem even_swan_sign {n₁ k₁ : ℕ} (d : ℕ) (hcop : n₁.Coprime k₁) :
    Even ((k₁ * d * n₁ + k₁ + n₁ + 1) * d) := by
  rcases Nat.even_or_odd d with hd | hd
  · exact hd.mul_left _
  refine Even.mul_right ?_ _
  have h : ¬(Even n₁ ∧ Even k₁) := fun ⟨h₁, h₂⟩ ↦ Nat.not_coprime_of_dvd_of_dvd (by norm_num)
    (even_iff_two_dvd.1 h₁) (even_iff_two_dvd.1 h₂) hcop
  rw [← Nat.not_even_iff_odd] at hd
  simp only [Nat.even_add, Nat.even_mul, Nat.even_add_one]
  tauto

omit [IsAlgClosed K] in
/-- The closing field identity of Swan's computation, with `c = (n - k) a` and
`γ = -n b / c`. -/
private theorem swan_identity {n k d n₁ k₁ : ℕ} (hn : n = d * n₁) (hk : k = d * k₁) (hkn : k < n)
    (hcop : n₁.Coprime k₁) {a b : K} (ha : a ≠ 0) :
    (((n - k : ℕ) : K) * a) ^ n * ((-1) ^ (k * n) * ((-1) ^ k₁ *
      ((-(a * (-(n * b) / (((n - k : ℕ) : K) * a)) + b)) ^ k₁ -
        (-(n * b) / (((n - k : ℕ) : K) * a)) ^ n₁)) ^ d) =
      b ^ k * ((n : K) ^ n₁ * b ^ (n₁ - k₁) + (-1) ^ (n₁ + 1) * ((n - k : ℕ) : K) ^ (n₁ - k₁) *
        (k : K) ^ k₁ * a ^ n₁) ^ d := by
  have hpar := even_swan_sign d hcop
  have hnk : ((n - k : ℕ) : K) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
  have hnk' : ((n - k : ℕ) : K) = n - k := Nat.cast_sub hkn.le
  obtain ⟨c, hc_def⟩ : ∃ c, c = ((n - k : ℕ) : K) * a := ⟨_, rfl⟩
  obtain ⟨γ, hγ_def⟩ : ∃ γ, γ = -(n * b) / c := ⟨_, rfl⟩
  rw [← hc_def, ← hγ_def]
  obtain ⟨y, hy⟩ : ∃ y, y = -(a * γ + b) := ⟨_, rfl⟩
  rw [← hy]
  have hc : c ≠ 0 := hc_def ▸ mul_ne_zero hnk ha
  have hcγ : c * γ = -(n * b) := by rw [hγ_def]; field_simp
  have hcs : c * y = k * a * b := by
    rw [hy]; linear_combination (-a) * hcγ - a * b * hnk' - b * hc_def
  obtain ⟨j, hj⟩ : ∃ j, n₁ = k₁ + j :=
    ⟨n₁ - k₁, by have := Nat.lt_of_mul_lt_mul_left (hk ▸ hn ▸ hkn); omega⟩
  have hsub : n₁ - k₁ = j := by omega
  have hY : c ^ n₁ * (y ^ k₁ - γ ^ n₁) =
      ((n - k : ℕ) : K) ^ j * (k : K) ^ k₁ * a ^ n₁ * b ^ k₁ -
        (-1) ^ n₁ * (n : K) ^ n₁ * b ^ n₁ := by
    have h1 : c ^ n₁ * (y ^ k₁ - γ ^ n₁) = c ^ j * (c * y) ^ k₁ - (c * γ) ^ n₁ := by
      rw [hj, mul_pow, mul_pow, pow_add]; ring
    rw [h1, hcs, hcγ, hc_def, hj]
    ring
  have hsq : ((-1 : K) ^ n₁) ^ 2 = 1 := by rw [← pow_mul, mul_comm, pow_mul, neg_one_sq, one_pow]
  have e1 : c ^ n = (c ^ n₁) ^ d := by rw [hn, mul_comm, pow_mul]
  have e2 : (-1 : K) ^ (k * n) = ((-1) ^ (k₁ * d * n₁)) ^ d := by
    rw [← pow_mul, hk, hn]; ring_nf
  have e3 : b ^ k = (b ^ k₁) ^ d := by rw [hk, mul_comm, pow_mul]
  have key : c ^ n₁ * ((-1) ^ (k₁ * d * n₁) * ((-1) ^ k₁ * (y ^ k₁ - γ ^ n₁))) =
      (-1) ^ (k₁ * d * n₁ + k₁ + n₁ + 1) * (b ^ k₁ * ((n : K) ^ n₁ * b ^ (n₁ - k₁) +
        (-1) ^ (n₁ + 1) * ((n - k : ℕ) : K) ^ (n₁ - k₁) * (k : K) ^ k₁ * a ^ n₁)) := by
    rw [hsub]
    subst hj
    linear_combination (-1 : K) ^ (k₁ * d * (k₁ + j)) * (-1) ^ k₁ * hY -
      (-1 : K) ^ (k₁ * d * (k₁ + j)) * (-1) ^ k₁ * ((n - k : ℕ) : K) ^ j * (k : K) ^ k₁ *
        a ^ (k₁ + j) *
        b ^ k₁ * hsq
  rw [e1, e2, e3, ← mul_pow, ← mul_pow, ← mul_pow, key, mul_pow, ← pow_mul, hpar.neg_one_pow,
    one_mul]


/-- **Swan's formula over an algebraically closed field.** Over an algebraically closed field of
characteristic zero, let `n = d n₁` and `k = d k₁` with `d, k₁ > 0`, `k < n`, `n₁, k₁` coprime,
and let `a, b ≠ 0`. Then `Disc(Xⁿ + a Xᵏ + b) = (-1)^(n(n-1)/2) b^(k-1)
  [n^n₁ b^(n₁-k₁) + (-1)^(n₁+1) (n-k)^(n₁-k₁) k^k₁ a^n₁]^d`. -/
theorem discr_X_pow_add_C_mul_X_pow_add_C_of_isAlgClosed {n k d n₁ k₁ : ℕ} (hn : n = d * n₁)
    (hk : k = d * k₁) (hd : 0 < d) (hk₁ : 0 < k₁) (hkn : k < n) (hcop : n₁.Coprime k₁)
    {a b : K} (ha : a ≠ 0) (hb : b ≠ 0) :
    discr (X ^ n + C a * X ^ k + C b) =
      (-1) ^ (n * (n - 1) / 2) * b ^ (k - 1) *
        ((n : K) ^ n₁ * b ^ (n₁ - k₁) + (-1) ^ (n₁ + 1) * ((n - k : ℕ) : K) ^ (n₁ - k₁) *
          (k : K) ^ k₁ * a ^ n₁) ^ d := by
  have hk0 : 0 < k := hk ▸ Nat.mul_pos hd hk₁
  have hT := mul_prod_roots_eval_derivative hk0 hkn ha b
  obtain ⟨f, hf_def⟩ : ∃ f : K[X], f = X ^ n + C a * X ^ k + C b := ⟨_, rfl⟩
  obtain ⟨γ, hγ_def⟩ : ∃ γ : K, γ = -(n * b) / (((n - k : ℕ) : K) * a) := ⟨_, rfl⟩
  rw [← hf_def, ← hγ_def] at hT
  rw [← hf_def]
  have hmon : f.Monic := hf_def ▸ monic_X_pow_add_C_mul_X_pow_add_C hkn a b
  have hdeg : f.natDegree = n := hf_def ▸ natDegree_X_pow_add_C_mul_X_pow_add_C hkn a b
  have hs := IsAlgClosed.splits f
  have h1 := hmon.prod_roots_eval_derivative hs
  rw [hdeg] at h1
  have h5 := prod_roots_map_eval_eq_neg_one_pow_mul hmon (monic_X_pow_sub_C γ hk0.ne') hs
    (IsAlgClosed.splits _)
  rw [hdeg, natDegree_X_pow_sub_C, ← nthRoots] at h5
  have h6 : ((nthRoots k γ).map f.eval).prod =
      ((nthRoots k γ).map fun β ↦ β ^ n + (a * γ + b)).prod := by
    refine congrArg _ (Multiset.map_congr rfl fun β hβ ↦ ?_)
    rw [mem_nthRoots hk0] at hβ
    simp [hf_def, hβ, add_assoc]
  rw [h6, prod_nthRoots_pow_add hn hk hd hk₁ hcop] at h5
  have halg := swan_identity (K := K) hn hk hkn hcop (b := b) ha
  rw [← hγ_def] at halg
  have hP : b * (f.roots.map fun α ↦ eval α (derivative f)).prod =
      b * (b ^ (k - 1) * ((n : K) ^ n₁ * b ^ (n₁ - k₁) + (-1) ^ (n₁ + 1) *
        ((n - k : ℕ) : K) ^ (n₁ - k₁) * (k : K) ^ k₁ * a ^ n₁) ^ d) := by
    rw [hT, h5, mul_comm n k, halg, ← mul_assoc, ← pow_succ', Nat.sub_add_cancel hk0]
  have hS : ((-1 : K) ^ (n * (n - 1) / 2)) ^ 2 = 1 := by
    rw [← pow_mul, mul_comm, pow_mul, neg_one_sq, one_pow]
  linear_combination (-1 : K) ^ (n * (n - 1) / 2) * mul_left_cancel₀ hb hP -
    (-1 : K) ^ (n * (n - 1) / 2) * h1 - f.discr * hS

/-- **Swan's formula for the discriminant of a trinomial.** For `0 < k < n`, with
`d = gcd(n, k)`, `n₁ = n / d` and `k₁ = k / d`, and for `a, b` in any commutative ring,
`Disc(Xⁿ + a Xᵏ + b) = (-1)^(n(n-1)/2) b^(k-1)
  [n^n₁ b^(n₁-k₁) + (-1)^(n₁+1) (n-k)^(n₁-k₁) k^k₁ a^n₁]^d`.
(Prasolov, Exercise 1.3.11, p. 26; Gelfand–Kapranov–Zelevinsky, (1.33)–(1.37), pp. 405–406.) -/
theorem discr_X_pow_add_C_mul_X_pow_add_C {R : Type*} [CommRing R] {n k : ℕ} (hk : 0 < k)
    (hkn : k < n) (a b : R) :
    discr (X ^ n + C a * X ^ k + C b) =
      (-1) ^ (n * (n - 1) / 2) * b ^ (k - 1) *
        ((n : R) ^ (n / n.gcd k) * b ^ (n / n.gcd k - k / n.gcd k) +
          (-1) ^ (n / n.gcd k + 1) * ((n - k : ℕ) : R) ^ (n / n.gcd k - k / n.gcd k) *
            (k : R) ^ (k / n.gcd k) * a ^ (n / n.gcd k)) ^ n.gcd k := by
  have hd : 0 < n.gcd k := Nat.gcd_pos_of_pos_right n hk
  have hn : n = n.gcd k * (n / n.gcd k) := (Nat.mul_div_cancel' (Nat.gcd_dvd_left n k)).symm
  have hk' : k = n.gcd k * (k / n.gcd k) := (Nat.mul_div_cancel' (Nat.gcd_dvd_right n k)).symm
  have hk₁ : 0 < k / n.gcd k := Nat.div_pos (Nat.le_of_dvd hk (Nat.gcd_dvd_right n k)) hd
  have hcop : (n / n.gcd k).Coprime (k / n.gcd k) := Nat.coprime_div_gcd_div_gcd hd
  let A := MvPolynomial (Fin 2) ℤ
  let F := FractionRing A
  let ι : A →+* AlgebraicClosure F := (algebraMap F (AlgebraicClosure F)).comp (algebraMap A F)
  have hι : Function.Injective ι :=
    (algebraMap F (AlgebraicClosure F)).injective.comp (IsFractionRing.injective A F)
  have hX (i : Fin 2) : ι (MvPolynomial.X i) ≠ 0 :=
    (map_ne_zero_iff ι hι).2 (MvPolynomial.X_ne_zero i)
  have hA : discr (X ^ n + C (MvPolynomial.X 0) * X ^ k + C (MvPolynomial.X 1) : A[X]) =
      (-1) ^ (n * (n - 1) / 2) * MvPolynomial.X 1 ^ (k - 1) *
        ((n : A) ^ (n / n.gcd k) * MvPolynomial.X 1 ^ (n / n.gcd k - k / n.gcd k) +
          (-1) ^ (n / n.gcd k + 1) * ((n - k : ℕ) : A) ^ (n / n.gcd k - k / n.gcd k) *
            (k : A) ^ (k / n.gcd k) * MvPolynomial.X 0 ^ (n / n.gcd k)) ^ n.gcd k := by
    apply hι
    rw [← (monic_X_pow_add_C_mul_X_pow_add_C hkn _ _).discr_map ι]
    simp only [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_pow, map_X, map_C]
    rw [discr_X_pow_add_C_mul_X_pow_add_C_of_isAlgClosed hn hk' hd hk₁ hkn hcop (hX 0) (hX 1)]
    simp only [map_mul, map_pow, map_add, map_neg, map_one, map_natCast]
  let φ : A →+* R := MvPolynomial.eval₂Hom (Int.castRingHom R) ![a, b]
  have hφ0 : φ (MvPolynomial.X 0) = a := MvPolynomial.eval₂Hom_X' _ _ _
  have hφ1 : φ (MvPolynomial.X 1) = b := MvPolynomial.eval₂Hom_X' _ _ _
  have hφ : (X ^ n + C a * X ^ k + C b : R[X]) =
      (X ^ n + C (MvPolynomial.X 0) * X ^ k + C (MvPolynomial.X 1) : A[X]).map φ := by
    simp only [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_pow, map_X, map_C, hφ0, hφ1]
  rw [hφ, (monic_X_pow_add_C_mul_X_pow_add_C hkn _ _).discr_map φ, hA]
  simp only [map_mul, map_pow, map_add, map_neg, map_one, map_natCast, hφ0, hφ1]

/-- **Discriminant of `Xⁿ + aX + b`.** For `n ≥ 2` and `a, b` in any commutative ring,
`Disc(Xⁿ + a X + b) = (-1)^(n(n-1)/2) [nⁿ b^(n-1) + (-1)^(n+1) (n-1)^(n-1) aⁿ]`.
(Prasolov, Exercise 1.3.10, p. 26.) -/
theorem discr_X_pow_add_C_mul_X_add_C {R : Type*} [CommRing R] {n : ℕ} (hn : 2 ≤ n) (a b : R) :
    discr (X ^ n + C a * X + C b) =
      (-1) ^ (n * (n - 1) / 2) *
        ((n : R) ^ n * b ^ (n - 1) + (-1) ^ (n + 1) * ((n - 1 : ℕ) : R) ^ (n - 1) * a ^ n) := by
  have h := discr_X_pow_add_C_mul_X_pow_add_C (n := n) (k := 1) one_pos (by omega) a b
  simpa using h

end Polynomial

end POLY
