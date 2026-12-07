/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import Mathlib.FieldTheory.Finite.Basic
public import Mathlib.NumberTheory.PrimeCounting
public import Mathlib.RingTheory.Polynomial.Content
public import Mathlib.RingTheory.Polynomial.Resultant.Basic
public import Mathlib.RingTheory.Polynomial.UniqueFactorization
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import TauCeti.NumberTheory.Multiquadratic.Galois.Basic
import Mathlib.FieldTheory.Finite.Extension
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
import POLY.FactorizationAlgorithms.Basic
import POLY.FactorizationAlgorithms.FactorBound
import POLY.FactorizationAlgorithms.Recombination
import TauCeti.NumberTheory.Multiquadratic.Prime.GaloisGroup

/-!
# The Zassenhaus method and Swinnerton-Dyer polynomials

The Zassenhaus method factors a primitive squarefree `f ∈ ℤ[x]` by factoring it modulo a prime
`p`, lifting the factors to a modulus `p^l` that exceeds twice `|lc(f)|` times a bound for the
coefficients of the factors of `f`, and testing products of subsets of the lifted factors. This
file states the correctness of the recombination step, and defines the Swinnerton-Dyer
polynomials with their properties, which show that the number of subsets to test can be
exponential in `deg f` (synopsis item 10.7).

The bound used for the coefficients of a factor of `f` is `2^{deg f} ‖f‖₂` from the
Landau–Mignotte bound `L(g) ≤ 2^{deg g} ‖f‖₂`. Correctness of recombination combines this bound
with the uniqueness of Hensel lifting (`POLY.Polynomial.exists_finset_C_pow_dvd`): for a factor
`f = g q` the lifted product `lc(f) ∏_{i ∈ S} uᵢ` is congruent to `lc(q) g`, whose coefficients are
smaller than `p^l / 2`.

The Swinnerton-Dyer polynomial `S_k = ∏_{ε ∈ {±1}^k} (x + ε₁√p₁ + ⋯ + ε_k√p_k)`, `pᵢ` the
`i`-th prime, is defined here intrinsically in `ℤ[x]` by `S₀ = x` and
`S_{k+1}(x) = Res_y(y² - p_{k+1}, S_k(x + y)) = S_k(x + √p_{k+1}) S_k(x - √p_{k+1})`.
Irreducibility over `ℚ` uses the Galois theory of `ℚ(√p₁, …, √p_k)` from TauCeti: the group
has order `2^k` (`TauCeti.Multiquadratic.card_aut_adjoin_sqrt_primes`), each automorphism
changes the signs of the generators (`TauCeti.Multiquadratic.aut_gen_eq_self_or_eq_neg`) and is
determined by these signs (`TauCeti.Multiquadratic.signPattern_injective`). Only the identity fixes
`√p₁ + ⋯ + √p_k`, which therefore has `2^k` conjugates, and its minimal polynomial is `S_k`.

## Main definitions

* `POLY.Polynomial.balancedMod M f`: the coefficients of `f` reduced to the balanced residue
  system modulo `M` (`Int.bmod`).
* `POLY.Polynomial.swinnertonDyer k`: the Swinnerton-Dyer polynomial `S_k`.

## Main results

* `POLY.Polynomial.balancedMod_eq_of_dvd_sub`: a polynomial with small coefficients is recovered
  from its residues by balanced reduction.
* `POLY.Polynomial.two_mul_abs_mul_coeff_lt`: the coefficients of `lc(q) g` for a factorization
  `f = g q` lie below half the Zassenhaus modulus.
* `POLY.Polynomial.exists_finset_associated_primPart_balancedMod`: every divisor of `f` is, up
  to sign, the primitive part of the balanced reduction of `lc(f)` times the product of a subset
  of the lifted factors.
* `POLY.Polynomial.map_swinnertonDyer_real`: `S_k` is the product over sign vectors.
* `POLY.Polynomial.swinnertonDyer_monic`, `POLY.Polynomial.natDegree_swinnertonDyer`,
  `POLY.Polynomial.irreducible_map_swinnertonDyer_rat`: `S_k` is monic of degree `2^k` and
  irreducible over `ℚ`.
* `POLY.Polynomial.aut_eq_one_of_apply_sum_gen_eq`: only the identity automorphism of a real
  multiquadratic field fixes the sum of its nonnegative generators.
* `POLY.Polynomial.natDegree_le_two_of_mem_normalizedFactors_swinnertonDyer` and
  `POLY.Polynomial.two_pow_le_card_normalizedFactors_swinnertonDyer`: modulo every prime `S_k`
  is a product of irreducible factors of degree at most `2`, hence of at least `2^{k-1}`
  factors.

## References

* J. von zur Gathen and J. Gerhard, *Modern Computer Algebra*, Algorithm 15.2 and
  Theorem 15.3, pp. 436–437, Algorithm 15.19, p. 453, and §15.3, pp. 441 and 443.
-/

public section

open Polynomial

namespace POLY

namespace Polynomial

/-- The **balanced reduction** of `f ∈ ℤ[x]` modulo `M`: each coefficient is replaced by its
balanced residue `Int.bmod a M`, which lies in `[-M/2, M/2)`. -/
noncomputable def balancedMod (M : ℕ) (f : ℤ[X]) : ℤ[X] :=
  ∑ i ∈ f.support, C (Int.bmod (f.coeff i) M) * X ^ i

/-- The coefficients of `balancedMod M f` are the balanced residues of those of `f`. -/
@[simp]
theorem coeff_balancedMod (M : ℕ) (f : ℤ[X]) (i : ℕ) :
    (balancedMod M f).coeff i = Int.bmod (f.coeff i) M := by
  rw [balancedMod, finsetSum_coeff]
  simp only [coeff_C_mul_X_pow]
  rw [Finset.sum_ite_eq]
  split_ifs with h
  · rfl
  · rw [notMem_support_iff.mp h, Int.zero_bmod]

/-- If `C M ∣ a - b` and every coefficient of `b` satisfies `2 |bᵢ| < M`, then `b` is the balanced
reduction of `a` modulo `M`. -/
theorem balancedMod_eq_of_dvd_sub {M : ℕ} {a b : ℤ[X]} (hab : C (M : ℤ) ∣ a - b)
    (hb : ∀ i, 2 * |b.coeff i| < M) : balancedMod M a = b := by
  obtain ⟨c, hc⟩ := hab
  ext i
  have hi : a.coeff i = b.coeff i + M * c.coeff i := by
    rw [← coeff_C_mul, ← hc, coeff_sub]
    ring
  rw [coeff_balancedMod, hi, Int.add_mul_bmod_self_left]
  have := hb i
  exact Int.bmod_eq_of_le_mul_two (by linarith [neg_abs_le (b.coeff i)])
    (by linarith [le_abs_self (b.coeff i)])

/-- The coefficient bound behind Zassenhaus recombination: if `f = g q` in `ℤ[x]` and
`2 |lc(f)| 2^{deg f} ‖f‖₂ < M`, then every coefficient of `lc(q) g` satisfies
`2 |lc(q) gᵢ| < M`, by the Landau–Mignotte bound `|gᵢ| ≤ C(deg g, i) |lc(g)/lc(f)| ‖f‖₂`. -/
theorem two_mul_abs_mul_coeff_lt {f g q : ℤ[X]} (hf0 : f ≠ 0) (hfgq : f = g * q) {M : ℝ}
    (hM : 2 * |(f.leadingCoeff : ℝ)| * (2 ^ f.natDegree * √(∑ i ∈ f.support, ‖f.coeff i‖ ^ 2)) <
      M) (i : ℕ) :
    2 * |(q.leadingCoeff : ℝ) * g.coeff i| < M := by
  have hg0 : g ≠ 0 := left_ne_zero_of_mul (hfgq ▸ hf0)
  have hq0 : (q.leadingCoeff : ℝ) ≠ 0 :=
    Int.cast_ne_zero.mpr (leadingCoeff_ne_zero.mpr (right_ne_zero_of_mul (hfgq ▸ hf0)))
  have hc0 : (g.leadingCoeff : ℝ) ≠ 0 := Int.cast_ne_zero.mpr (leadingCoeff_ne_zero.mpr hg0)
  set N := √(∑ i ∈ f.support, ‖f.coeff i‖ ^ 2)
  have hN : 0 ≤ N := Real.sqrt_nonneg _
  have hcoef := norm_coeff_le_of_dvd hf0 ⟨q, hfgq⟩ i
  have hlcf : f.leadingCoeff = g.leadingCoeff * q.leadingCoeff := by rw [hfgq, leadingCoeff_mul]
  rw [Int.norm_eq_abs, hlcf, Int.cast_mul, div_mul_cancel_left₀ hc0, abs_inv] at hcoef
  have hch : ((g.natDegree.choose i : ℕ) : ℝ) ≤ 2 ^ f.natDegree := by
    calc ((g.natDegree.choose i : ℕ) : ℝ) ≤ ((2 ^ g.natDegree : ℕ) : ℝ) :=
          Nat.cast_le.mpr (Nat.choose_le_two_pow _ _)
      _ ≤ 2 ^ f.natDegree := by
          rw [Nat.cast_pow, Nat.cast_two]
          exact pow_le_pow_right₀ one_le_two (natDegree_le_of_dvd ⟨q, hfgq⟩ hf0)
  have h1 : (1 : ℝ) ≤ |(f.leadingCoeff : ℝ)| := by
    rw [← Int.cast_abs]
    exact_mod_cast Int.one_le_abs (leadingCoeff_ne_zero.mpr hf0)
  have hq : 0 < |(q.leadingCoeff : ℝ)| := abs_pos.mpr hq0
  have key : |(q.leadingCoeff : ℝ) * g.coeff i| ≤ 2 ^ f.natDegree * N := by
    rw [abs_mul]
    calc |(q.leadingCoeff : ℝ)| * |(g.coeff i : ℝ)|
        ≤ |(q.leadingCoeff : ℝ)| * (((g.natDegree.choose i : ℕ) : ℝ) *
            (|(q.leadingCoeff : ℝ)|⁻¹ * N)) := by gcongr
      _ = ((g.natDegree.choose i : ℕ) : ℝ) * N := by field_simp
      _ ≤ 2 ^ f.natDegree * N := by gcongr
  nlinarith [mul_nonneg (pow_nonneg (zero_le_two (α := ℝ)) f.natDegree) hN]

/-- **Correctness of Zassenhaus recombination**: let `f ∈ ℤ[x]` be primitive and `p` a prime
not dividing `lc(f) Disc(f)`. Let `u_i` be monic polynomials, irreducible modulo `p`, with
`f ≡ lc(f) ∏ u_i (mod p^l)`, where `p^l > 2 |lc(f)| 2^{deg f} ‖f‖₂`. Then every divisor `g` of
`f` in `ℤ[x]`, in particular every irreducible factor, is, up to sign, the primitive part of the
balanced reduction modulo `p^l` of `lc(f) ∏_{i ∈ S} u_i` for some set `S` of indices. (The
hypothesis on `p` forces `Disc(f) ≠ 0`, so `f` is squarefree.) See von zur Gathen–Gerhard,
*Modern Computer Algebra*, Theorem 15.3, p. 437, and Algorithm 15.19, p. 453. -/
theorem exists_finset_associated_primPart_balancedMod {f : ℤ[X]} (hprim : f.IsPrimitive)
    {p : ℕ} (hp : p.Prime) (hpf : ¬ (p : ℤ) ∣ f.leadingCoeff * f.discr) {l : ℕ}
    (hl : 2 * |(f.leadingCoeff : ℝ)| * (2 ^ f.natDegree * √(∑ i ∈ f.support, ‖f.coeff i‖ ^ 2)) <
      (p : ℝ) ^ l)
    {ι : Type*} [Fintype ι] {u : ι → ℤ[X]} (hmon : ∀ i, (u i).Monic)
    (hirr : ∀ i, Irreducible ((u i).map (Int.castRingHom (ZMod p))))
    (hfac : C ((p : ℤ) ^ l) ∣ f - C f.leadingCoeff * ∏ i, u i)
    {g : ℤ[X]} (hgf : g ∣ f) :
    ∃ S : Finset ι,
      Associated (balancedMod (p ^ l) (C f.leadingCoeff * ∏ i ∈ S, u i)).primPart g := by
  have : Fact p.Prime := ⟨hp⟩
  obtain ⟨q, hfgq⟩ := hgf
  have hf0 : f ≠ 0 := hprim.ne_zero
  have hg0 : g ≠ 0 := left_ne_zero_of_mul (hfgq ▸ hf0)
  have hq0 : q ≠ 0 := right_ne_zero_of_mul (hfgq ▸ hf0)
  obtain ⟨S, hS⟩ := exists_finset_C_pow_dvd hp hfgq
    (squarefree_map_of_not_dvd_leadingCoeff_mul_discr hpf)
    (fun h ↦ hpf (dvd_mul_of_dvd_left h _)) hmon hirr hfac
  refine ⟨S, ?_⟩
  rw [balancedMod_eq_of_dvd_sub (by rwa [Nat.cast_pow]) fun i ↦ ?_]
  · refine (associated_primPart_mul
      (mul_ne_zero (C_ne_zero.mpr (leadingCoeff_ne_zero.mpr hq0)) hg0)).trans ?_
    rw [(isPrimitive_of_dvd hprim ⟨q, hfgq⟩).primPart_eq]
    exact associated_unit_mul_left _ _ (isUnit_primPart_C _)
  · rw [coeff_C_mul]
    exact_mod_cast two_mul_abs_mul_coeff_lt hf0 hfgq hl i

/-- The **Swinnerton-Dyer polynomials** `S_k ∈ ℤ[x]`: `S₀ = x` and
`S_{k+1}(x) = Res_y(y² - p_{k+1}, S_k(x + y))`, where `p_{k+1} = Nat.nth Nat.Prime k` is the
`(k+1)`-th prime. Over `ℝ`, `S_k = ∏_{ε ∈ {±1}^k} (x + ε₁√p₁ + ⋯ + ε_k√p_k)`
(`POLY.Polynomial.map_swinnertonDyer_real`). See von zur Gathen–Gerhard,
*Modern Computer Algebra*, §15.3, p. 441. -/
noncomputable def swinnertonDyer : ℕ → ℤ[X]
  | 0 => X
  | k + 1 => resultant (X ^ 2 - C (C (Nat.nth Nat.Prime k : ℤ)))
      (((swinnertonDyer k).map (C : ℤ →+* ℤ[X])).comp (X + C X))

/-- `S₀ = x`. -/
@[simp]
theorem swinnertonDyer_zero : swinnertonDyer 0 = X := by
  rw [swinnertonDyer]

/-- The recursion `S_{k+1}(x) = Res_y(y² - p_{k+1}, S_k(x + y))`. -/
theorem swinnertonDyer_succ (k : ℕ) :
    swinnertonDyer (k + 1) = resultant (X ^ 2 - C (C (Nat.nth Nat.Prime k : ℤ)))
      (((swinnertonDyer k).map (C : ℤ →+* ℤ[X])).comp (X + C X)) := by
  rw [swinnertonDyer]

/-- Substitution into a polynomial with constant coefficients: `p(C)(x) = p ∘ x`. -/
theorem eval_map_C_eq_comp {E : Type*} [CommRing E] (p x : E[X]) :
    eval x (p.map C) = p.comp x := by
  rw [eval_map, comp]

/-- **`S_k` over a domain with square roots of the primes**: if `r i ∈ E` satisfies
`r i ^ 2 = p_{i+1}` for every `i`, then the image of `S_k` in `E[x]` is
`∏_{ε ∈ {±1}^k} (x + ε₁ r₀ + ⋯ + ε_k r_{k-1})`. -/
theorem map_swinnertonDyer_eq_prod {E : Type*} [CommRing E] [IsDomain E] (r : ℕ → E)
    (hr : ∀ i, r i ^ 2 = (Nat.nth Nat.Prime i : E)) (k : ℕ) :
    (swinnertonDyer k).map (Int.castRingHom E) =
      ∏ ε : Fin k → ℤˣ, (X + C (∑ i, ((ε i : ℤ) : E) * r i)) := by
  induction k with
  | zero => simp [swinnertonDyer_zero]
  | succ k ih =>
    have hB : (((swinnertonDyer k).map C).comp (X + C X)).map (mapRingHom (Int.castRingHom E)) =
        (((swinnertonDyer k).map (Int.castRingHom E)).map C).comp (X + C X) := by
      rw [Polynomial.map_comp, Polynomial.map_map, Polynomial.map_map,
        Subsingleton.elim ((mapRingHom (Int.castRingHom E)).comp C) (C.comp (Int.castRingHom E)),
        Polynomial.map_add, map_X, map_C, coe_mapRingHom, map_X]
    have hA : (X ^ 2 - C (C (Nat.nth Nat.Prime k : ℤ)) : ℤ[X][X]).map
        (mapRingHom (Int.castRingHom E)) = (X - C (C (r k))) * (X + C (C (r k))) := by
      have : (X - C (C (r k))) * (X + C (C (r k))) = X ^ 2 - C (C (r k)) ^ 2 := by ring
      rw [this, ← C_pow, ← C_pow, hr, Polynomial.map_sub, Polynomial.map_pow, map_X, map_C,
        coe_mapRingHom, map_C, eq_intCast, Int.cast_natCast]
    have hdegA : (X ^ 2 - C (C (Nat.nth Nat.Prime k : ℤ)) : ℤ[X][X]).natDegree = 2 :=
      natDegree_X_pow_sub_C _
    have hdegA' : ((X - C (C (r k))) * (X + C (C (r k)))).natDegree = 2 := by
      rw [(monic_X_sub_C _).natDegree_mul (monic_X_add_C _), natDegree_X_sub_C,
        natDegree_X_add_C]
    have hm : ((X - C (C (r k))) * (X + C (C (r k)))).Monic :=
      (monic_X_sub_C _).mul (monic_X_add_C _)
    have hev : ∀ c : E[X], eval c ((((swinnertonDyer k).map (Int.castRingHom E)).map C).comp
        (X + C X)) = ∏ ε : Fin k → ℤˣ, (X + C (∑ i, ((ε i : ℤ) : E) * r i) + c) := fun c ↦ by
      rw [eval_comp, eval_add, eval_X, eval_C, eval_map_C_eq_comp, ih, prod_comp]
      refine Finset.prod_congr rfl fun ε _ ↦ ?_
      rw [add_comp, X_comp, C_comp]
      ring
    rw [swinnertonDyer_succ, ← coe_mapRingHom, ← resultant_map_map, hA, hdegA, ← hdegA',
      resultant_eq_prod_eval _ _ _ natDegree_map_le
        ((Splits.X_sub_C _).mul (Splits.X_add_C _)), hm.leadingCoeff, one_pow, one_mul,
      roots_mul hm.ne_zero, roots_X_sub_C, roots_X_add_C, hB]
    simp only [Multiset.singleton_add, Multiset.map_cons, Multiset.map_singleton,
      Multiset.prod_cons, Multiset.prod_singleton, hev]
    have huniv : (Finset.univ : Finset ℤˣ) = {1, -1} := by
      ext u
      simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, true_iff]
      exact Int.units_eq_one_or u
    rw [← (Fin.snocEquiv fun _ ↦ ℤˣ).prod_comp, Fintype.prod_prod_type, huniv,
      Finset.prod_pair (by decide)]
    congr 1 <;> refine Finset.prod_congr rfl fun η _ ↦ ?_ <;>
      simp only [Fin.sum_univ_castSucc, Fin.snocEquiv_apply, Fin.snoc_castSucc, Fin.snoc_last,
        Fin.val_castSucc, Fin.val_last, Units.val_one, Units.val_neg, Int.cast_one, Int.cast_neg,
        one_mul, neg_one_mul, C_add, C_neg, add_assoc]
/-- Over `ℝ`, `S_k = ∏_{ε ∈ {±1}^k} (x + ε₁√p₁ + ⋯ + ε_k√p_k)`, where `p₁, …, p_k` are the first
`k` primes. See von zur Gathen–Gerhard, *Modern Computer Algebra*, §15.3, p. 441. -/
theorem map_swinnertonDyer_real (k : ℕ) :
    (swinnertonDyer k).map (Int.castRingHom ℝ) =
      ∏ ε : Fin k → ℤˣ, (X + C (∑ i, ((ε i : ℤ) : ℝ) * √(Nat.nth Nat.Prime i))) :=
  map_swinnertonDyer_eq_prod (fun i ↦ √(Nat.nth Nat.Prime i))
    (fun _ ↦ Real.sq_sqrt (Nat.cast_nonneg _)) k

/-- `S_k` is monic. See von zur Gathen–Gerhard, *Modern Computer Algebra*, §15.3, p. 441. -/
theorem swinnertonDyer_monic (k : ℕ) : (swinnertonDyer k).Monic := by
  refine monic_of_injective (Int.castRingHom ℝ).injective_int ?_
  rw [map_swinnertonDyer_real]
  exact monic_prod_of_monic _ _ fun _ _ ↦ monic_X_add_C _

/-- `S_k` has degree `2^k`. See von zur Gathen–Gerhard, *Modern Computer Algebra*, §15.3,
p. 441. -/
theorem natDegree_swinnertonDyer (k : ℕ) : (swinnertonDyer k).natDegree = 2 ^ k := by
  rw [← natDegree_map_eq_of_injective (Int.castRingHom ℝ).injective_int, map_swinnertonDyer_real,
    natDegree_prod_of_monic _ _ fun _ _ ↦ monic_X_add_C _]
  simp only [natDegree_X_add_C, Finset.sum_const, Finset.card_univ, Fintype.card_fun,
    Fintype.card_units_int, Fintype.card_fin, smul_eq_mul, mul_one]

/-- An automorphism of a real multiquadratic field `ℚ(√d₁, …, √d_k) ⊆ ℝ`, generated by
nonnegative square roots, that fixes `√d₁ + ⋯ + √d_k` is the identity: each `√dᵢ` goes to
`±√dᵢ`, and a sign change would strictly decrease the sum. -/
theorem aut_eq_one_of_apply_sum_gen_eq {ι : Type*} [Fintype ι] {d : ι → ℚ} {root : ι → ℝ}
    (hroot : ∀ i, root i ^ 2 = algebraMap ℚ ℝ (d i)) (hnonneg : ∀ i, 0 ≤ root i)
    (σ : IntermediateField.adjoin ℚ (Set.range root) ≃ₐ[ℚ]
      IntermediateField.adjoin ℚ (Set.range root))
    (hσ : σ (∑ i, TauCeti.Multiquadratic.gen root i) = ∑ i, TauCeti.Multiquadratic.gen root i) :
    σ = 1 := by
  have hle : ∀ i ∈ Finset.univ, (σ (TauCeti.Multiquadratic.gen root i) : ℝ) ≤ root i :=
    fun i _ ↦ by
      rcases TauCeti.Multiquadratic.aut_gen_eq_self_or_eq_neg hroot σ i with h | h
      · rw [h, TauCeti.Multiquadratic.coe_gen]
      · rw [h, IntermediateField.coe_neg, TauCeti.Multiquadratic.coe_gen, neg_le_self_iff]
        exact hnonneg i
  have hsum : ∑ i, (σ (TauCeti.Multiquadratic.gen root i) : ℝ) = ∑ i, root i := by
    rw [← IntermediateField.coe_sum, ← map_sum, hσ, IntermediateField.coe_sum]
    rfl
  have heach := (Finset.sum_eq_sum_iff_of_le hle).mp hsum
  refine TauCeti.Multiquadratic.signPattern_injective hroot (funext fun i ↦ ?_)
  rw [TauCeti.Multiquadratic.signPattern_one]
  exact TauCeti.Multiquadratic.signPattern_eq_zero σ i
    (Subtype.ext (heach i (Finset.mem_univ i)))

/-- `S_k` is irreducible over `ℚ`. See von zur Gathen–Gerhard, *Modern Computer Algebra*,
§15.3, p. 441, with the Galois group `(ℤ/2ℤ)^k` on p. 443. -/
theorem irreducible_map_swinnertonDyer_rat (k : ℕ) :
    Irreducible ((swinnertonDyer k).map (Int.castRingHom ℚ)) := by
  classical
  set p : Fin k → ℕ := fun i ↦ Nat.nth Nat.Prime i
  have hp : ∀ i, (p i).Prime := fun i ↦ Nat.prime_nth_prime i
  have hinj : Function.Injective p := fun i j h ↦
    Fin.ext (Nat.nth_injective Nat.infinite_setOfPred_prime h)
  set root : Fin k → ℝ := fun i ↦ √(p i : ℝ)
  have hroot : ∀ i, root i ^ 2 = algebraMap ℚ ℝ (p i : ℚ) :=
    fun i ↦ TauCeti.Multiquadratic.sq_sqrt_natCast _
  set K := IntermediateField.adjoin ℚ (Set.range root)
  have : FiniteDimensional ℚ K := TauCeti.Multiquadratic.finiteDimensional_adjoin_range hroot
  set β : K := ∑ i, TauCeti.Multiquadratic.gen root i
  have hβ : (β : ℝ) = ∑ i, root i := by simp [β]
  have hfix : ∀ σ : K ≃ₐ[ℚ] K, σ β = β → σ = 1 := fun σ ↦
    aut_eq_one_of_apply_sum_gen_eq hroot (fun _ ↦ Real.sqrt_nonneg _) σ
  have hint : IsIntegral ℚ β := Algebra.IsIntegral.isIntegral β
  have hdeg : 2 ^ k ≤ (minpoly ℚ β).natDegree := by
    have hcard := TauCeti.Multiquadratic.card_aut_adjoin_sqrt_primes p hp hinj
    rw [show Nat.card (Fin k) = k by simp] at hcard
    rw [← hcard]
    let f : (K ≃ₐ[ℚ] K) → (minpoly ℚ β).rootSet K := fun σ ↦ ⟨σ β, by
      rw [mem_rootSet]
      exact ⟨minpoly.ne_zero hint, by
        rw [aeval_algEquiv, AlgHom.comp_apply, minpoly.aeval, map_zero]⟩⟩
    have hf : Function.Injective f := fun σ τ h ↦ by
      have h' : σ β = τ β := congrArg Subtype.val h
      have := hfix (τ⁻¹ * σ) (by
        rw [AlgEquiv.mul_apply, h', AlgEquiv.aut_inv, AlgEquiv.symm_apply_apply])
      exact (inv_mul_eq_one.mp this).symm
    exact (Nat.card_le_card_of_injective f hf).trans
      ((Nat.card_coe_set_eq _).trans_le (ncard_rootSet_le _ _))
  have hroot0 : aeval β ((swinnertonDyer k).map (Int.castRingHom ℚ)) = 0 := by
    apply Subtype.val_injective
    rw [IntermediateField.coe_zero, ← IntermediateField.algebraMap_apply, ← aeval_algebraMap_apply,
      IntermediateField.algebraMap_apply, hβ, aeval_def, eval₂_eq_eval_map, Polynomial.map_map,
      Subsingleton.elim ((algebraMap ℚ ℝ).comp (Int.castRingHom ℚ)) (Int.castRingHom ℝ),
      map_swinnertonDyer_real, eval_prod]
    refine Finset.prod_eq_zero (i := fun _ ↦ -1) (Finset.mem_univ _) ?_
    rw [eval_add, eval_X, eval_C]
    simp [root, p]
  have hm : ((swinnertonDyer k).map (Int.castRingHom ℚ)).Monic := (swinnertonDyer_monic k).map _
  have heq : minpoly ℚ β = (swinnertonDyer k).map (Int.castRingHom ℚ) :=
    (eq_of_monic_of_dvd_of_natDegree_le (minpoly.monic hint) hm (minpoly.dvd ℚ β hroot0)
      (by rw [(swinnertonDyer_monic k).natDegree_map, natDegree_swinnertonDyer]; exact hdeg)).symm
  rw [← heq]
  exact minpoly.irreducible hint

/-- In a field of characteristic `p`, an element whose square lies in `𝔽_p` is fixed by the
square of the Frobenius. -/
theorem pow_prime_sq_eq_self_of_sq_eq {p : ℕ} [Fact p.Prime] {E : Type*} [Field E]
    [Algebra (ZMod p) E] {r : E} {c : ZMod p} (hr : r ^ 2 = algebraMap (ZMod p) E c) :
    r ^ p ^ 2 = r := by
  have : CharP E p := charP_of_injective_algebraMap (algebraMap (ZMod p) E).injective p
  have hrp : (r ^ p) ^ 2 = r ^ 2 := by
    rw [← pow_mul, mul_comm, pow_mul, hr, ← map_pow, ZMod.pow_card]
  rw [sq_eq_sq_iff_eq_or_eq_neg] at hrp
  rw [sq, pow_mul]
  rcases hrp with h | h
  · rw [h, h]
  · rw [h, ← frobenius_def, map_neg, frobenius_def, h, neg_neg]

/-- Modulo every prime `p`, every irreducible factor of `S_k` has degree at most `2`, because
`S_k` splits over `𝔽_{p²}`. See von zur Gathen–Gerhard, *Modern Computer Algebra*, §15.3,
p. 441. -/
theorem natDegree_le_two_of_mem_normalizedFactors_swinnertonDyer {p : ℕ} [Fact p.Prime]
    (k : ℕ) {g : (ZMod p)[X]}
    (hg : g ∈ UniqueFactorizationMonoid.normalizedFactors
      ((swinnertonDyer k).map (Int.castRingHom (ZMod p)))) :
    g.natDegree ≤ 2 := by
  classical
  let E := AlgebraicClosure (ZMod p)
  have : CharP E p := charP_of_injective_algebraMap (algebraMap (ZMod p) E).injective p
  have : ExpChar E p := ExpChar.prime Fact.out
  choose r hr using fun i ↦ IsAlgClosed.exists_pow_nat_eq (Nat.nth Nat.Prime i : E) two_pos
  have hS := map_swinnertonDyer_eq_prod r hr k
  have hmap : ((swinnertonDyer k).map (Int.castRingHom (ZMod p))).map (algebraMap (ZMod p) E) =
      (swinnertonDyer k).map (Int.castRingHom E) := by
    rw [Polynomial.map_map, Subsingleton.elim ((algebraMap (ZMod p) E).comp
      (Int.castRingHom (ZMod p))) (Int.castRingHom E)]
  have hirr := UniqueFactorizationMonoid.irreducible_of_normalized_factor g hg
  obtain ⟨β, hβ⟩ := IsAlgClosed.exists_root (g.map (algebraMap (ZMod p) E))
    (by rw [degree_map]; exact (degree_pos_of_irreducible hirr).ne')
  have hβ0 : eval β (∏ ε : Fin k → ℤˣ, (X + C (∑ i, ((ε i : ℤ) : E) * r i))) = 0 := by
    obtain ⟨q, hq⟩ := map_dvd (algebraMap (ZMod p) E)
      (UniqueFactorizationMonoid.dvd_of_mem_normalizedFactors hg)
    rw [← hS, ← hmap, hq, eval_mul, hβ.eq_zero, zero_mul]
  rw [eval_prod, Finset.prod_eq_zero_iff] at hβ0
  obtain ⟨ε, -, hε⟩ := hβ0
  rw [eval_add, eval_X, eval_C, add_eq_zero_iff_eq_neg] at hε
  have hfix : β ^ p ^ 2 = β := by
    rw [hε, ← iterateFrobenius_def, map_neg, map_sum]
    refine congrArg _ (Finset.sum_congr rfl fun i _ ↦ ?_)
    rw [map_mul, map_intCast, iterateFrobenius_def,
      pow_prime_sq_eq_self_of_sq_eq (c := (Nat.nth Nat.Prime i : ZMod p)) (by rw [hr, map_natCast])]
  have hgm : g = minpoly (ZMod p) β :=
    minpoly.eq_of_irreducible_of_monic hirr (by rwa [aeval_def, eval₂_eq_eval_map])
      (monic_of_mem_normalizedFactors hg)
  have hdvd : g ∣ X ^ Nat.card (ZMod p) ^ 2 - X := by
    rw [hgm, Nat.card_zmod]
    exact minpoly.dvd _ _ (by rw [map_sub, map_pow, aeval_X, hfix, sub_self])
  exact Nat.le_of_dvd two_pos (hirr.natDegree_dvd_of_dvd_X_pow_card_pow_sub_X hdvd)

/-- Modulo every prime `p`, `S_k` has at least `2^{k-1}` irreducible factors (counted with
multiplicity). See von zur Gathen–Gerhard, *Modern Computer Algebra*, §15.3, p. 441. -/
theorem two_pow_le_card_normalizedFactors_swinnertonDyer {p : ℕ} [Fact p.Prime] (k : ℕ) :
    2 ^ (k - 1) ≤ (UniqueFactorizationMonoid.normalizedFactors
      ((swinnertonDyer k).map (Int.castRingHom (ZMod p)))).card := by
  classical
  have hm : ((swinnertonDyer k).map (Int.castRingHom (ZMod p))).Monic :=
    (swinnertonDyer_monic k).map _
  have hsum : 2 ^ k = ((UniqueFactorizationMonoid.normalizedFactors
      ((swinnertonDyer k).map (Int.castRingHom (ZMod p)))).map natDegree).sum := by
    rw [← natDegree_multiset_prod_of_monic _ fun g hg ↦ monic_of_mem_normalizedFactors hg,
      UniqueFactorizationMonoid.prod_normalizedFactors_eq hm.ne_zero, hm.normalize_eq_self,
      (swinnertonDyer_monic k).natDegree_map, natDegree_swinnertonDyer]
  have hle := Multiset.sum_map_le_sum_map _ (fun _ ↦ 2) fun g hg ↦
    natDegree_le_two_of_mem_normalizedFactors_swinnertonDyer (p := p) k hg
  rw [← hsum, Multiset.map_const', Multiset.sum_replicate, smul_eq_mul] at hle
  cases k with
  | zero => simp only [pow_zero] at hle ⊢; omega
  | succ m => rw [pow_succ] at hle; simp only [Nat.add_sub_cancel]; omega

end Polynomial

end POLY
