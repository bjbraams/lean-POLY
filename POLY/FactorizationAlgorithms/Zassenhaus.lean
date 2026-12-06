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

/-!
# The Zassenhaus method and Swinnerton-Dyer polynomials

The Zassenhaus method factors a primitive squarefree `f ∈ ℤ[x]` by factoring it modulo a prime
`p`, lifting the factors to a modulus `p^l` that exceeds twice `|lc(f)|` times a bound for the
coefficients of the factors of `f`, and testing products of subsets of the lifted factors. This
file states the correctness of the recombination step, and defines the Swinnerton-Dyer
polynomials with their properties, which show that the number of subsets to test can be
exponential in `deg f` (synopsis item 10.7).

The bound used for the coefficients of a factor of `f` is `2^{deg f} ‖f‖₂` from the
Landau–Mignotte bound `L(g) ≤ 2^{deg g} ‖f‖₂`.

The Swinnerton-Dyer polynomial `S_k = ∏_{ε ∈ {±1}^k} (x + ε₁√p₁ + ⋯ + ε_k√p_k)`, `pᵢ` the
`i`-th prime, is defined here intrinsically in `ℤ[x]` by `S₀ = x` and
`S_{k+1}(x) = Res_y(y² - p_{k+1}, S_k(x + y)) = S_k(x + √p_{k+1}) S_k(x - √p_{k+1})`.
TauCeti's `TauCeti.Multiquadratic.finrank_adjoin_sqrt_primes`, the degree `2^k` of
`ℚ(√p₁, …, √p_k)`, is the input for irreducibility.

## Main definitions

* `POLY.Polynomial.balancedMod M f`: the coefficients of `f` reduced to the balanced residue
  system modulo `M` (`Int.bmod`).
* `POLY.Polynomial.swinnertonDyer k`: the Swinnerton-Dyer polynomial `S_k`.

## Main results

* `POLY.Polynomial.exists_finset_associated_primPart_balancedMod`: every irreducible factor of
  `f` is, up to sign, the primitive part of the balanced reduction of `lc(f)` times the product
  of a subset of the lifted factors.
* `POLY.Polynomial.map_swinnertonDyer_real`: `S_k` is the product over sign vectors.
* `POLY.Polynomial.swinnertonDyer_monic`, `POLY.Polynomial.natDegree_swinnertonDyer`,
  `POLY.Polynomial.irreducible_map_swinnertonDyer_rat`: `S_k` is monic of degree `2^k` and
  irreducible over `ℚ`.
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

/-- **Correctness of Zassenhaus recombination**: let `f ∈ ℤ[x]` be primitive and squarefree and
`p` a prime not dividing `lc(f) Disc(f)`. Let `u_i` be monic polynomials, irreducible modulo `p`,
with `f ≡ lc(f) ∏ u_i (mod p^l)`, where `p^l > 2 |lc(f)| 2^{deg f} ‖f‖₂`. Then every
irreducible factor `g` of `f` in `ℤ[x]` is, up to sign, the primitive part of the balanced
reduction modulo `p^l` of `lc(f) ∏_{i ∈ S} u_i` for some set `S` of indices. See von zur
Gathen–Gerhard, *Modern Computer Algebra*, Theorem 15.3, p. 437, and Algorithm 15.19,
p. 453. -/
theorem exists_finset_associated_primPart_balancedMod {f : ℤ[X]} (hprim : f.IsPrimitive)
    (hsq : Squarefree f) {p : ℕ} (hp : p.Prime) (hpf : ¬ (p : ℤ) ∣ f.leadingCoeff * f.discr)
    {l : ℕ}
    (hl : 2 * |(f.leadingCoeff : ℝ)| * (2 ^ f.natDegree * √(∑ i ∈ f.support, ‖f.coeff i‖ ^ 2)) <
      (p : ℝ) ^ l)
    {ι : Type*} [Fintype ι] {u : ι → ℤ[X]} (hmon : ∀ i, (u i).Monic)
    (hirr : ∀ i, Irreducible ((u i).map (Int.castRingHom (ZMod p))))
    (hfac : C ((p : ℤ) ^ l) ∣ f - C f.leadingCoeff * ∏ i, u i)
    {g : ℤ[X]} (hg : Irreducible g) (hgf : g ∣ f) :
    ∃ S : Finset ι,
      Associated (balancedMod (p ^ l) (C f.leadingCoeff * ∏ i ∈ S, u i)).primPart g := by
  sorry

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

/-- Over `ℝ`, `S_k = ∏_{ε ∈ {±1}^k} (x + ε₁√p₁ + ⋯ + ε_k√p_k)`, where `p₁, …, p_k` are the first
`k` primes. See von zur Gathen–Gerhard, *Modern Computer Algebra*, §15.3, p. 441. -/
theorem map_swinnertonDyer_real (k : ℕ) :
    (swinnertonDyer k).map (Int.castRingHom ℝ) =
      ∏ ε : Fin k → ℤˣ, (X + C (∑ i, ((ε i : ℤ) : ℝ) * √(Nat.nth Nat.Prime i))) := by
  sorry

/-- `S_k` is monic. See von zur Gathen–Gerhard, *Modern Computer Algebra*, §15.3, p. 441. -/
theorem swinnertonDyer_monic (k : ℕ) : (swinnertonDyer k).Monic := by
  sorry

/-- `S_k` has degree `2^k`. See von zur Gathen–Gerhard, *Modern Computer Algebra*, §15.3,
p. 441. -/
theorem natDegree_swinnertonDyer (k : ℕ) : (swinnertonDyer k).natDegree = 2 ^ k := by
  sorry

/-- `S_k` is irreducible over `ℚ`. See von zur Gathen–Gerhard, *Modern Computer Algebra*,
§15.3, p. 441, with the Galois group `(ℤ/2ℤ)^k` on p. 443. -/
theorem irreducible_map_swinnertonDyer_rat (k : ℕ) :
    Irreducible ((swinnertonDyer k).map (Int.castRingHom ℚ)) := by
  sorry

/-- Modulo every prime `p`, every irreducible factor of `S_k` has degree at most `2`, because
`S_k` splits over `𝔽_{p²}`. See von zur Gathen–Gerhard, *Modern Computer Algebra*, §15.3,
p. 441. -/
theorem natDegree_le_two_of_mem_normalizedFactors_swinnertonDyer {p : ℕ} [Fact p.Prime]
    (k : ℕ) {g : (ZMod p)[X]}
    (hg : g ∈ UniqueFactorizationMonoid.normalizedFactors
      ((swinnertonDyer k).map (Int.castRingHom (ZMod p)))) :
    g.natDegree ≤ 2 := by
  sorry

/-- Modulo every prime `p`, `S_k` has at least `2^{k-1}` irreducible factors (counted with
multiplicity). See von zur Gathen–Gerhard, *Modern Computer Algebra*, §15.3, p. 441. -/
theorem two_pow_le_card_normalizedFactors_swinnertonDyer {p : ℕ} [Fact p.Prime] (k : ℕ) :
    2 ^ (k - 1) ≤ (UniqueFactorizationMonoid.normalizedFactors
      ((swinnertonDyer k).map (Int.castRingHom (ZMod p)))).card := by
  sorry

end Polynomial

end POLY
