/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import Mathlib.RingTheory.Polynomial.Resultant.Basic
public import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
public import POLY.Composition.FibreProduct
public import POLY.Composition.RittWildBasic

import Mathlib.FieldTheory.RatFunc.AsPolynomial

/-!
# The fibres of the curve `G(y) = H(x)` in arbitrary characteristic

Let `G ∘ A = H ∘ B` with `deg G = deg B = m`, `deg A = n` coprime to `m`, and `B' ≠ 0`. Over an
algebraically closed field `L`, for every `x ∈ L` the values `A(t)` at the roots `t` of
`B - x`, counted with multiplicity, are exactly the roots of `G - H(x)`, counted with
multiplicity:

  `(B - x).roots.map A = (G - H(x)).roots`.

Equivalently, for `x`, `y` with `G(y) = H(x)`, the multiplicities of the roots `t` of `B - x`
with `A(t) = y` add up to the multiplicity of `y` as a root of `G - G(y)` (Schinzel, Lemma 9 (iii),
p. 32). In the language of the curve `G(y) = H(x)`, the ramification indices over `x` of the
places above `(x, y)` add up to `r(y)`.

The proof compares, for a fixed `y'`, the resultant `Res_T(B(T) - X, y' - A(T))`, a polynomial in
`X`, with `G(y') - H(X)`. At a transcendental point `w` of an algebraically closed extension the
roots `θ` of `B(T) - w` are distinct (as `B' ≠ 0`) and transcendental, and the values `A(θ)` are
distinct because `F(A, B) = F(t)`; hence they are all the roots of `G - H(w)`. The identity
`Res_T(B(T) - X, y' - A(T)) = lc(B)ⁿ lc(G)⁻¹ (G(y') - H(X))` then holds as polynomials, and
specializes to every `X = x`.

## Main results

* `POLY.RatFunc.adjoin_pair_eq_top_of_coprime`: `F(A, B) = F(t)` when `deg A`, `deg B` are
  coprime, in every characteristic.
* `POLY.Polynomial.roots_sub_C_map_eval_eq`: the fibre identity.
* `POLY.Polynomial.sum_rootMultiplicity_filter_eq`: the multiplicities over a point `(x, y)`.

## References

* A. Schinzel, *Polynomials with Special Regard to Reducibility*, Cambridge University Press
  (2000), §1.4, Lemma 9, pp. 32–33.
-/

public section

open Polynomial IntermediateField

namespace POLY

namespace RatFunc

variable {F : Type*} [Field F]

/-- The image of a polynomial in the field of rational functions. -/
local notation "↑ₚ" p => algebraMap F[X] (_root_.RatFunc F) p

/-- **`F(A, B) = F(t)` for coprime degrees**, in every characteristic: `[F(t) : F(A, B)]`
divides both `[F(t) : F(A)] = deg A` and `[F(t) : F(B)] = deg B`. -/
theorem adjoin_pair_eq_top_of_coprime {A B : F[X]} (hcop : Nat.Coprime A.natDegree B.natDegree) :
    F⟮↑ₚ A, ↑ₚ B⟯ = ⊤ := by
  have hA : F⟮↑ₚ A⟯ ≤ F⟮↑ₚ A, ↑ₚ B⟯ :=
    adjoin.mono F _ _ (Set.singleton_subset_iff.mpr (Set.mem_insert _ _))
  have hB : F⟮↑ₚ B⟯ ≤ F⟮↑ₚ A, ↑ₚ B⟯ :=
    adjoin.mono F _ _ (Set.singleton_subset_iff.mpr (Set.mem_insert_of_mem _ rfl))
  have h1 := relfinrank_mul_finrank_top hA
  have h2 := relfinrank_mul_finrank_top hB
  rw [finrank_adjoin_polynomial] at h1 h2
  have hd := Nat.dvd_gcd (Dvd.intro_left _ h1) (Dvd.intro_left _ h2)
  rw [hcop.gcd_eq_one, Nat.dvd_one] at hd
  exact finrank_eq_one_iff_eq_top.1 hd

end RatFunc

namespace Polynomial

variable {L : Type*} [Field L]

/-- **The fibre over a transcendental point.** Let `G ∘ A = H ∘ B` with `deg A`, `deg B` coprime,
`deg G = deg B > 0` and `B' ≠ 0`. In an algebraically closed extension `K` of `L`, let `w` be
transcendental over `L`. Then the values `A(θ)` at the roots `θ` of `B - w` are exactly the
roots of `G - H(w)`. -/
theorem map_aeval_roots_eq_of_transcendental {G A H B : L[X]}
    (hcop : Nat.Coprime A.natDegree B.natDegree) (hGB : G.natDegree = B.natDegree)
    (hB : 0 < B.natDegree) (hB' : derivative B ≠ 0) (hcomp : G.comp A = H.comp B) {K : Type*}
    [Field K] [IsAlgClosed K] [Algebra L K] {w : K} (hw : Transcendental L w) :
    (B.map (algebraMap L K) - C w).roots.map (fun θ ↦ aeval θ A) =
      (G.map (algebraMap L K) - C (aeval w H)).roots := by
  classical
  set P := B.map (algebraMap L K) - C w
  have hPd : P.natDegree = B.natDegree := by rw [natDegree_sub_C, natDegree_map]
  have hP0 : P ≠ 0 := ne_zero_of_natDegree_gt (n := 0) (by rw [hPd]; exact hB)
  have hroot : ∀ θ ∈ P.roots, aeval θ B = w := fun θ hθ ↦ by
    have := (mem_roots hP0).1 hθ
    rwa [IsRoot, eval_sub, eval_map_algebraMap, eval_C, sub_eq_zero] at this
  have htr : ∀ θ ∈ P.roots, Transcendental L θ := fun θ hθ ↦
    (transcendental_aeval_iff.1 ((hroot θ hθ).symm ▸ hw)).1
  -- the roots of `B - w` are simple
  have hnodup : P.roots.Nodup := by
    rw [Multiset.nodup_iff_count_le_one]
    intro θ
    rw [count_roots]
    by_contra h
    have hθ : 0 < P.rootMultiplicity θ := by omega
    obtain ⟨-, hd⟩ := (one_lt_rootMultiplicity_iff_isRoot (t := θ) hP0).1 (by omega)
    refine htr θ ((rootMultiplicity_pos hP0).1 hθ |> (mem_roots hP0).2) ⟨derivative B, hB', ?_⟩
    rwa [IsRoot, derivative_sub, derivative_C, sub_zero, derivative_map,
      eval_map_algebraMap] at hd
  -- the values `A(θ)` are distinct
  have hnd : (P.roots.map fun θ ↦ aeval θ A).Nodup := hnodup.map_on fun θ₁ h₁ θ₂ h₂ hA ↦
    RatFunc.eq_of_aeval_eq_of_adjoin_eq_top (RatFunc.adjoin_pair_eq_top_of_coprime hcop)
      (htr θ₁ h₁) (htr θ₂ h₂) hA (by rw [hroot θ₁ h₁, hroot θ₂ h₂])
  have hQ0 : G.map (algebraMap L K) - C (aeval w H) ≠ 0 :=
    ne_zero_of_natDegree_gt (n := 0) (by rw [natDegree_sub_C, natDegree_map, hGB]; exact hB)
  have hsub : ∀ z ∈ P.roots.map (fun θ ↦ aeval θ A),
      z ∈ (G.map (algebraMap L K) - C (aeval w H)).roots := by
    intro z hz
    obtain ⟨θ, hθ, rfl⟩ := Multiset.mem_map.1 hz
    rw [mem_roots hQ0, IsRoot, eval_sub, eval_map_algebraMap, eval_C, ← aeval_comp, hcomp,
      aeval_comp, hroot θ hθ, sub_self]
  refine Multiset.eq_of_le_of_card_le ((Multiset.le_iff_subset hnd).2 hsub) ?_
  rw [Multiset.card_map, IsAlgClosed.card_roots_eq_natDegree (p := P), hPd]
  exact (card_roots' _).trans (by rw [natDegree_sub_C, natDegree_map, hGB])

/-- The leading coefficient of `P - c` for `P` nonconstant. -/
private theorem leadingCoeff_sub_C' {K : Type*} [Field K] {P : K[X]} (hP : 0 < P.natDegree)
    (c : K) : (P - C c).leadingCoeff = P.leadingCoeff :=
  leadingCoeff_sub_of_degree_lt (degree_C_le.trans_lt (by
    rw [degree_eq_natDegree (ne_zero_of_natDegree_gt hP)]
    exact_mod_cast hP))

/-- Over an algebraically closed field, `∏_{z root of Q} (a - z) = Q(a) / lc(Q)`. -/
private theorem prod_roots_sub_eq {K : Type*} [Field K] [IsAlgClosed K] {Q : K[X]} (hQ : Q ≠ 0)
    (a : K) : (Q.roots.map fun z ↦ a - z).prod = Q.leadingCoeff⁻¹ * Q.eval a := by
  have h := congrArg (eval a)
    (C_leadingCoeff_mul_prod_multiset_X_sub_C (IsAlgClosed.card_roots_eq_natDegree (p := Q)))
  rw [eval_mul, eval_C, eval_multiset_prod, Multiset.map_map] at h
  rw [← h, ← mul_assoc, inv_mul_cancel₀ (leadingCoeff_ne_zero.2 hQ), one_mul]
  exact congrArg Multiset.prod (Multiset.map_congr rfl fun z _ ↦ by simp)

/-- **The fibre identity** (Schinzel, Lemma 9 (iii), p. 32). Let `L` be algebraically closed and
`G ∘ A = H ∘ B` with `deg A`, `deg B` coprime, `deg G = deg B > 0` and `B' ≠ 0`. For every
`x ∈ L`, the values `A(t)` at the roots `t` of `B - x`, counted with multiplicity, are the roots
of `G - H(x)`, counted with multiplicity. -/
theorem roots_sub_C_map_eval_eq [IsAlgClosed L] {G A H B : L[X]}
    (hcop : Nat.Coprime A.natDegree B.natDegree) (hGB : G.natDegree = B.natDegree)
    (hB : 0 < B.natDegree) (hB' : derivative B ≠ 0) (hcomp : G.comp A = H.comp B) (x : L) :
    (B - C x).roots.map A.eval = (G - C (H.eval x)).roots := by
  classical
  set K := AlgebraicClosure (_root_.RatFunc L)
  set w : K := algebraMap (_root_.RatFunc L) K _root_.RatFunc.X
  have hw : Transcendental L w :=
    (transcendental_algebraMap_iff (algebraMap (_root_.RatFunc L) K).injective).2
      _root_.RatFunc.transcendental_X
  set ι : L[X] →+* K := (aeval w : L[X] →ₐ[L] K).toRingHom
  have hι : Function.Injective ι := transcendental_iff_injective.1 hw
  have hιC : ι.comp C = algebraMap L K := RingHom.ext fun a ↦ by simp [ι]
  set n := A.natDegree
  have hG0 : 0 < G.natDegree := hGB ▸ hB
  have hlcB : B.leadingCoeff ≠ 0 := leadingCoeff_ne_zero.2 (ne_zero_of_natDegree_gt hB)
  have hlcG : G.leadingCoeff ≠ 0 := leadingCoeff_ne_zero.2 (ne_zero_of_natDegree_gt hG0)
  set κ := B.leadingCoeff ^ n * G.leadingCoeff⁻¹
  have hgd : ∀ (φ : L →+* K) (y : K), (C y - A.map φ).natDegree ≤ n := fun φ y ↦
    (natDegree_sub_le _ _).trans (max_le (by rw [natDegree_C]; exact Nat.zero_le _)
      (natDegree_map_le))
  have hgd' : ∀ y : L, (C y - A).natDegree ≤ n := fun y ↦
    (natDegree_sub_le _ _).trans (max_le (by rw [natDegree_C]; exact Nat.zero_le _) le_rfl)
  have key : ∀ y : L, B.leadingCoeff ^ n * ((B - C x).roots.map fun t ↦ y - A.eval t).prod =
      κ * (G.eval y - H.eval x) := by
    intro y
    set f₁ : L[X][X] := B.map C - C X
    set g₁ : L[X][X] := C (C y) - A.map C
    -- the resultant as a polynomial in the second variable
    have hρ : resultant f₁ g₁ B.natDegree n = C κ * (C (G.eval y) - H) := by
      apply hι
      rw [← resultant_map_map]
      have hf : f₁.map ι = B.map (algebraMap L K) - C w := by
        simp only [f₁, Polynomial.map_sub, Polynomial.map_map, hιC, map_C]
        congr 2
        simp [ι]
      have hg : g₁.map ι = C (algebraMap L K y) - A.map (algebraMap L K) := by
        simp only [g₁, Polynomial.map_sub, Polynomial.map_map, hιC, map_C]
        congr 2
        simp [ι]
      have hfd : (B.map (algebraMap L K) - C w).natDegree = B.natDegree := by
        rw [natDegree_sub_C, natDegree_map]
      rw [hf, hg, ← hfd, resultant_eq_prod_eval _ _ n (hgd _ _) (IsAlgClosed.splits _),
        leadingCoeff_sub_C' (by rw [natDegree_map]; exact hB), leadingCoeff_map]
      have hm : (B.map (algebraMap L K) - C w).roots.map
          (fun θ ↦ eval θ (C (algebraMap L K y) - A.map (algebraMap L K))) =
          ((B.map (algebraMap L K) - C w).roots.map fun θ ↦ aeval θ A).map
            fun z ↦ algebraMap L K y - z := by
        rw [Multiset.map_map]
        refine Multiset.map_congr rfl fun θ _ ↦ ?_
        simp [eval_map_algebraMap]
      have hQ0 : G.map (algebraMap L K) - C (aeval w H) ≠ 0 :=
        ne_zero_of_natDegree_gt (n := 0) (by rw [natDegree_sub_C, natDegree_map]; exact hG0)
      rw [hm, map_aeval_roots_eq_of_transcendental hcop hGB hB hB' hcomp hw,
        prod_roots_sub_eq hQ0, leadingCoeff_sub_C' (by rw [natDegree_map]; exact hG0),
        leadingCoeff_map, eval_sub, eval_C, eval_map_algebraMap, aeval_algebraMap_apply]
      simp [ι, κ, map_mul, map_pow, map_inv₀]
      ring
    -- specialization at `x`
    have hx := congrArg (evalRingHom x) hρ
    rw [← resultant_map_map] at hx
    have hev : (evalRingHom x).comp C = RingHom.id L := RingHom.ext fun a ↦ by simp
    have hf : f₁.map (evalRingHom x) = B - C x := by
      simp only [f₁, Polynomial.map_sub, Polynomial.map_map, hev, Polynomial.map_id, map_C,
        coe_evalRingHom, eval_X]
    have hg : g₁.map (evalRingHom x) = C y - A := by
      simp only [g₁, Polynomial.map_sub, Polynomial.map_map, hev, Polynomial.map_id, map_C,
        coe_evalRingHom, eval_C]
    have hfd : (B - C x).natDegree = B.natDegree := natDegree_sub_C
    rw [hf, hg, ← hfd, resultant_eq_prod_eval _ _ n (hgd' y) (IsAlgClosed.splits _),
      leadingCoeff_sub_C' hB] at hx
    convert hx using 2
    · exact congrArg Multiset.prod (Multiset.map_congr rfl fun t _ ↦ by simp)
    · simp [κ]
  -- the polynomial identity
  have hpoly : ((B - C x).roots.map fun t ↦ X - C (A.eval t)).prod =
      C G.leadingCoeff⁻¹ * (G - C (H.eval x)) := by
    refine Polynomial.funext fun y ↦ ?_
    have h := key y
    simp only [eval_multiset_prod, Multiset.map_map, Function.comp_def, eval_sub, eval_X,
      eval_C, eval_mul]
    have h' : B.leadingCoeff ^ n * ((B - C x).roots.map fun t ↦ y - A.eval t).prod =
        B.leadingCoeff ^ n * (G.leadingCoeff⁻¹ * (G.eval y - H.eval x)) := by
      rw [h, mul_assoc]
    exact mul_left_cancel₀ (pow_ne_zero n hlcB) h'
  have h := congrArg roots hpoly
  have hm : ((B - C x).roots.map fun t ↦ X - C (A.eval t)) =
      ((B - C x).roots.map A.eval).map fun a ↦ X - C a := by
    rw [Multiset.map_map]
    rfl
  rwa [roots_C_mul _ (inv_ne_zero hlcG), hm, roots_multiset_prod_X_sub_C] at h

/-- **Multiplicities over a point of the curve** (Schinzel, Lemma 9 (iii), p. 32). In the
situation of `POLY.Polynomial.roots_sub_C_map_eval_eq`, for `x, y ∈ L` the multiplicities of the
roots `t` of `B - x` with `A(t) = y` add up to the multiplicity of `y` as a root of
`G - H(x)`. -/
theorem sum_rootMultiplicity_filter_eq [IsAlgClosed L] [DecidableEq L] {G A H B : L[X]}
    (hcop : Nat.Coprime A.natDegree B.natDegree) (hGB : G.natDegree = B.natDegree)
    (hB : 0 < B.natDegree) (hB' : derivative B ≠ 0) (hcomp : G.comp A = H.comp B) (x y : L) :
    ∑ t ∈ (B - C x).roots.toFinset.filter (fun t ↦ A.eval t = y),
      (B - C x).rootMultiplicity t = (G - C (H.eval x)).rootMultiplicity y := by
  rw [← count_roots, ← roots_sub_C_map_eval_eq hcop hGB hB hB' hcomp x, Multiset.count_map,
    ← Multiset.toFinset_sum_count_eq, Multiset.toFinset_filter]
  refine Finset.sum_congr (by simp only [eq_comm]) fun t ht ↦ ?_
  rw [Multiset.count_filter, count_roots]
  exact (ite_eq_left (Finset.mem_filter.1 ht).2).symm

end Polynomial

end POLY
