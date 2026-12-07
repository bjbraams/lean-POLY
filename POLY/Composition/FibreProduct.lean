/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import Mathlib.RingTheory.LaurentSeries
public import POLY.Composition.LocalMonodromy
public import POLY.Composition.Engstrom

import Mathlib.FieldTheory.IsAlgClosed.Basic
import Mathlib.RingTheory.RootsOfUnity.AlgebraicallyClosed

/-!
# Ramification in the fibre product of `G ∘ A = H ∘ B`

Let `f = G ∘ A = H ∘ B` with `deg A = n`, `deg B = m` coprime. Then `F(A, B) = F(t)` (Engstrom's
theorem), so a point `t` is determined by `(A(t), B(t))`. Over an algebraically closed field in
which `(mn)!` is invertible this gives the local structure of the fibre product
`G(y) = H(x)` above a point `c` of the `f`-line (a polynomial form of Abhyankar's lemma,
Zieve–Müller, Lemma 3.1): if `y₀` is a root of `G - c` of multiplicity `r` and `x₀` a root of
`H - c` of multiplicity `s`, then

* every root `ξ` of `f - c` with `A(ξ) = y₀`, `B(ξ) = x₀` has multiplicity `lcm(r, s)`;
* there are exactly `gcd(r, s)` such roots.

The proof expands the roots of `P(x) = c + X ^ M`, `M = (mn)!`, for `P = f, G, H` as power series
in `X` (`POLY.Polynomial.exists_powerSeries_roots`). The substitution `X ↦ ζ_M X` permutes the
roots of `P` near a root of `P - c` of multiplicity `e` in a cycle of length `e`, and
`w ↦ (A(w), B(w))` maps the roots of `f` injectively, hence bijectively, and equivariantly onto
pairs of roots of `G` and `H`.

## Main results

* `POLY.RatFunc.adjoin_pair_eq_top_of_comp_eq`: `F(A, B) = F(t)`.
* `POLY.RatFunc.eq_of_aeval_eq_of_adjoin_eq_top`: a transcendental `w` is determined by
  `(A(w), B(w))`.
* `POLY.Polynomial.rootMultiplicity_comp_sub_C`: multiplicities multiply under composition.
* `POLY.Polynomial.rootMultiplicity_eq_lcm_of_comp_eq`,
  `POLY.Polynomial.card_filter_roots_eq_gcd_of_comp_eq`: Abhyankar's lemma for the fibre
  product.

## References

* M. E. Zieve and P. Müller, *On Ritt's polynomial decomposition theorems*, arXiv:0807.3578
  (2008), Lemma 3.1 and the Appendix.
* A. Schinzel, *Polynomials with Special Regard to Reducibility*, Cambridge University Press
  (2000), Theorem 5 (Engstrom), p. 18, and §1.4, Lemmas 9–10, pp. 32–34.
-/

public section

open Polynomial IntermediateField

namespace POLY

namespace RatFunc

open POLY.Polynomial

variable {F : Type*} [Field F]

/-- The image of a polynomial in the field of rational functions. -/
local notation "↑ₚ" p => algebraMap F[X] (_root_.RatFunc F) p

/-- If `G ∘ A = H ∘ B` with `deg A`, `deg B` coprime and `deg (G ∘ A) ≠ 0` in `F`, then
`F(A, B) = F(t)`; this is Engstrom's theorem (Schinzel, Theorem 5, p. 18). -/
theorem adjoin_pair_eq_top_of_comp_eq {G A H B : F[X]} (hA : 0 < A.natDegree)
    (hB : 0 < B.natDegree) (hcop : Nat.Coprime A.natDegree B.natDegree)
    (hcomp : G.comp A = H.comp B) (hf : 0 < (G.comp A).natDegree)
    (hchar : ((G.comp A).natDegree : F) ≠ 0) : F⟮↑ₚ A, ↑ₚ B⟯ = ⊤ := by
  obtain ⟨-, D, -, hD, -, hDdeg⟩ := engstrom hA hB
    ⟨G.comp A, hf, hchar, comp_mem_adjoin G A, hcomp ▸ comp_mem_adjoin H B⟩
  rw [hD, hcop.gcd_eq_one] at *
  have hX : F⟮↑ₚ (X : F[X])⟯ = F⟮↑ₚ D⟯ :=
    (adjoin_polynomial_eq_iff X D).2 ⟨D, hDdeg, (comp_X).symm⟩
  rw [← hX, _root_.RatFunc.algebraMap_X]
  exact _root_.RatFunc.adjoin_X

/-- **Points of the fibre product.** If `F(A, B) = F(t)`, then a transcendental element `w` of a
field extension of `F` is determined by `A(w)` and `B(w)`. -/
theorem eq_of_aeval_eq_of_adjoin_eq_top {A B : F[X]} (htop : F⟮↑ₚ A, ↑ₚ B⟯ = ⊤) {E : Type*}
    [Field E] [Algebra F E] {w w' : E} (hw : Transcendental F w) (hw' : Transcendental F w')
    (hA : aeval w A = aeval w' A) (hB : aeval w B = aeval w' B) : w = w' := by
  set φ := ratFuncLift hw
  set φ' := ratFuncLift hw'
  let K : IntermediateField F (_root_.RatFunc F) :=
    (AlgHom.equalizer φ φ').toIntermediateField fun x hx ↦ by
      simp only [AlgHom.mem_equalizer, map_inv₀] at hx ⊢
      rw [hx]
  have hle : F⟮↑ₚ A, ↑ₚ B⟯ ≤ K := by
    rw [adjoin_le_iff]
    rintro _ (rfl | rfl)
    · change φ _ = φ' _
      rw [ratFuncLift_algebraMap, ratFuncLift_algebraMap, hA]
    · change φ _ = φ' _
      rw [ratFuncLift_algebraMap, ratFuncLift_algebraMap, hB]
  have hXK : (_root_.RatFunc.X : _root_.RatFunc F) ∈ K := hle (htop ▸ trivial)
  have h : φ _root_.RatFunc.X = φ' _root_.RatFunc.X := hXK
  rwa [← _root_.RatFunc.algebraMap_X, ratFuncLift_algebraMap, ratFuncLift_algebraMap, aeval_X,
    aeval_X] at h

end RatFunc

namespace Polynomial

variable {L : Type*} [Field L]

/-- **Multiplicities multiply under composition**: if `ξ` is a root of `A - A(ξ)` of
multiplicity `k` and `A(ξ)` a root of `G - c` of multiplicity `r`, then `ξ` is a root of
`G ∘ A - c` of multiplicity `r k`. -/
theorem rootMultiplicity_comp_sub_C {G A : L[X]} {c : L} (hG : G - C c ≠ 0)
    (hA : 0 < A.natDegree) (ξ : L) :
    (G.comp A - C c).rootMultiplicity ξ =
      (G - C c).rootMultiplicity (A.eval ξ) * (A - C (A.eval ξ)).rootMultiplicity ξ := by
  set y := A.eval ξ
  have hA0 : A - C y ≠ 0 := fun h ↦ by
    have := natDegree_sub_C (p := A) (a := y)
    rw [h, natDegree_zero] at this
    omega
  obtain ⟨g, hg, hgy⟩ := exists_eq_pow_rootMultiplicity_mul_and_not_dvd (G - C c) hG y
  obtain ⟨h, hh, hhξ⟩ := exists_eq_pow_rootMultiplicity_mul_and_not_dvd (A - C y) hA0 ξ
  set r := (G - C c).rootMultiplicity y
  set k := (A - C y).rootMultiplicity ξ
  have hgy' : g.eval y ≠ 0 := fun h0 ↦ hgy (dvd_iff_isRoot.2 h0)
  have hhξ' : h.eval ξ ≠ 0 := fun h0 ↦ hhξ (dvd_iff_isRoot.2 h0)
  have hcomp : G.comp A - C c = (h ^ r * g.comp A) * (X - C ξ) ^ (r * k) := by
    have e1 : G.comp A - C c = (G - C c).comp A := by rw [sub_comp, C_comp]
    have e2 : (X - C y).comp A = A - C y := by rw [sub_comp, X_comp, C_comp]
    rw [e1, hg, mul_comp, pow_comp, e2, hh, mul_pow, ← pow_mul]
    ring
  have hu : (h ^ r * g.comp A).eval ξ ≠ 0 := by
    rw [eval_mul, eval_pow, eval_comp]
    exact mul_ne_zero (pow_ne_zero _ hhξ') hgy'
  have hu0 : h ^ r * g.comp A ≠ 0 := fun h0 ↦ hu (by rw [h0, eval_zero])
  rw [hcomp, rootMultiplicity_mul_X_sub_C_pow hu0, rootMultiplicity_eq_zero hu, zero_add]

section PowerSeries

open scoped _root_.LaurentSeries _root_.PowerSeries

/-- The constant term of `P(w)` is `P` evaluated at the constant term of `w`. -/
theorem constantCoeff_aeval (w : L⟦X⟧) (P : L[X]) :
    PowerSeries.constantCoeff (aeval w P) = P.eval (PowerSeries.constantCoeff w) := by
  rw [aeval_def, hom_eval₂]
  have h : (PowerSeries.constantCoeff (R := L)).comp (algebraMap L L⟦X⟧) = RingHom.id L :=
    RingHom.ext fun r ↦ by rw [powerSeries_algebraMap_eq]; simp
  rw [h]
  rfl

/-- **Completeness of a list of roots.** If `w` lists `deg P` distinct power series with
`P(w i) = τ`, then every power series `v` with `P(v) = τ` is in the list. -/
theorem exists_eq_of_aeval_eq {P : L[X]} (hP : 0 < P.natDegree) {ι : Type*} [Fintype ι]
    {w : ι → L⟦X⟧} (hw : Function.Injective w) {τ : L⟦X⟧} (hroot : ∀ i, aeval (w i) P = τ)
    (hcard : Fintype.card ι = P.natDegree) {v : L⟦X⟧} (hv : aeval v P = τ) : ∃ i, w i = v := by
  classical
  set Q := P.map (algebraMap L L⟦X⟧) - Polynomial.C τ
  have hQdeg : Q.natDegree = P.natDegree := by
    rw [natDegree_sub_C, natDegree_map]
  have hQ0 : Q ≠ 0 := fun h ↦ by rw [h, natDegree_zero] at hQdeg; omega
  have hmem : ∀ u, aeval u P = τ → u ∈ Q.roots.toFinset := fun u hu ↦ by
    rw [Multiset.mem_toFinset, mem_roots hQ0, IsRoot, eval_sub, eval_map_algebraMap, hu,
      eval_C, sub_self]
  by_contra hne
  push Not at hne
  have hsub : insert v (Finset.univ.image w) ⊆ Q.roots.toFinset := by
    intro u hu
    rcases Finset.mem_insert.1 hu with rfl | hu
    · exact hmem _ hv
    · obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 hu
      exact hmem _ (hroot i)
  have hnot : v ∉ Finset.univ.image w := fun h ↦ by
    obtain ⟨i, -, hi⟩ := Finset.mem_image.1 h
    exact hne i hi
  have := (Finset.card_le_card hsub).trans ((Multiset.toFinset_card_le _).trans (card_roots' Q))
  rw [Finset.card_insert_of_notMem hnot, Finset.card_image_of_injective _ hw, Finset.card_univ,
    hcard, hQdeg] at this
  omega

/-- The number of elements `⟨ξ, a⟩` with `q ξ` in the index type of
`POLY.Polynomial.exists_powerSeries_roots`. -/
theorem card_filter_sigma_roots [DecidableEq L] {F : L[X]}
    [∀ ξ : F.roots.toFinset, NeZero (F.rootMultiplicity (ξ : L))] (q : L → Prop)
    [DecidablePred q] :
    (Finset.univ.filter fun i : (Σ ξ : F.roots.toFinset, ZMod (F.rootMultiplicity (ξ : L))) ↦
      q i.1).card = ∑ x ∈ F.roots.toFinset.filter q, F.rootMultiplicity x := by
  rw [Finset.card_eq_sum_ones, Finset.sum_filter, Fintype.sum_sigma, Finset.sum_filter]
  rw [← Finset.sum_coe_sort F.roots.toFinset]
  refine Finset.sum_congr rfl fun ξ _ ↦ ?_
  split_ifs <;> simp

/-- `c + X ^ M` is transcendental over `L` as a Laurent series, for `M ≠ 0`. -/
theorem transcendental_coe_C_add_X_pow [IsAlgClosed L] (c : L) {M : ℕ} (hM : M ≠ 0) :
    Transcendental L ((PowerSeries.C c + PowerSeries.X ^ M : L⟦X⟧) : L⸨X⸩) :=
  transcendental_of_notMem_range fun ⟨r, hr⟩ ↦ by
    have h := congrArg (HahnSeries.coeff · (M : ℤ)) hr
    have hC : ∀ r : L, PowerSeries.coeff M (PowerSeries.C r) = 0 := fun r ↦ by
      rw [PowerSeries.coeff_C, ite_eq_right_iff.2 fun h ↦ absurd h hM]
    rw [← ofPowerSeries_comp_C, RingHom.comp_apply, HahnSeries.ofPowerSeries_apply_coeff,
      HahnSeries.ofPowerSeries_apply_coeff, hC, map_add, hC, PowerSeries.coeff_X_pow_self,
      zero_add] at h
    exact zero_ne_one h

/-- The multiplicity of a root is nonzero, as an instance family for the index types of
`POLY.Polynomial.exists_powerSeries_roots`. -/
theorem neZero_rootMultiplicity [DecidableEq L] {F : L[X]} (hF : F ≠ 0)
    (ξ : F.roots.toFinset) : NeZero (F.rootMultiplicity (ξ : L)) :=
  ⟨((rootMultiplicity_pos hF).2 (isRoot_of_mem_roots (Multiset.mem_toFinset.1 ξ.2))).ne'⟩

/-- In `Σ ξ, ZMod (e ξ)`, adding `k` to the second component fixes `⟨ξ, a⟩` exactly when
`e ξ ∣ k`. -/
theorem sigma_mk_add_natCast_eq_iff {R : Type*} {e : R → ℕ} (ξ : R) (a : ZMod (e ξ))
    (k : ℕ) : (⟨ξ, a + k⟩ : Σ ξ, ZMod (e ξ)) = ⟨ξ, a⟩ ↔ e ξ ∣ k := by
  rw [Sigma.mk.inj_iff, heq_iff_eq, add_eq_left, ZMod.natCast_eq_zero_iff]
  exact and_iff_right rfl

/-- A nonconstant polynomial minus a constant is nonzero. -/
theorem sub_C_ne_zero_of_natDegree_pos {P : L[X]} (hP : 0 < P.natDegree) (c : L) :
    P - C c ≠ 0 := fun h ↦ by
  have := natDegree_sub_C (p := P) (a := c)
  rw [h, natDegree_zero] at this
  omega

/-- **Abhyankar's lemma for the fibre product of `G ∘ A = H ∘ B`** (Zieve–Müller, Lemma 3.1).
Let `L` be algebraically closed, `G ∘ A = H ∘ B` with `deg A = deg H` and `deg A`, `deg B`
coprime, and `(deg (G ∘ A))!` invertible in `L`. Let `c ∈ L`. Then every root `ξ` of
`G ∘ A - c` has multiplicity `lcm(r, s)`, where `r` and `s` are the multiplicities of `A(ξ)` and
`B(ξ)` as roots of `G - c` and `H - c`; and for roots `y` of `G - c` and `x` of `H - c` of
multiplicities `r`, `s` there are exactly `gcd(r, s)` roots `ξ` with `A(ξ) = y` and
`B(ξ) = x`. -/
theorem lcm_and_gcd_of_comp_eq [IsAlgClosed L] [DecidableEq L] {G A H B : L[X]}
    (hA : 0 < A.natDegree) (hB : 0 < B.natDegree) (hG : 0 < G.natDegree)
    (hAH : A.natDegree = H.natDegree) (hcop : Nat.Coprime A.natDegree B.natDegree)
    (hcomp : G.comp A = H.comp B) (hchar : ((G.comp A).natDegree.factorial : L) ≠ 0) (c : L) :
    (∀ ξ, (G.comp A - C c).IsRoot ξ → (G.comp A - C c).rootMultiplicity ξ =
      Nat.lcm ((G - C c).rootMultiplicity (A.eval ξ)) ((H - C c).rootMultiplicity (B.eval ξ))) ∧
    ∀ y x, (G - C c).IsRoot y → (H - C c).IsRoot x →
      ((G.comp A - C c).roots.toFinset.filter fun ξ ↦ A.eval ξ = y ∧ B.eval ξ = x).card =
        Nat.gcd ((G - C c).rootMultiplicity y) ((H - C c).rootMultiplicity x) := by
  have hfH : (G.comp A).natDegree = H.natDegree * B.natDegree := by rw [hcomp, natDegree_comp]
  set f := G.comp A with hf_def
  have hH : 0 < H.natDegree := hAH ▸ hA
  have hfG : f.natDegree = G.natDegree * A.natDegree := natDegree_comp
  have hf : 0 < f.natDegree := hfG ▸ Nat.mul_pos hG hA
  set N := f.natDegree
  have hNL : (N : L) ≠ 0 := fun h ↦ hchar (by
    obtain ⟨k, hk⟩ := Nat.dvd_factorial hf le_rfl
    rw [hk, Nat.cast_mul, h, zero_mul])
  have htop := RatFunc.adjoin_pair_eq_top_of_comp_eq hA hB hcop hcomp hf hNL
  set M := N.factorial
  have : NeZero (M : L) := ⟨hchar⟩
  obtain ⟨ζ, hζ⟩ := HasEnoughRootsOfUnity.exists_isPrimitiveRoot L M
  have hdvd : ∀ P : L[X], P.natDegree ≤ N → ∀ k, 0 < k → k ≤ P.natDegree → k ∣ M :=
    fun P hP k hk hkP ↦ Nat.dvd_factorial hk (hkP.trans hP)
  have hGN : G.natDegree ≤ N := hfG ▸ Nat.le_mul_of_pos_right _ hA
  have hHN : H.natDegree ≤ N := hfH ▸ Nat.le_mul_of_pos_right _ hB
  obtain ⟨wf, hwf, hrf, hcf, hsf⟩ := exists_powerSeries_roots hf hchar (hdvd f le_rfl) hζ c
  obtain ⟨wG, hwG, hrG, hcG, hsG⟩ := exists_powerSeries_roots hG hchar (hdvd G hGN) hζ c
  obtain ⟨wH, hwH, hrH, hcH, hsH⟩ := exists_powerSeries_roots hH hchar (hdvd H hHN) hζ c
  have := neZero_rootMultiplicity (sub_C_ne_zero_of_natDegree_pos hf c)
  have := neZero_rootMultiplicity (sub_C_ne_zero_of_natDegree_pos hG c)
  have := neZero_rootMultiplicity (sub_C_ne_zero_of_natDegree_pos hH c)
  have hcardf : Fintype.card (Σ ξ : (f - C c).roots.toFinset,
      ZMod ((f - C c).rootMultiplicity (ξ : L))) = N := by
    rw [← Nat.card_eq_fintype_card]; exact nat_card_sigma_roots hf c
  have hcardG : Fintype.card (Σ ξ : (G - C c).roots.toFinset,
      ZMod ((G - C c).rootMultiplicity (ξ : L))) = G.natDegree := by
    rw [← Nat.card_eq_fintype_card]; exact nat_card_sigma_roots hG c
  have hcardH : Fintype.card (Σ ξ : (H - C c).roots.toFinset,
      ZMod ((H - C c).rootMultiplicity (ξ : L))) = H.natDegree := by
    rw [← Nat.card_eq_fintype_card]; exact nat_card_sigma_roots hH c
  -- the maps `w ↦ A(w)` and `w ↦ B(w)` on the roots
  choose αm hαm using fun i ↦ exists_eq_of_aeval_eq hG hwG hrG hcardG
    (v := aeval (wf i) A) (by rw [← aeval_comp, hrf i])
  choose βm hβm using fun i ↦ exists_eq_of_aeval_eq hH hwH hrH hcardH
    (v := aeval (wf i) B) (by rw [← aeval_comp, ← hcomp, hrf i])
  have hα1 : ∀ i, ((αm i).1 : L) = A.eval (i.1 : L) := fun i ↦ by
    rw [← hcG (αm i), hαm i, constantCoeff_aeval, hcf i]
  have hβ1 : ∀ i, ((βm i).1 : L) = B.eval (i.1 : L) := fun i ↦ by
    rw [← hcH (βm i), hβm i, constantCoeff_aeval, hcf i]
  have hαk : ∀ i (k : ℕ), αm ⟨i.1, i.2 + k⟩ = ⟨(αm i).1, (αm i).2 + k⟩ := by
    intro i k
    induction k with
    | zero => simp only [Nat.cast_zero, add_zero]
    | succ k ih =>
      have h1 : αm ⟨i.1, i.2 + k + 1⟩ = ⟨(αm ⟨i.1, i.2 + k⟩).1, (αm ⟨i.1, i.2 + k⟩).2 + 1⟩ :=
        hwG (by rw [hαm, ← hsG, hαm, ← aeval_rescale, hsf ⟨i.1, i.2 + k⟩])
      rw [ih] at h1
      simp only [Nat.cast_succ, ← add_assoc]
      exact h1
  have hβk : ∀ i (k : ℕ), βm ⟨i.1, i.2 + k⟩ = ⟨(βm i).1, (βm i).2 + k⟩ := by
    intro i k
    induction k with
    | zero => simp only [Nat.cast_zero, add_zero]
    | succ k ih =>
      have h1 : βm ⟨i.1, i.2 + k + 1⟩ = ⟨(βm ⟨i.1, i.2 + k⟩).1, (βm ⟨i.1, i.2 + k⟩).2 + 1⟩ :=
        hwH (by rw [hβm, ← hsH, hβm, ← aeval_rescale, hsf ⟨i.1, i.2 + k⟩])
      rw [ih] at h1
      simp only [Nat.cast_succ, ← add_assoc]
      exact h1
  -- `w` is determined by `(A(w), B(w))`
  have hτ := transcendental_coe_C_add_X_pow c (Nat.factorial_ne_zero N)
  have htr : ∀ i, Transcendental L ((wf i : L⟦X⟧) : L⸨X⸩) := fun i ↦ by
    have h : Transcendental L (aeval ((wf i : L⟦X⟧) : L⸨X⸩) f) := by
      rw [aeval_ofPowerSeries, hrf i]; exact hτ
    exact (transcendental_aeval_iff.1 h).1
  have hinj : ∀ i j, αm i = αm j → βm i = βm j → i = j := fun i j hα hβ ↦
    hwf (HahnSeries.ofPowerSeries_injective (RatFunc.eq_of_aeval_eq_of_adjoin_eq_top htop
      (htr i) (htr j) (by rw [aeval_ofPowerSeries, aeval_ofPowerSeries, ← hαm, ← hαm, hα])
      (by rw [aeval_ofPowerSeries, aeval_ofPowerSeries, ← hβm, ← hβm, hβ])))
  -- the multiplicity of a root of `f - c` is the least common multiple
  have hkey : ∀ (i : Σ ξ : (f - C c).roots.toFinset, ZMod ((f - C c).rootMultiplicity (ξ : L)))
      (k : ℕ), (f - C c).rootMultiplicity (i.1 : L) ∣ k ↔
      (G - C c).rootMultiplicity (A.eval (i.1 : L)) ∣ k ∧
        (H - C c).rootMultiplicity (B.eval (i.1 : L)) ∣ k := by
    intro i k
    have e1 := sigma_mk_add_natCast_eq_iff
      (e := fun ξ : (f - C c).roots.toFinset ↦ (f - C c).rootMultiplicity (ξ : L)) i.1 i.2 k
    have e2 := sigma_mk_add_natCast_eq_iff
      (e := fun ξ : (G - C c).roots.toFinset ↦ (G - C c).rootMultiplicity (ξ : L))
      (αm i).1 (αm i).2 k
    have e3 := sigma_mk_add_natCast_eq_iff
      (e := fun ξ : (H - C c).roots.toFinset ↦ (H - C c).rootMultiplicity (ξ : L))
      (βm i).1 (βm i).2 k
    beta_reduce at e1 e2 e3
    rw [← hα1, ← hβ1, ← e1, ← e2, ← e3, ← hαk, ← hβk]
    exact ⟨fun h ↦ ⟨by rw [h], by rw [h]⟩, fun ⟨h1, h2⟩ ↦ hinj _ _ h1 h2⟩
  have hlcm : ∀ ξ, (f - C c).IsRoot ξ → (f - C c).rootMultiplicity ξ =
      Nat.lcm ((G - C c).rootMultiplicity (A.eval ξ)) ((H - C c).rootMultiplicity (B.eval ξ)) := by
    intro ξ hξ
    have hξR : ξ ∈ (f - C c).roots.toFinset :=
      Multiset.mem_toFinset.2 ((mem_roots (sub_C_ne_zero_of_natDegree_pos hf c)).2 hξ)
    have hk := hkey ⟨⟨ξ, hξR⟩, 0⟩
    exact Nat.dvd_antisymm ((hk _).2 ⟨Nat.dvd_lcm_left _ _, Nat.dvd_lcm_right _ _⟩)
      (Nat.lcm_dvd ((hk _).1 dvd_rfl).1 ((hk _).1 dvd_rfl).2)
  refine ⟨hlcm, fun y x hy hx ↦ ?_⟩
  -- counting the roots over `(y, x)`
  set r := (G - C c).rootMultiplicity y
  set s := (H - C c).rootMultiplicity x
  set Φ := fun i ↦ (αm i, βm i)
  have hΦ : Function.Bijective Φ := by
    refine (Fintype.bijective_iff_injective_and_card Φ).2 ⟨fun i j h ↦ hinj i j
      (congrArg Prod.fst h) (congrArg Prod.snd h), ?_⟩
    rw [Fintype.card_prod, hcardf, hcardG, hcardH, hfG, hAH]
  have h1 := card_filter_sigma_roots (F := f - C c) fun ξ ↦ A.eval ξ = y ∧ B.eval ξ = x
  have h2 : (Finset.univ.filter fun i : (Σ ξ : (f - C c).roots.toFinset,
      ZMod ((f - C c).rootMultiplicity (ξ : L))) ↦
        A.eval (i.1 : L) = y ∧ B.eval (i.1 : L) = x).card =
      r * s := by
    have hmap : (Finset.univ.filter fun i : (Σ ξ : (f - C c).roots.toFinset,
        ZMod ((f - C c).rootMultiplicity (ξ : L))) ↦
          A.eval (i.1 : L) = y ∧ B.eval (i.1 : L) = x).map
        ⟨Φ, hΦ.1⟩ = (Finset.univ.filter fun j : (Σ ξ : (G - C c).roots.toFinset,
          ZMod ((G - C c).rootMultiplicity (ξ : L))) ↦ (j.1 : L) = y) ×ˢ
        (Finset.univ.filter fun j : (Σ ξ : (H - C c).roots.toFinset,
          ZMod ((H - C c).rootMultiplicity (ξ : L))) ↦ (j.1 : L) = x) := by
      ext ⟨j, k⟩
      simp only [Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and,
        Finset.mem_product, Function.Embedding.coeFn_mk]
      constructor
      · rintro ⟨i, ⟨hiy, hix⟩, hi⟩
        simp only [Φ, Prod.mk.injEq] at hi
        rw [← hi.1, ← hi.2, hα1, hβ1]
        exact ⟨hiy, hix⟩
      · rintro ⟨hj, hk⟩
        obtain ⟨i, hi⟩ := hΦ.2 (j, k)
        have hi' := hi
        simp only [Φ, Prod.mk.injEq] at hi'
        exact ⟨i, ⟨by rw [← hα1, hi'.1, hj], by rw [← hβ1, hi'.2, hk]⟩, hi⟩
    rw [← Finset.card_map ⟨Φ, hΦ.1⟩, hmap, Finset.card_product,
      card_filter_sigma_roots (F := G - C c) (· = y),
      card_filter_sigma_roots (F := H - C c) (· = x), Finset.filter_eq', Finset.filter_eq',
      ite_eq_left (Multiset.mem_toFinset.2
        ((mem_roots (sub_C_ne_zero_of_natDegree_pos hG c)).2 hy)),
      ite_eq_left (Multiset.mem_toFinset.2
        ((mem_roots (sub_C_ne_zero_of_natDegree_pos hH c)).2 hx)),
      Finset.sum_singleton, Finset.sum_singleton]
  rw [h2] at h1
  have h3 : ∑ ξ ∈ (f - C c).roots.toFinset.filter (fun ξ ↦ A.eval ξ = y ∧ B.eval ξ = x),
      (f - C c).rootMultiplicity ξ =
      ((f - C c).roots.toFinset.filter (fun ξ ↦ A.eval ξ = y ∧ B.eval ξ = x)).card *
        Nat.lcm r s := by
    rw [Finset.card_eq_sum_ones, Finset.sum_mul, one_mul]
    refine Finset.sum_congr rfl fun ξ hξ ↦ ?_
    obtain ⟨hξr, hξy, hξx⟩ := Finset.mem_filter.1 hξ
    rw [hlcm ξ (isRoot_of_mem_roots (Multiset.mem_toFinset.1 hξr)), hξy, hξx]
  rw [h3, ← Nat.gcd_mul_lcm r s] at h1
  have hr : 0 < r := (rootMultiplicity_pos (sub_C_ne_zero_of_natDegree_pos hG c)).2 hy
  have hs : 0 < s := (rootMultiplicity_pos (sub_C_ne_zero_of_natDegree_pos hH c)).2 hx
  exact (Nat.eq_of_mul_eq_mul_right (Nat.lcm_pos hr hs) h1).symm

end PowerSeries

end Polynomial

end POLY
