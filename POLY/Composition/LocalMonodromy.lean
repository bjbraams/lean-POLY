/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import Mathlib.FieldTheory.PolynomialGaloisGroup
public import Mathlib.RingTheory.LaurentSeries
public import POLY.Composition.Monodromy

import Mathlib.FieldTheory.IsAlgClosed.Basic
import Mathlib.FieldTheory.Minpoly.Field
import Mathlib.RingTheory.RootsOfUnity.AlgebraicallyClosed
import POLY.Composition.PowerSeriesRoot
import TauCeti.RingTheory.LaurentSeries.Rescale

/-!
# Local monodromy of `f(x) - t`

Let `L` be an algebraically closed field and `f ∈ L[x]` a polynomial of degree `n` with `n`
invertible in `L`. Expanding the roots of `f(x) - t` as Laurent series in a local parameter at a
point of the `t`-line exhibits explicit elements of the monodromy group `G_f`, the Galois group of
`f(x) - t` over `L(t)` (Schinzel, §1.5, Lemmas 6 and 7):

* at `t = ∞`, with `t = X ^ (-n)`, the roots are `X ^ (-1) v(X)` with `v ∈ L⟦X⟧` and
  `v(0) ^ n = 1 / lc(f)`, and the substitution `X ↦ ζₙ X` permutes them in one `n`-cycle;
* at a finite point `t = c`, with `t = c + X ^ m`, the roots near a root `ξ` of `f - c` of
  multiplicity `e` are `ξ + X ^ (m / e) v(X)`, and `X ↦ ζₘ X` permutes them in a cycle of length
  `e`.

The power series `v` come from Hensel's lemma (`POLY.PowerSeries.existsUnique_eval_eq_one`), and
the substitution `X ↦ ζ X` is `TauCeti.LaurentSeries.rescale`. An automorphism of a field `E ⊇ L(t)`
that permutes a full set of roots of `f(x) - t` in `E` restricts to an element of `G_f` acting in
the same way (`POLY.Polynomial.exists_gal_smul_eq_of_perm`).

## Main results

* `POLY.Polynomial.exists_gal_smul_eq_of_perm`: an automorphism permuting a full set of roots in
  an extension gives an element of the Galois group with the same action.

## References

* A. Schinzel, *Polynomials with Special Regard to Reducibility*, Cambridge University Press
  (2000), §1.5, Lemmas 6 and 7, pp. 55–56.
-/

public section

open Polynomial

namespace POLY

namespace Polynomial

section Restrict

variable {K E : Type*} [Field K] [Field E] [Algebra K E]

/-- **Restricting an automorphism that permutes the roots.** Let `x : ι → E` list `deg P`
distinct roots of `P ≠ 0` in an extension `E` of `K`, and let `σ ∈ Gal(E/K)` permute them
according to `s`. Then some element of the Galois group of `P` permutes the roots of `P` in its
splitting field in the same way. -/
theorem exists_gal_smul_eq_of_perm {P : K[X]} (hP : P ≠ 0) {ι : Type*} [Fintype ι] {x : ι → E}
    (hx : Function.Injective x) (hroot : ∀ i, aeval (x i) P = 0)
    (hcard : Fintype.card ι = P.natDegree) (σ : E ≃ₐ[K] E) (s : Equiv.Perm ι)
    (hσ : ∀ i, σ (x i) = x (s i)) :
    ∃ (g : P.Gal) (ε : ι ≃ P.rootSet P.SplittingField), ∀ i, g • ε i = ε (s i) := by
  classical
  have hP' : P.map (algebraMap K E) ≠ 0 := (Polynomial.map_ne_zero_iff
    (algebraMap K E).injective).2 hP
  have hmem : ∀ i, x i ∈ P.rootSet E := fun i ↦ (mem_rootSet_of_ne hP).2 (hroot i)
  have hsub : Finset.univ.image x ≤ (P.map (algebraMap K E)).roots.toFinset := by
    intro y hy
    obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 hy
    rw [Multiset.mem_toFinset, mem_roots hP', IsRoot, eval_map_algebraMap]
    exact hroot i
  have hcard_le : (P.map (algebraMap K E)).roots.toFinset.card ≤ (Finset.univ.image x).card := by
    rw [Finset.card_image_of_injective _ hx, Finset.card_univ, hcard]
    exact (Multiset.toFinset_card_le _).trans ((card_roots' _).trans (natDegree_map _).le)
  have heq := Finset.eq_of_subset_of_card_le hsub hcard_le
  have hle : P.natDegree ≤ (P.map (algebraMap K E)).roots.card := by
    rw [← hcard, ← Finset.card_univ, ← Finset.card_image_of_injective _ hx, heq]
    exact Multiset.toFinset_card_le _
  have hsplit : (P.map (algebraMap K E)).Splits := by
    rw [splits_iff_card_roots, natDegree_map]
    exact le_antisymm ((card_roots' _).trans (natDegree_map _).le) hle
  have : Fact (P.map (algebraMap K E)).Splits := ⟨hsplit⟩
  let x' : ι → P.rootSet E := fun i ↦ ⟨x i, hmem i⟩
  have hbij : Function.Bijective x' := by
    refine ⟨fun i j h ↦ hx (congrArg Subtype.val h), fun y ↦ ?_⟩
    have hy : (y : E) ∈ (P.map (algebraMap K E)).roots.toFinset := by
      rw [Multiset.mem_toFinset, mem_roots hP', IsRoot, eval_map_algebraMap]
      exact (mem_rootSet'.1 y.2).2
    rw [← heq] at hy
    obtain ⟨i, -, hi⟩ := Finset.mem_image.1 hy
    exact ⟨i, Subtype.ext hi⟩
  let ε : ι ≃ P.rootSet P.SplittingField :=
    (Equiv.ofBijective x' hbij).trans (Gal.rootsEquivRootsAux P E).symm
  refine ⟨Gal.restrict P E σ, ε, fun i ↦ ?_⟩
  have h1 : Gal.restrict P E σ • x' i = x' (s i) := Subtype.ext (by
    rw [Gal.restrict_smul]
    exact hσ i)
  have h2 : ∀ (g : P.Gal) (y : P.rootSet E), g • (Gal.rootsEquivRootsAux P E).symm y =
      (Gal.rootsEquivRootsAux P E).symm (g • y) := fun g y ↦ by
    rw [Gal.smul_def, Equiv.symm_apply_apply]
  simp only [ε, Equiv.trans_apply, Equiv.ofBijective_apply, h2, h1]

end Restrict

section Expansion

open scoped _root_.LaurentSeries _root_.PowerSeries

variable {L : Type*} [Field L]

/-- An element of an extension of an algebraically closed field `L` that does not lie in `L` is
transcendental over `L`. -/
theorem transcendental_of_notMem_range [IsAlgClosed L] {A : Type*} [Field A] [Algebra L A]
    {τ : A} (h : τ ∉ Set.range (algebraMap L A)) : Transcendental L τ := fun halg ↦
  h (minpoly.mem_range_of_degree_eq_one L τ
    (IsAlgClosed.degree_eq_one_of_irreducible L (minpoly.irreducible halg.isIntegral)))

/-- The embedding of power series into Laurent series composed with the constants is the algebra
map. -/
theorem ofPowerSeries_comp_C :
    (HahnSeries.ofPowerSeries ℤ L).comp PowerSeries.C = algebraMap L L⸨X⸩ :=
  RingHom.ext fun r ↦ by
    rw [RingHom.comp_apply, HahnSeries.algebraMap_apply']
    rfl

/-- The polynomial `V ↦ X ^ n f(V / X)` over `L⟦X⟧`, `n = deg f`, whose solutions `v` of
`H(v) = 1` give the roots `v / X` of `f(x) = X ^ (-n)`. -/
noncomputable def infinityPoly (f : L[X]) : L⟦X⟧[X] :=
  (f.map PowerSeries.C).scaleRoots PowerSeries.X

/-- Modulo `X`, the polynomial `X ^ n f(V / X)` is `lc(f) V ^ n`. -/
theorem map_constantCoeff_infinityPoly (f : L[X]) :
    (infinityPoly f).map PowerSeries.constantCoeff = C f.leadingCoeff * X ^ f.natDegree := by
  ext k
  rw [infinityPoly, coeff_map, coeff_scaleRoots, coeff_C_mul_X_pow,
    natDegree_map_eq_of_injective (PowerSeries.C_injective (R := L)), coeff_map, map_mul,
    PowerSeries.constantCoeff_C, map_pow, PowerSeries.constantCoeff_X]
  rcases lt_trichotomy k f.natDegree with hk | rfl | hk
  · rw [zero_pow (by omega), mul_zero, ite_eq_right_iff.2 fun h ↦ absurd h hk.ne]
  · rw [Nat.sub_self, pow_zero, mul_one, ite_eq_left_iff.2 fun h ↦ absurd rfl h, coeff_natDegree]
  · rw [coeff_eq_zero_of_natDegree_lt hk, zero_mul, ite_eq_right_iff.2 fun h ↦ absurd h hk.ne']

/-- The solutions of `X ^ n f(V / X) = 1` are the `v` with `f(v / X) = X ^ (-n)`. -/
theorem eval_infinityPoly_eq_one_iff (f : L[X]) (v : L⟦X⟧) :
    (infinityPoly f).eval v = 1 ↔
      aeval (HahnSeries.single (-1 : ℤ) (1 : L) * (v : L⸨X⸩)) f =
        HahnSeries.single (-(f.natDegree : ℤ)) 1 := by
  set φ := HahnSeries.ofPowerSeries ℤ L
  have key := scaleRoots_eval₂_mul (p := f.map PowerSeries.C) φ
    (HahnSeries.single (-1 : ℤ) (1 : L) * (v : L⸨X⸩)) PowerSeries.X
  rw [← mul_assoc, HahnSeries.ofPowerSeries_X, HahnSeries.single_mul_single, add_neg_cancel,
    one_mul, HahnSeries.single_zero_one, one_mul, eval₂_at_apply, eval₂_map,
    ofPowerSeries_comp_C, ← aeval_def,
    natDegree_map_eq_of_injective (PowerSeries.C_injective (R := L)), HahnSeries.single_pow,
    one_pow, nsmul_one, ← infinityPoly] at key
  have hu : HahnSeries.single (-(f.natDegree : ℤ)) (1 : L) * HahnSeries.single (f.natDegree : ℤ) 1
      = 1 := by
    rw [HahnSeries.single_mul_single, neg_add_cancel, one_mul, HahnSeries.single_zero_one]
  constructor
  · intro h
    rw [h, map_one] at key
    rw [← one_mul (aeval _ f), ← hu, mul_assoc, ← key, mul_one]
  · intro h
    rw [h, mul_comm, hu, ← map_one φ] at key
    exact HahnSeries.ofPowerSeries_injective key

/-- `L`-algebra homomorphisms out of `L(T)` agree when they agree on `T`. -/
theorem ratFunc_algHom_ext {E : Type*} [Field E] [Algebra L E] {φ ψ : RatFunc L →ₐ[L] E}
    (h : φ RatFunc.X = ψ RatFunc.X) : φ = ψ := by
  refine IsLocalization.algHom_ext (nonZeroDivisors L[X]) (Polynomial.algHom_ext ?_)
  have hX : Algebra.algHom L L[X] (RatFunc L) X = RatFunc.X := RatFunc.algebraMap_X (K := L)
  rw [AlgHom.comp_apply, AlgHom.comp_apply, hX, h]

/-- **Monodromy from an expansion.** Let `τ` be transcendental over `L` in a field `E`, viewed as
the value of `t`, let `x : ι → E` list `deg f` distinct solutions of `f(x) = τ`, and let an
automorphism `σ` of `E` over `L` fix `τ` and permute the `x i` according to `s`. Then the
monodromy group of `f` contains an element permuting the roots of `f(Y) - t` in the same way. -/
theorem exists_gal_smul_eq_of_aeval_eq {E : Type*} [Field E] [Algebra L E] {τ : E}
    (hτ : Transcendental L τ) {f : L[X]} (hf : 0 < f.natDegree) {ι : Type*} [Fintype ι]
    {x : ι → E} (hx : Function.Injective x) (hroot : ∀ i, aeval (x i) f = τ)
    (hcard : Fintype.card ι = f.natDegree) (σ : E ≃ₐ[L] E) (hστ : σ τ = τ) (s : Equiv.Perm ι)
    (hσ : ∀ i, σ (x i) = x (s i)) :
    ∃ (g : (monodromyPoly f).Gal) (ε : ι ≃ (monodromyPoly f).rootSet
      (monodromyPoly f).SplittingField), ∀ i, g • ε i = ε (s i) := by
  set φ := ratFuncLift hτ
  have hφX : φ RatFunc.X = τ := by
    rw [← RatFunc.algebraMap_X, ratFuncLift_algebraMap, aeval_X]
  let _ : Algebra (RatFunc L) E := φ.toRingHom.toAlgebra
  have hφ : ∀ r, algebraMap (RatFunc L) E r = φ r := fun _ ↦ rfl
  have hσφ : (σ : E →ₐ[L] E).comp φ = φ := ratFunc_algHom_ext (by
    rw [AlgHom.comp_apply, hφX, AlgEquiv.coe_toAlgHom, hστ])
  let σK : E ≃ₐ[RatFunc L] E :=
    { σ.toRingEquiv with
      commutes' := fun r ↦ by
        rw [hφ]
        exact congrArg (fun F : RatFunc L →ₐ[L] E ↦ F r) hσφ }
  have hP : monodromyPoly f ≠ 0 := fun h ↦ by
    have := natDegree_monodromyPoly f
    rw [h, natDegree_zero] at this
    omega
  refine exists_gal_smul_eq_of_perm hP hx (fun i ↦ ?_)
    (hcard.trans (natDegree_monodromyPoly f).symm)
    σK s hσ
  have hcomp : (algebraMap (RatFunc L) E).comp (algebraMap L (RatFunc L)) = algebraMap L E :=
    φ.comp_algebraMap
  rw [aeval_monodromyPoly, hcomp, ← aeval_def, hroot, hφ, hφX, sub_self]

/-- The algebra map into power series is the constant map. -/
theorem powerSeries_algebraMap_eq : algebraMap L L⟦X⟧ = PowerSeries.C :=
  RingHom.ext fun r ↦ by
    rw [PowerSeries.algebraMap_apply, Algebra.algebraMap_self, RingHom.id_apply]

/-- For `f - c = (x - ξ) ^ e g`, the polynomial `V ↦ V ^ e g(ξ + X ^ q V)` over `L⟦X⟧`, whose
solutions `v` of `H(v) = 1` give the roots `ξ + X ^ q v` of `f(x) = c + X ^ (q e)`. -/
noncomputable def finitePoly (g : L[X]) (ξ : L) (e q : ℕ) : L⟦X⟧[X] :=
  X ^ e * (g.map PowerSeries.C).comp (C (PowerSeries.C ξ) + C (PowerSeries.X ^ q) * X)

/-- Modulo `X`, the polynomial `V ^ e g(ξ + X ^ q V)` is `g(ξ) V ^ e`, for `q ≠ 0`. -/
theorem map_constantCoeff_finitePoly (g : L[X]) (ξ : L) (e : ℕ) {q : ℕ} (hq : q ≠ 0) :
    (finitePoly g ξ e q).map PowerSeries.constantCoeff = C (g.eval ξ) * X ^ e := by
  rw [finitePoly, Polynomial.map_mul, Polynomial.map_pow, map_X, map_comp, Polynomial.map_map,
    PowerSeries.constantCoeff_comp_C, Polynomial.map_id, Polynomial.map_add, map_C,
    Polynomial.map_mul, map_C, map_X, PowerSeries.constantCoeff_C, map_pow,
    PowerSeries.constantCoeff_X, zero_pow hq, map_zero, zero_mul, add_zero, comp_C, mul_comm]

/-- If `f - c = (x - ξ) ^ e g`, then `f(ξ + X ^ q v) = c + X ^ (q e) H(v)` with
`H = POLY.Polynomial.finitePoly g ξ e q`. -/
theorem aeval_add_mul_eq {f g : L[X]} {c ξ : L} {e : ℕ} (hfg : f - C c = (X - C ξ) ^ e * g)
    (q : ℕ) (v : L⟦X⟧) :
    aeval (PowerSeries.C ξ + PowerSeries.X ^ q * v) f =
      PowerSeries.C c + PowerSeries.X ^ (q * e) * (finitePoly g ξ e q).eval v := by
  have h := congrArg (aeval (PowerSeries.C ξ + PowerSeries.X ^ q * v)) hfg
  rw [map_sub, aeval_C, map_mul, map_pow, map_sub, aeval_X, aeval_C, powerSeries_algebraMap_eq,
    add_sub_cancel_left, sub_eq_iff_eq_add'] at h
  rw [h, finitePoly, eval_mul, eval_pow, eval_X, eval_comp, eval_add, eval_C, eval_mul, eval_C,
    eval_X, eval_map, ← powerSeries_algebraMap_eq, ← aeval_def, pow_mul, mul_pow]
  ring

/-- A power of a primitive `n`-th root of unity depends only on the exponent modulo `n`. -/
theorem _root_.IsPrimitiveRoot.pow_val_add_one {ζ : L} {n : ℕ} [NeZero n] (hζ : IsPrimitiveRoot ζ n)
    (i : ZMod n) : ζ ^ (i + 1).val = ζ ^ i.val * ζ := by
  have hmod : ∀ a : ℕ, ζ ^ (a % n) = ζ ^ a := fun a ↦ by
    conv_rhs => rw [← Nat.mod_add_div a n, pow_add, pow_mul, hζ.pow_eq_one, one_pow, mul_one]
  have hi : i + 1 = ((i.val + 1 : ℕ) : ZMod n) := by
    rw [Nat.cast_add, ZMod.natCast_zmod_val, Nat.cast_one]
  rw [hi, ZMod.val_natCast, hmod, pow_succ]

/-- **The monodromy group contains an `n`-cycle** (Schinzel, Lemma 6, p. 55): for `f` of degree
`n ≥ 1` over an algebraically closed field with `n ≠ 0` in the field, some element `g` of the
Galois group of `f(Y) - t` over `L(t)` moves one root to every root by its powers. The roots are
the Laurent series `X ^ (-1) v(X)` with `f(X ^ (-1) v) = X ^ (-n)`, and `g` comes from the
substitution `X ↦ ζₙ⁻¹ X`. -/
theorem exists_gal_pow_smul_eq [IsAlgClosed L] {f : L[X]} (hf : 0 < f.natDegree)
    (hn : (f.natDegree : L) ≠ 0) :
    ∃ (g : (monodromyPoly f).Gal) (x₀ : (monodromyPoly f).rootSet
      (monodromyPoly f).SplittingField), ∀ y, ∃ k : ℕ, g ^ k • x₀ = y := by
  set n := f.natDegree with hn_def
  have : NeZero n := ⟨by omega⟩
  have : NeZero (n : L) := ⟨hn⟩
  obtain ⟨ζ, hζ⟩ := HasEnoughRootsOfUnity.exists_isPrimitiveRoot L n
  have hζ0 : ζ ≠ 0 := hζ.ne_zero (NeZero.ne n)
  have hlc : f.leadingCoeff ≠ 0 := leadingCoeff_ne_zero.2 (ne_zero_of_natDegree_gt hf)
  obtain ⟨β₀, hβ₀⟩ := IsAlgClosed.exists_pow_nat_eq (f.leadingCoeff)⁻¹ hf
  have hβ₀0 : β₀ ≠ 0 := by
    rintro rfl
    rw [zero_pow (by omega)] at hβ₀
    exact (inv_ne_zero hlc) hβ₀.symm
  set β : ZMod n → L := fun i ↦ β₀ * ζ ^ i.val
  have hβ : ∀ i, f.leadingCoeff * β i ^ n = 1 := fun i ↦ by
    rw [mul_pow, hβ₀, ← pow_mul, mul_comm i.val, pow_mul, hζ.pow_eq_one, one_pow, mul_one,
      mul_inv_cancel₀ hlc]
  have hH := fun i ↦ POLY.PowerSeries.existsUnique_eval_eq_one hn
    (map_constantCoeff_infinityPoly f) (hβ i)
  choose v hv using fun i ↦ (hH i).exists
  set τ : L⸨X⸩ := HahnSeries.single (-(n : ℤ)) 1
  set x : ZMod n → L⸨X⸩ := fun i ↦ HahnSeries.single (-1 : ℤ) (1 : L) * (v i : L⸨X⸩)
  have hroot : ∀ i, aeval (x i) f = τ := fun i ↦ (eval_infinityPoly_eq_one_iff f (v i)).1 (hv i).1
  have hτ : Transcendental L τ := transcendental_of_notMem_range fun ⟨r, hr⟩ ↦ by
    have h := congrArg (HahnSeries.coeff · (-(n : ℤ))) hr
    rw [← ofPowerSeries_comp_C, RingHom.comp_apply, HahnSeries.ofPowerSeries_C,
      HahnSeries.C_apply, HahnSeries.coeff_single_of_ne (by omega),
      HahnSeries.coeff_single_same] at h
    exact zero_ne_one h
  have hx : Function.Injective x := by
    intro i j hij
    have h1 : (v i : L⸨X⸩) = v j := mul_left_cancel₀ (HahnSeries.single_ne_zero one_ne_zero) hij
    have h2 := congrArg PowerSeries.constantCoeff (HahnSeries.ofPowerSeries_injective h1)
    rw [(hv i).2, (hv j).2, mul_right_inj' hβ₀0] at h2
    exact ZMod.val_injective n (hζ.pow_inj (ZMod.val_lt i) (ZMod.val_lt j) h2)
  set u : Lˣ := Units.mk0 ζ⁻¹ (inv_ne_zero hζ0)
  set σ := TauCeti.LaurentSeries.rescale u
  have hun : u ^ (n : ℤ) = 1 := by
    rw [zpow_natCast]
    exact Units.ext (by rw [Units.val_pow_eq_pow_val, Units.val_mk0, inv_pow, hζ.pow_eq_one,
      inv_one, Units.val_one])
  have hστ : σ τ = τ := by
    rw [TauCeti.LaurentSeries.rescale_single, zpow_neg, hun, inv_one, Units.val_one, one_mul]
  have hσ : ∀ i, σ (x i) = x (Equiv.addRight 1 i) := by
    intro i
    set v' := PowerSeries.C ζ * PowerSeries.rescale ζ⁻¹ (v i)
    have hA : σ (x i) = HahnSeries.single (-1 : ℤ) (1 : L) * (v' : L⸨X⸩) := by
      have hu1 : ((u ^ (-1 : ℤ) : Lˣ) : L) = ζ := by
        rw [zpow_neg_one, Units.val_inv_eq_inv_val, Units.val_mk0, inv_inv]
      have hv' : (v' : L⸨X⸩) = HahnSeries.single (0 : ℤ) ζ *
          (PowerSeries.rescale ζ⁻¹ (v i) : L⸨X⸩) := by
        rw [map_mul, HahnSeries.ofPowerSeries_C, HahnSeries.C_apply]
      rw [map_mul σ, TauCeti.LaurentSeries.rescale_single, TauCeti.LaurentSeries.rescale_coe,
        mul_one, hu1, hv', ← mul_assoc, HahnSeries.single_mul_single, add_zero, one_mul,
        Units.val_mk0]
    have hB : (infinityPoly f).eval v' = 1 := by
      rw [eval_infinityPoly_eq_one_iff, ← hA, aeval_algHom_apply, hroot, hστ]
    have hC : PowerSeries.constantCoeff v' = β (i + 1) := by
      rw [map_mul, PowerSeries.constantCoeff_C, ← PowerSeries.coeff_zero_eq_constantCoeff_apply,
        PowerSeries.coeff_rescale, pow_zero, one_mul, PowerSeries.coeff_zero_eq_constantCoeff_apply,
        (hv i).2]
      simp only [β, hζ.pow_val_add_one]
      ring
    rw [hA, (hH (i + 1)).unique ⟨hB, hC⟩ (hv (i + 1))]
    rfl
  obtain ⟨g, ε, hg⟩ := exists_gal_smul_eq_of_aeval_eq hτ hf hx hroot (ZMod.card n) σ hστ _ hσ
  have hpow : ∀ k : ℕ, g ^ k • ε 0 = ε k := by
    intro k
    induction k with
    | zero => rw [pow_zero, one_smul, Nat.cast_zero]
    | succ k ih => rw [pow_succ', mul_smul, ih, hg, Equiv.coe_addRight, Nat.cast_succ]
  refine ⟨g, ε 0, fun y ↦ ⟨(ε.symm y).val, ?_⟩⟩
  rw [hpow, ZMod.natCast_zmod_val, Equiv.apply_symm_apply]

/-- The substitution `X ↦ a X` fixes the constant power series. -/
theorem rescale_C (a r : L) : PowerSeries.rescale a (PowerSeries.C r) = PowerSeries.C r := by
  ext k
  rw [PowerSeries.coeff_rescale, PowerSeries.coeff_C]
  split_ifs with hk
  · rw [hk, pow_zero, one_mul]
  · rw [mul_zero]

/-- Evaluation commutes with the embedding of power series into Laurent series. -/
theorem aeval_ofPowerSeries (w : L⟦X⟧) (f : L[X]) :
    aeval (w : L⸨X⸩) f = ((aeval w f : L⟦X⟧) : L⸨X⸩) := by
  rw [aeval_def, ← ofPowerSeries_comp_C, ← hom_eval₂, aeval_def, powerSeries_algebraMap_eq]

/-- Evaluation commutes with the substitution `X ↦ a X` of power series. -/
theorem aeval_rescale (a : L) (w : L⟦X⟧) (f : L[X]) :
    aeval (PowerSeries.rescale a w) f = PowerSeries.rescale a (aeval w f) := by
  have h : (PowerSeries.rescale a).comp PowerSeries.C = PowerSeries.C :=
    RingHom.ext fun r ↦ rescale_C a r
  rw [aeval_def, aeval_def, powerSeries_algebraMap_eq, hom_eval₂, h]

/-- **Power series roots of `f(x) = c + X ^ M`** (Schinzel, proof of Lemma 7, p. 56). Let `f`
have degree `n ≥ 1` over an algebraically closed field, let `M` be invertible in the field and
divisible by every `k ≤ n`, and let `ζ` be a primitive `M`-th root of unity. For every root `ξ`
of `f - c`, of multiplicity `e`, there are `e` distinct power series `w_{ξ,a}`, `a ∈ ℤ/e`, with
`f(w_{ξ,a}) = c + X ^ M` and constant term `ξ`, and the substitution `X ↦ ζ X` sends `w_{ξ,a}` to
`w_{ξ,a+1}`. The series are `ξ + X ^ (M / e) v(X)` with `v` from Hensel's lemma. -/
theorem exists_powerSeries_roots [IsAlgClosed L] [DecidableEq L] {f : L[X]} (hf : 0 < f.natDegree)
    {M : ℕ} (hM : (M : L) ≠ 0) (hdvd : ∀ k, 0 < k → k ≤ f.natDegree → k ∣ M) {ζ : L}
    (hζ : IsPrimitiveRoot ζ M) (c : L) :
    ∃ w : (Σ ξ : (f - C c).roots.toFinset, ZMod ((f - C c).rootMultiplicity (ξ : L))) → L⟦X⟧,
      Function.Injective w ∧
      (∀ i, aeval (w i) f = PowerSeries.C c + PowerSeries.X ^ M) ∧
      (∀ i, PowerSeries.constantCoeff (w i) = i.1) ∧
      ∀ i, PowerSeries.rescale ζ (w i) = w ⟨i.1, i.2 + 1⟩ := by
  classical
  set n := f.natDegree with hn_def
  set F := f - C c with hF
  have hFdeg : F.natDegree = n := natDegree_sub_C
  have hF0 : F ≠ 0 := fun h ↦ by rw [h, natDegree_zero] at hFdeg; omega
  set R := F.roots.toFinset
  set e : R → ℕ := fun ξ ↦ F.rootMultiplicity (ξ : L)
  have he0 : ∀ ξ : R, 0 < e ξ := fun ξ ↦
    (rootMultiplicity_pos hF0).2 (isRoot_of_mem_roots (Multiset.mem_toFinset.1 ξ.2))
  have hen : ∀ ξ : R, e ξ ≤ n := fun ξ ↦ by
    simp only [e, ← hFdeg, ← count_roots]
    exact (Multiset.count_le_card _ _).trans (card_roots' F)
  have hediv : ∀ ξ : R, e ξ ∣ M := fun ξ ↦ hdvd _ (he0 ξ) (hen ξ)
  set q : R → ℕ := fun ξ ↦ M / e ξ
  have hqe : ∀ ξ : R, q ξ * e ξ = M := fun ξ ↦ Nat.div_mul_cancel (hediv ξ)
  have hm0 : M ≠ 0 := fun h ↦ hM (by rw [h, Nat.cast_zero])
  have hq0 : ∀ ξ : R, q ξ ≠ 0 := fun ξ h ↦ hm0 (by rw [← hqe ξ, h, zero_mul])
  have heL : ∀ ξ : R, (e ξ : L) ≠ 0 := fun ξ h ↦ hM (by rw [← hqe ξ, Nat.cast_mul, h, mul_zero])
  have hζq : ∀ ξ : R, IsPrimitiveRoot (ζ ^ q ξ) (e ξ) := fun ξ ↦ by
    have h := hζ.pow_of_dvd (hq0 ξ) (Nat.div_dvd_of_dvd (hediv ξ))
    rwa [Nat.div_div_self (hediv ξ) hm0] at h
  choose g hg using fun ξ : R ↦ exists_eq_pow_rootMultiplicity_mul_and_not_dvd F hF0 ξ
  have hb : ∀ ξ : R, (g ξ).eval (ξ : L) ≠ 0 := fun ξ h ↦ (hg ξ).2 (dvd_iff_isRoot.2 h)
  choose β₀ hβ₀ using fun ξ : R ↦ IsAlgClosed.exists_pow_nat_eq ((g ξ).eval (ξ : L))⁻¹ (he0 ξ)
  have hβ₀0 : ∀ ξ : R, β₀ ξ ≠ 0 := fun ξ h ↦ by
    have := hβ₀ ξ
    rw [h, zero_pow (he0 ξ).ne'] at this
    exact inv_ne_zero (hb ξ) this.symm
  have : ∀ ξ : R, NeZero (e ξ) := fun ξ ↦ ⟨(he0 ξ).ne'⟩
  let ι := Σ ξ : R, ZMod (e ξ)
  set β : ι → L := fun i ↦ β₀ i.1 * (ζ ^ q i.1) ^ i.2.val
  have hβ : ∀ i : ι, (g i.1).eval (i.1 : L) * β i ^ e i.1 = 1 := fun i ↦ by
    rw [mul_pow, hβ₀, ← pow_mul, mul_comm i.2.val, pow_mul, (hζq i.1).pow_eq_one, one_pow,
      mul_one, mul_inv_cancel₀ (hb i.1)]
  have hH := fun i : ι ↦ POLY.PowerSeries.existsUnique_eval_eq_one (heL i.1)
    (map_constantCoeff_finitePoly (g i.1) (i.1 : L) (e i.1) (hq0 i.1)) (hβ i)
  choose v hv using fun i ↦ (hH i).exists
  set τ : L⟦X⟧ := PowerSeries.C c + PowerSeries.X ^ M
  set w : ι → L⟦X⟧ := fun i ↦ PowerSeries.C (i.1 : L) + PowerSeries.X ^ q i.1 * v i
  have hw : ∀ i, aeval (w i) f = τ := fun i ↦ by
    have h := aeval_add_mul_eq (hg i.1).1 (q i.1) (v i)
    rwa [(hv i).1, mul_one, hqe] at h
  have hx : Function.Injective w := by
    rintro ⟨ξ, a⟩ ⟨ξ', a'⟩ h1
    have h2 := congrArg PowerSeries.constantCoeff h1
    simp only [w, map_add, map_mul, map_pow, PowerSeries.constantCoeff_C,
      PowerSeries.constantCoeff_X, zero_pow (hq0 _), zero_mul, add_zero] at h2
    obtain rfl : ξ = ξ' := Subtype.ext h2
    simp only [w, add_right_inj] at h1
    have h3 := congrArg PowerSeries.constantCoeff
      (mul_left_cancel₀ (pow_ne_zero _ PowerSeries.X_ne_zero) h1)
    rw [(hv _).2, (hv _).2] at h3
    have h4 : (ζ ^ q ξ) ^ a.val = (ζ ^ q ξ) ^ a'.val := mul_left_cancel₀ (hβ₀0 ξ) h3
    rw [ZMod.val_injective _ ((hζq ξ).pow_inj (ZMod.val_lt a) (ZMod.val_lt a') h4)]
  have hrτ : PowerSeries.rescale ζ τ = τ := by
    rw [map_add, rescale_C, map_pow, PowerSeries.rescale_X, mul_pow, ← map_pow, hζ.pow_eq_one,
      map_one, one_mul]
  refine ⟨w, hx, hw, fun i ↦ ?_, ?_⟩
  · simp only [w, map_add, map_mul, map_pow, PowerSeries.constantCoeff_C,
      PowerSeries.constantCoeff_X, zero_pow (hq0 _), zero_mul, add_zero]
  rintro ⟨ξ, a⟩
  set v' := PowerSeries.C (ζ ^ q ξ) * PowerSeries.rescale ζ (v ⟨ξ, a⟩)
  have hA : PowerSeries.rescale ζ (w ⟨ξ, a⟩) =
      PowerSeries.C (ξ : L) + PowerSeries.X ^ q ξ * v' := by
    simp only [w, v', map_add, map_mul, map_pow, rescale_C, PowerSeries.rescale_X]
    ring
  have hB : (finitePoly (g ξ) ξ (e ξ) (q ξ)).eval v' = 1 := by
    have h := aeval_add_mul_eq (hg ξ).1 (q ξ) v'
    rw [← hA, aeval_rescale, hw, hrτ, hqe] at h
    have h' : PowerSeries.X ^ M * 1 =
        PowerSeries.X ^ M * (finitePoly (g ξ) ξ (e ξ) (q ξ)).eval v' := by
      rw [mul_one]
      exact add_left_cancel h
    exact (mul_left_cancel₀ (pow_ne_zero _ PowerSeries.X_ne_zero) h').symm
  have hC : PowerSeries.constantCoeff v' = β ⟨ξ, a + 1⟩ := by
    rw [map_mul, PowerSeries.constantCoeff_C, ← PowerSeries.coeff_zero_eq_constantCoeff_apply,
      PowerSeries.coeff_rescale, pow_zero, one_mul,
      PowerSeries.coeff_zero_eq_constantCoeff_apply, (hv _).2]
    simp only [β, (hζq ξ).pow_val_add_one]
    ring
  have hv' : v' = v ⟨ξ, a + 1⟩ := (hH ⟨ξ, a + 1⟩).unique ⟨hB, hC⟩ (hv _)
  rw [hA, hv']

/-- The index type of `POLY.Polynomial.exists_powerSeries_roots` has `deg f` elements. -/
theorem nat_card_sigma_roots [IsAlgClosed L] [DecidableEq L] {f : L[X]} (hf : 0 < f.natDegree)
    (c : L) :
    Nat.card (Σ ξ : (f - C c).roots.toFinset, ZMod ((f - C c).rootMultiplicity (ξ : L))) =
      f.natDegree := by
  have hF0 : f - C c ≠ 0 := fun h ↦ by
    have := natDegree_sub_C (p := f) (a := c)
    rw [h, natDegree_zero] at this
    omega
  have : ∀ ξ : (f - C c).roots.toFinset, NeZero ((f - C c).rootMultiplicity (ξ : L)) := fun ξ ↦
    ⟨((rootMultiplicity_pos hF0).2 (isRoot_of_mem_roots (Multiset.mem_toFinset.1 ξ.2))).ne'⟩
  rw [Nat.card_eq_fintype_card, Fintype.card_sigma]
  simp only [ZMod.card]
  rw [Finset.sum_coe_sort (f - C c).roots.toFinset (fun ξ ↦ (f - C c).rootMultiplicity ξ)]
  simp only [← count_roots]
  rw [Multiset.toFinset_sum_count_eq, IsAlgClosed.card_roots_eq_natDegree, natDegree_sub_C]

/-- **Cycle types from multiplicities** (Schinzel, Lemma 7, p. 56). Let `f` have degree `n ≥ 1`
over an algebraically closed field in which `n!` is nonzero, and let `c` be a point of the
`t`-line. Some element `g` of the Galois group of `f(Y) - t` over `L(t)` and some map `π` from
its roots onto the roots of `f - c` have the property that a power `g ^ k` fixes a root `y`
exactly when `k` is divisible by the multiplicity of `π y` as a root of `f - c`. The roots are
the power series `ξ + X ^ (m / e) v(X)` with `f = c + X ^ m`, `m = n!`, and `g` comes from the
substitution `X ↦ ζₘ X`. -/
theorem exists_gal_pow_smul_eq_self_iff [IsAlgClosed L] {f : L[X]} (hf : 0 < f.natDegree)
    (hn : (f.natDegree.factorial : L) ≠ 0) (c : L) :
    ∃ (g : (monodromyPoly f).Gal)
      (π : (monodromyPoly f).rootSet (monodromyPoly f).SplittingField → L),
      (∀ y, (f - C c).IsRoot (π y)) ∧ (∀ ξ, (f - C c).IsRoot ξ → ∃ y, π y = ξ) ∧
      ∀ y (k : ℕ), g ^ k • y = y ↔ (f - C c).rootMultiplicity (π y) ∣ k := by
  classical
  set n := f.natDegree with hn_def
  set F := f - C c with hF
  have hFdeg : F.natDegree = n := natDegree_sub_C
  have hF0 : F ≠ 0 := fun h ↦ by rw [h, natDegree_zero] at hFdeg; omega
  set R := F.roots.toFinset
  set m := n.factorial
  set e : R → ℕ := fun ξ ↦ F.rootMultiplicity (ξ : L)
  have he0 : ∀ ξ : R, 0 < e ξ := fun ξ ↦
    (rootMultiplicity_pos hF0).2 (isRoot_of_mem_roots (Multiset.mem_toFinset.1 ξ.2))
  have : ∀ ξ : R, NeZero (e ξ) := fun ξ ↦ ⟨(he0 ξ).ne'⟩
  have hm0 : m ≠ 0 := Nat.factorial_ne_zero n
  have : NeZero (m : L) := ⟨hn⟩
  obtain ⟨ζ, hζ⟩ := HasEnoughRootsOfUnity.exists_isPrimitiveRoot L m
  have hζ0 : ζ ≠ 0 := hζ.ne_zero hm0
  obtain ⟨w, hx, hw, -, hσw'⟩ := exists_powerSeries_roots hf hn
    (fun k hk hkn ↦ Nat.dvd_factorial hk hkn) hζ c
  let ι := Σ ξ : R, ZMod (e ξ)
  set τ : L⟦X⟧ := PowerSeries.C c + PowerSeries.X ^ m
  set x : ι → L⸨X⸩ := fun i ↦ (w i : L⸨X⸩)
  have hroot : ∀ i, aeval (x i) f = (τ : L⸨X⸩) := fun i ↦ by rw [aeval_ofPowerSeries, hw]
  have hτ : Transcendental L (τ : L⸨X⸩) := transcendental_of_notMem_range fun ⟨r, hr⟩ ↦ by
    have h := congrArg (HahnSeries.coeff · (m : ℤ)) hr
    have hC : ∀ r : L, PowerSeries.coeff m (PowerSeries.C r) = 0 := fun r ↦ by
      rw [PowerSeries.coeff_C, ite_eq_right_iff.2 fun h ↦ absurd h hm0]
    rw [← ofPowerSeries_comp_C, RingHom.comp_apply, HahnSeries.ofPowerSeries_apply_coeff,
      HahnSeries.ofPowerSeries_apply_coeff, hC, map_add, hC, PowerSeries.coeff_X_pow_self,
      zero_add] at h
    exact zero_ne_one h
  have hxinj : Function.Injective x := fun i j h ↦ hx (HahnSeries.ofPowerSeries_injective h)
  set σ := TauCeti.LaurentSeries.rescale (Units.mk0 ζ hζ0)
  have hσw : ∀ w' : L⟦X⟧, σ (w' : L⸨X⸩) = (PowerSeries.rescale ζ w' : L⸨X⸩) := fun w' ↦ by
    rw [TauCeti.LaurentSeries.rescale_coe, Units.val_mk0]
  have hrτ : PowerSeries.rescale ζ τ = τ := by
    rw [map_add, rescale_C, map_pow, PowerSeries.rescale_X, mul_pow, ← map_pow, hζ.pow_eq_one,
      map_one, one_mul]
  have hστ : σ (τ : L⸨X⸩) = τ := by rw [hσw, hrτ]
  let s : Equiv.Perm ι := Equiv.sigmaCongrRight fun ξ ↦ Equiv.addRight 1
  have hσ : ∀ i, σ (x i) = x (s i) := by
    rintro ⟨ξ, a⟩
    simp only [x]
    rw [hσw, hσw']
    rfl
  have hcard : Fintype.card ι = n := by
    rw [← Nat.card_eq_fintype_card]
    exact nat_card_sigma_roots hf c
  obtain ⟨g', ε, hg'⟩ := exists_gal_smul_eq_of_aeval_eq hτ hf hxinj hroot hcard σ hστ s hσ
  have hpow : ∀ (ξ : R) (a : ZMod (e ξ)) (k : ℕ), g' ^ k • ε ⟨ξ, a⟩ = ε ⟨ξ, a + k⟩ := by
    intro ξ a k
    induction k with
    | zero => rw [pow_zero, one_smul, Nat.cast_zero, add_zero]
    | succ k ih =>
      rw [pow_succ', mul_smul, ih, hg', Nat.cast_succ, ← add_assoc]
      rfl
  refine ⟨g', fun y ↦ ((ε.symm y).1 : L), fun y ↦ ?_, fun ξ hξ ↦ ?_, fun y k ↦ ?_⟩
  · exact isRoot_of_mem_roots (Multiset.mem_toFinset.1 (ε.symm y).1.2)
  · have hξR : ξ ∈ R := Multiset.mem_toFinset.2 ((mem_roots hF0).2 hξ)
    exact ⟨ε ⟨⟨ξ, hξR⟩, 0⟩, by simp only [Equiv.symm_apply_apply]⟩
  · obtain ⟨⟨ξ, a⟩, rfl⟩ := ε.surjective y
    simp only [Equiv.symm_apply_apply]
    rw [hpow, ε.injective.eq_iff, Sigma.mk.inj_iff, heq_iff_eq, add_eq_left,
      ZMod.natCast_eq_zero_iff]
    exact and_iff_right rfl

end Expansion

end Polynomial

end POLY
