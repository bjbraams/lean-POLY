/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import Mathlib.FieldTheory.IntermediateField.Adjoin.Defs
public import Mathlib.FieldTheory.RatFunc.Basic
public import Mathlib.FieldTheory.Relrank
public import POLY.Composition.Basic

import Mathlib.Algebra.Ring.GeomSum
import Mathlib.FieldTheory.RatFunc.IntermediateField
import Mathlib.FieldTheory.IntermediateField.Adjoin.Basic
import POLY.Composition.Decomposition
import POLY.Composition.Luroth

/-!
# Engstrom's theorem

Let `F` be a field and `G, H ∈ F[x]`. **Engstrom's theorem** says that if
`F(G) ∩ F(H)` contains a nonconstant polynomial of degree prime to `char F`, then
`F(G) ∩ F(H) = F(A)` and `F(G, H) = F(B)` for polynomials `A, B` with
`deg A = lcm(deg G, deg H)` and `deg B = gcd(deg G, deg H)`.

The proof follows Schinzel. By the polynomial form of Lüroth's theorem
(`POLY.RatFunc.exists_polynomial_eq_adjoin`) the intersection is `F(Q)` with `Q = U ∘ G = V ∘ H`,
and `deg Q = r · lcm(deg G, deg H)` with `r ≠ 0` in `F`. Approximate `r`-th roots
(`POLY.Polynomial.exists_monic_degree_sub_pow_lt`, computed with the `r`-th roots modulo powers
of `x` of `POLY.Polynomial.powRootApprox`) give `C ∘ G = D ∘ H` of degree
`lcm(deg G, deg H)`, which forces `r = 1`. For the compositum, `F(G, H) = F(B)` with `deg B`
dividing `gcd(deg G, deg H)`, and the degree count `[F(t) : F(p)] = deg p`
(Mathlib's `RatFunc.finrank_eq_max_natDegree`) together with
`[F(G, H) : F(G)] ≤ deg V` gives the reverse inequality.

## Main results

* `POLY.Polynomial.exists_monic_degree_sub_pow_lt`: approximate `r`-th roots of polynomials.
* `POLY.Polynomial.exists_comp_eq_comp_of_comp_eq`: the key step `U ∘ G = V ∘ H ⟹
  C ∘ G = D ∘ H` with `deg U = r deg C`, `deg V = r deg D`.
* `POLY.RatFunc.finrank_adjoin_polynomial`: `[F(t) : F(p)] = deg p`.
* `POLY.RatFunc.relfinrank_adjoin_pair_le`: `[F(G, H) : F(G)] ≤ deg V` when `V ∘ H ∈ F(G)`.
* `POLY.RatFunc.engstrom`: Engstrom's theorem.
* `POLY.RatFunc.engstrom_of_adjoin_eq_top`: the case `F(G, H) = F(t)`, where `deg G, deg H` are
  coprime and `F(G) ∩ F(H) = F(A)` with `deg A = deg G · deg H`.
* `POLY.RatFunc.exists_comp_eq_comp_of_adjoin_ne`: for indecomposable `G, H` with
  `F(G) ≠ F(H)`, a common left multiple `P₁ ∘ G = P₂ ∘ H` with `P₁, P₂` indecomposable of
  degrees `deg H, deg G`; the key step of Ritt's first theorem.

## References

* A. Schinzel, *Polynomials with Special Regard to Reducibility*, Cambridge University Press
  (2000), Theorem 5 (Engstrom) with Lemmas 1–3, pp. 18–19, Corollaries 1–3, p. 20, and the
  proof of Theorem 7, p. 22.
-/

public section

open Polynomial IntermediateField

namespace POLY

namespace Polynomial

variable {F : Type*} [Field F]

/-- `reflect N` is an involution on polynomials. -/
theorem reflect_reflect (N : ℕ) (p : F[X]) : reflect N (reflect N p) = p := by
  ext i
  rw [coeff_reflect, coeff_reflect, revAt_invol]

/-- **Approximate `r`-th roots.** If `A` is monic of degree `rμ` and `r ≠ 0` in `F`, there is a
monic `C` of degree `μ` with `deg (A - Cʳ) < μ (r - 1)` (Schinzel, Lemma 3 to Theorem 5,
p. 18). -/
theorem exists_monic_degree_sub_pow_lt {A : F[X]} (hA : A.Monic) {r μ : ℕ} (hr : (r : F) ≠ 0)
    (hdeg : A.natDegree = r * μ) :
    ∃ C : F[X], C.Monic ∧ C.natDegree = μ ∧ (A - C ^ r).degree < ↑(μ * (r - 1)) := by
  have hr0 : r ≠ 0 := by rintro rfl; simp at hr
  have hu : A.reverse.coeff 0 = 1 := by rw [coeff_zero_reverse, hA.leadingCoeff]
  obtain ⟨hk, hk0, hdvd⟩ := powRootApprox_spec (isUnit_iff_ne_zero.mpr hr) hu μ
  set k := powRootApprox A.reverse r μ
  have hCμ : (reflect μ k).coeff μ = 1 := by
    rw [coeff_reflect, revAt_le le_rfl, Nat.sub_self, hk0]
  have hCdeg : (reflect μ k).natDegree = μ :=
    natDegree_eq_of_le_of_coeff_ne_zero (natDegree_reflect_le.trans (by omega))
      (by rw [hCμ]; exact one_ne_zero)
  have hCm : (reflect μ k).Monic := by rw [Monic, leadingCoeff, hCdeg, hCμ]
  refine ⟨reflect μ k, hCm, hCdeg, ?_⟩
  have hrefl : reflect (r * μ) (A - reflect μ k ^ r) = A.reverse - k ^ r := by
    rw [reflect_sub, reflect_pow _ _ _ hCdeg.le, reflect_reflect, reverse, hdeg]
  have hCr : (reflect μ k ^ r).natDegree = r * μ := by
    rw [natDegree_pow, hCdeg]
  rw [degree_lt_iff_coeff_zero]
  intro i hi
  rcases le_or_gt i (r * μ) with hle | hlt
  · have := congrArg (fun p ↦ p.coeff (revAt (r * μ) i)) hrefl
    simp only [coeff_reflect, revAt_invol] at this
    rw [this, revAt_le hle]
    have hdvd' : X ^ (μ + 1) ∣ A.reverse - k ^ r := by
      rw [← neg_sub]; exact (dvd_neg).mpr hdvd
    refine (X_pow_dvd_iff.mp hdvd') _ ?_
    have : r * μ = μ * (r - 1) + μ := by
      rw [mul_comm, Nat.mul_sub_one, Nat.sub_add_cancel (Nat.le_mul_of_pos_right _ (by omega))]
    omega
  · rw [coeff_sub, coeff_eq_zero_of_natDegree_lt (by omega),
      coeff_eq_zero_of_natDegree_lt (by omega), sub_zero]

/-- The coefficient of `x^{M(r-1)}` in `∑_{i<r} Xⁱ Y^{r-1-i}`, for `X, Y` monic of degree `M`,
is `r`, and this is the top coefficient. -/
theorem coeff_geom_sum₂_of_monic {P Q : F[X]} (hP : P.Monic) (hQ : Q.Monic)
    (hPQ : P.natDegree = Q.natDegree) (r : ℕ) :
    (∑ i ∈ Finset.range r, P ^ i * Q ^ (r - 1 - i)).natDegree ≤ P.natDegree * (r - 1) ∧
      (∑ i ∈ Finset.range r, P ^ i * Q ^ (r - 1 - i)).coeff (P.natDegree * (r - 1)) = r := by
  have hterm : ∀ i ∈ Finset.range r, (P ^ i * Q ^ (r - 1 - i)).Monic ∧
      (P ^ i * Q ^ (r - 1 - i)).natDegree = P.natDegree * (r - 1) := by
    intro i hi
    rw [Finset.mem_range] at hi
    refine ⟨(hP.pow i).mul (hQ.pow _), ?_⟩
    rw [(hP.pow i).natDegree_mul (hQ.pow _), hP.natDegree_pow, hQ.natDegree_pow, ← hPQ,
      ← add_mul, mul_comm]
    congr 1
    omega
  refine ⟨natDegree_sum_le_of_forall_le _ _ fun i hi ↦ (hterm i hi).2.le, ?_⟩
  rw [finsetSum_coeff, Finset.sum_congr rfl fun i hi ↦ by
    rw [← (hterm i hi).2, coeff_natDegree, (hterm i hi).1.leadingCoeff]]
  simp

/-- If `deg p < k` and `q` is nonconstant, then `deg (p ∘ q) < k deg q`. -/
theorem degree_comp_lt {p q : F[X]} {k : ℕ} (hp : p.degree < k) (hq : 0 < q.natDegree) :
    (p.comp q).degree < ↑(k * q.natDegree) := by
  rcases eq_or_ne p 0 with rfl | hp0
  · rw [zero_comp, degree_zero]; exact WithBot.bot_lt_coe _
  rw [degree_eq_natDegree hp0, Nat.cast_lt] at hp
  refine (degree_le_natDegree).trans_lt ?_
  rw [natDegree_comp, Nat.cast_lt]
  exact Nat.mul_lt_mul_of_pos_right hp hq

/-- **The key step of Engstrom's theorem.** Let `U ∘ G = V ∘ H` with `U, V, G, H` monic and
`G, H` nonconstant, `deg U = rμ`, `deg V = rν` and `μ deg G = ν deg H`, where `r ≠ 0` in `F`.
Then `C ∘ G = D ∘ H` for monic `C, D` of degrees `μ, ν` (Schinzel, proof of Theorem 5,
p. 19). -/
theorem exists_comp_eq_comp_of_comp_eq {G H U V : F[X]} (hG : G.Monic) (hH : H.Monic)
    (hU : U.Monic) (hV : V.Monic) (hG0 : 0 < G.natDegree) (hH0 : 0 < H.natDegree)
    (hUV : U.comp G = V.comp H) {r μ ν : ℕ} (hr : (r : F) ≠ 0) (hUdeg : U.natDegree = r * μ)
    (hVdeg : V.natDegree = r * ν) (hμν : μ * G.natDegree = ν * H.natDegree) :
    ∃ C D : F[X], C.Monic ∧ D.Monic ∧ C.natDegree = μ ∧ D.natDegree = ν ∧
      C.comp G = D.comp H := by
  obtain ⟨C, hCm, hCdeg, hC⟩ := exists_monic_degree_sub_pow_lt hU hr hUdeg
  obtain ⟨D, hDm, hDdeg, hD⟩ := exists_monic_degree_sub_pow_lt hV hr hVdeg
  refine ⟨C, D, hCm, hDm, hCdeg, hDdeg, ?_⟩
  set M := μ * G.natDegree
  have hCG : (C.comp G).Monic := hCm.comp hG hG0.ne'
  have hDH : (D.comp H).Monic := hDm.comp hH hH0.ne'
  have hCGdeg : (C.comp G).natDegree = M := by rw [natDegree_comp, hCdeg]
  have hDHdeg : (D.comp H).natDegree = M := by rw [natDegree_comp, hDdeg, hμν]
  have hsplit : (C.comp G) ^ r - (D.comp H) ^ r =
      -((U - C ^ r).comp G) + (V - D ^ r).comp H := by
    rw [sub_comp, sub_comp, pow_comp, pow_comp, hUV]
    ring
  have hlt : ((C.comp G) ^ r - (D.comp H) ^ r).degree < ↑(M * (r - 1)) := by
    rw [hsplit]
    refine (degree_add_le _ _).trans_lt (max_lt ?_ ?_)
    · rw [degree_neg]
      have := degree_comp_lt hC hG0
      rwa [mul_right_comm] at this
    · have := degree_comp_lt hD hH0
      rwa [mul_right_comm, ← hμν] at this
  obtain ⟨hSle, hScoeff⟩ := coeff_geom_sum₂_of_monic hCG hDH (hCGdeg.trans hDHdeg.symm) r
  set S := ∑ i ∈ Finset.range r, (C.comp G) ^ i * (D.comp H) ^ (r - 1 - i)
  rw [hCGdeg] at hSle hScoeff
  have hS0 : S ≠ 0 := by
    intro h0; rw [h0, coeff_zero] at hScoeff; exact hr hScoeff.symm
  have hSdeg : S.natDegree = M * (r - 1) :=
    natDegree_eq_of_le_of_coeff_ne_zero hSle (by rw [hScoeff]; exact hr)
  by_contra hne
  have hne' : C.comp G - D.comp H ≠ 0 := sub_ne_zero.mpr hne
  rw [← geom_sum₂_mul, degree_mul, degree_eq_natDegree hS0, degree_eq_natDegree hne', hSdeg,
    ← Nat.cast_add, Nat.cast_lt] at hlt
  omega

/-- If `U ∘ G` and `G` are monic and `G` is nonconstant, then `U` is monic. -/
theorem monic_of_monic_comp {U G : F[X]} (h : (U.comp G).Monic) (hG : G.Monic)
    (hG0 : 0 < G.natDegree) : U.Monic := by
  rwa [Monic, leadingCoeff_comp hG0.ne', hG.leadingCoeff, one_pow, mul_one] at h

end Polynomial

namespace RatFunc

open POLY.Polynomial

variable {F : Type*} [Field F]

/-- The image of a polynomial in the field of rational functions. -/
local notation "↑ₚ" p => algebraMap F[X] (_root_.RatFunc F) p

/-- `[F(t) : F(p)] = deg p` for a polynomial `p` (Schinzel, Lemma 2 to Theorem 5, p. 18); for
constant `p` both sides are `0`. -/
theorem finrank_adjoin_polynomial (p : F[X]) :
    Module.finrank F⟮↑ₚ p⟯ (_root_.RatFunc F) = p.natDegree := by
  rw [_root_.RatFunc.finrank_eq_max_natDegree, _root_.RatFunc.num_algebraMap,
    _root_.RatFunc.denom_algebraMap, natDegree_one, max_eq_left (Nat.zero_le _)]

/-- A nonconstant polynomial generates the same field as a monic one of the same degree. -/
theorem exists_monic_adjoin_eq {p : F[X]} (hp : 0 < p.natDegree) :
    ∃ q : F[X], q.Monic ∧ q.natDegree = p.natDegree ∧ F⟮↑ₚ q⟯ = F⟮↑ₚ p⟯ := by
  have hlc : p.leadingCoeff ≠ 0 := leadingCoeff_ne_zero.mpr (by rintro rfl; simp at hp)
  refine ⟨C p.leadingCoeff⁻¹ * p, monic_C_mul_of_mul_leadingCoeff_eq_one
    (inv_mul_cancel₀ hlc), natDegree_C_mul (inv_ne_zero hlc), ?_⟩
  refine ((adjoin_polynomial_eq_iff p _).mpr ⟨C p.leadingCoeff⁻¹ * X, ?_, ?_⟩).symm
  · rw [natDegree_C_mul_X _ (inv_ne_zero hlc)]
  · rw [mul_comp, C_comp, X_comp]

/-- If `F(G)` contains `V ∘ H` with `V` monic and nonconstant, then
`[F(G, H) : F(G)] ≤ deg V`. -/
theorem relfinrank_adjoin_pair_le {G H V : F[X]} (hV : V.Monic) (hV0 : 0 < V.natDegree)
    (hmem : (↑ₚ (V.comp H)) ∈ F⟮↑ₚ G⟯) :
    relfinrank F⟮↑ₚ G⟯ F⟮↑ₚ G, ↑ₚ H⟯ ≤ V.natDegree := by
  set K := F⟮↑ₚ G⟯
  have hle : K ≤ F⟮↑ₚ G, ↑ₚ H⟯ :=
    adjoin.mono F _ _ (Set.singleton_subset_iff.mpr (Set.mem_insert _ _))
  have hext : extendScalars hle = K⟮↑ₚ H⟯ := restrictScalars_injective F <| by
    rw [extendScalars_restrictScalars, adjoin_simple_adjoin_simple]
  set p : K[X] := V.map (algebraMap F K) - C ⟨_, hmem⟩
  have hpm : p.Monic := by
    refine (hV.map _).sub_of_left ?_
    refine degree_C_le.trans_lt ?_
    rw [degree_map, degree_eq_natDegree hV.ne_zero]
    exact_mod_cast hV0
  have hp : aeval (↑ₚ H) p = 0 := by
    rw [map_sub, aeval_map_algebraMap, aeval_C, ← algebraMap_comp]
    exact sub_eq_zero.mpr rfl
  have hint : IsIntegral K (↑ₚ H) := ⟨p, hpm, hp⟩
  rw [relfinrank_eq_finrank_of_le hle, hext, adjoin.finrank hint]
  refine (natDegree_le_natDegree (minpoly.min K _ hpm hp)).trans ?_
  rw [natDegree_sub_C, natDegree_map]

/-- `F(a, b) = F(a) ⊔ F(b)`. -/
theorem adjoin_pair_eq_sup (a b : _root_.RatFunc F) : F⟮a, b⟯ = F⟮a⟯ ⊔ F⟮b⟯ := by
  rw [Set.insert_eq, adjoin_union]

/-- An arithmetic step in the proof of Engstrom's theorem: if `n = g n'` and `n ≤ n' b` with
`b ∣ g`, `g > 0` and `n' > 0`, then `b = g`. -/
private theorem eq_of_dvd_of_mul_le {g n' b : ℕ} (hg : 0 < g) (hn' : 0 < n') (hb : b ∣ g)
    (hle : g * n' ≤ n' * b) : b = g := by
  have h1 : g ≤ b := by
    rw [mul_comm] at hle; exact Nat.le_of_mul_le_mul_left hle hn'
  exact le_antisymm (Nat.le_of_dvd hg hb) h1

/-- With `g = gcd(n, m)`, `n = g n'` and `m = g m'`, the least common multiple is `g n' m'`. -/
private theorem exists_gcd_lcm_eq {n m : ℕ} (hn : 0 < n) :
    ∃ g n' m' : ℕ, 0 < g ∧ 0 < n' ∧ n = g * n' ∧ m = g * m' ∧ Nat.gcd n m = g ∧
      Nat.lcm n m = g * n' * m' := by
  obtain ⟨n', hn'⟩ := Nat.gcd_dvd_left n m
  obtain ⟨m', hm'⟩ := Nat.gcd_dvd_right n m
  have hpos := Nat.gcd_pos_of_pos_left m hn
  have hl : Nat.gcd n m * Nat.lcm n m = n * m := Nat.gcd_mul_lcm n m
  generalize Nat.gcd n m = g at hn' hm' hpos hl ⊢
  refine ⟨g, n', m', hpos, Nat.pos_of_mul_pos_left (hn' ▸ hn), hn', hm', rfl, ?_⟩
  refine Nat.eq_of_mul_eq_mul_left hpos ?_
  rw [hl, hn', hm']
  ring

/-- **Engstrom's theorem, the intersection.** If `G, H` are monic and nonconstant and
`F(G) ∩ F(H) = F(Q)` with `Q` monic and `char F ∤ deg Q`, then `deg Q = lcm(deg G, deg H)`
(Schinzel, proof of Theorem 5, p. 19). -/
theorem natDegree_eq_lcm_of_inf_eq {G H Q : F[X]} (hGm : G.Monic) (hHm : H.Monic)
    (hG : 0 < G.natDegree) (hH : 0 < H.natDegree) (hQm : Q.Monic)
    (hK : F⟮↑ₚ G⟯ ⊓ F⟮↑ₚ H⟯ = F⟮↑ₚ Q⟯) (hQF : (Q.natDegree : F) ≠ 0) :
    Q.natDegree = Nat.lcm G.natDegree H.natDegree := by
  have hQ : 0 < Q.natDegree := Nat.pos_of_ne_zero fun h ↦ hQF (by rw [h, Nat.cast_zero])
  have hQmem : (↑ₚ Q) ∈ F⟮↑ₚ G⟯ ⊓ F⟮↑ₚ H⟯ := hK ▸ mem_adjoin_simple_self F _
  obtain ⟨U, hU⟩ := (mem_adjoin_polynomial_iff G Q).mp hQmem.1
  obtain ⟨V, hV⟩ := (mem_adjoin_polynomial_iff H Q).mp hQmem.2
  have hN1 := congrArg natDegree hU
  have hN2 := congrArg natDegree hV
  rw [natDegree_comp] at hN1 hN2
  obtain ⟨g, n', m', -, -, hn', hm', -, hl⟩ := exists_gcd_lcm_eq (m := H.natDegree) hG
  obtain ⟨r, hr⟩ := Nat.lcm_dvd (Dvd.intro_left _ hN1.symm) (Dvd.intro_left _ hN2.symm)
  have hrF : (r : F) ≠ 0 := by
    intro h0; apply hQF; rw [hr, Nat.cast_mul, h0, mul_zero]
  have hUdeg : U.natDegree = r * m' := by
    refine Nat.eq_of_mul_eq_mul_right hG ?_
    rw [← hN1, hr, hl, hn']
    ring
  have hVdeg : V.natDegree = r * n' := by
    refine Nat.eq_of_mul_eq_mul_right hH ?_
    rw [← hN2, hr, hl, hm']
    ring
  obtain ⟨C, D, -, -, hCdeg, -, hCD⟩ := exists_comp_eq_comp_of_comp_eq hGm hHm
    (monic_of_monic_comp (hU ▸ hQm) hGm hG) (monic_of_monic_comp (hV ▸ hQm) hHm hH) hG hH
    (hU.symm.trans hV) hrF hUdeg hVdeg (by rw [hn', hm']; ring)
  obtain ⟨E, hE⟩ := (mem_adjoin_polynomial_iff Q _).mp
    (hK ▸ ⟨comp_mem_adjoin C G, hCD ▸ comp_mem_adjoin D H⟩ : (↑ₚ (C.comp G)) ∈ F⟮↑ₚ Q⟯)
  have hE' := congrArg natDegree hE
  rw [natDegree_comp, natDegree_comp, hCdeg, hr] at hE'
  have hlpos : 0 < g * n' * m' := hl ▸ Nat.lcm_pos hG hH
  rw [hl] at hE'
  have hr1 : r = 1 := by
    have : 1 * (g * n' * m') = E.natDegree * r * (g * n' * m') := by
      calc 1 * (g * n' * m') = m' * G.natDegree := by rw [hn']; ring
        _ = E.natDegree * (g * n' * m' * r) := hE'
        _ = E.natDegree * r * (g * n' * m') := by ring
    exact Nat.eq_one_of_mul_eq_one_left (Nat.eq_of_mul_eq_mul_right hlpos this).symm
  rw [hr, hr1, mul_one]

/-- **Engstrom's theorem, the compositum.** If `G, H` are nonconstant, `H` is monic,
`F(G) ∩ F(H) = F(Q)` with `Q` monic of degree `lcm(deg G, deg H)`, and `F(G, H) = F(B)`, then
`deg B = gcd(deg G, deg H)` (Schinzel, proof of Theorem 5, p. 19). -/
theorem natDegree_eq_gcd_of_adjoin_pair_eq {G H Q B : F[X]} (hHm : H.Monic)
    (hG : 0 < G.natDegree) (hH : 0 < H.natDegree) (hQm : Q.Monic)
    (hK : F⟮↑ₚ G⟯ ⊓ F⟮↑ₚ H⟯ = F⟮↑ₚ Q⟯) (hQdeg : Q.natDegree = Nat.lcm G.natDegree H.natDegree)
    (hL : F⟮↑ₚ G, ↑ₚ H⟯ = F⟮↑ₚ B⟯) :
    B.natDegree = Nat.gcd G.natDegree H.natDegree := by
  have hQmem : (↑ₚ Q) ∈ F⟮↑ₚ G⟯ ⊓ F⟮↑ₚ H⟯ := hK ▸ mem_adjoin_simple_self F _
  obtain ⟨V, hV⟩ := (mem_adjoin_polynomial_iff H Q).mp hQmem.2
  obtain ⟨g, n', m', hg, hn'0, hn', hm', hgcd, hl⟩ := exists_gcd_lcm_eq (m := H.natDegree) hG
  have hVdeg : V.natDegree = n' := by
    have e := congrArg natDegree hV
    rw [natDegree_comp, hQdeg, hl] at e
    refine Nat.eq_of_mul_eq_mul_right hH ?_
    rw [← e, hm']
    ring
  have hGB : F⟮↑ₚ G⟯ ≤ F⟮↑ₚ B⟯ :=
    hL ▸ adjoin.mono F _ _ (Set.singleton_subset_iff.mpr (Set.mem_insert _ _))
  obtain ⟨G₁, hG₁⟩ := (mem_adjoin_polynomial_iff B G).mp
    (hL ▸ subset_adjoin F _ (Set.mem_insert _ _))
  obtain ⟨H₁, hH₁⟩ := (mem_adjoin_polynomial_iff B H).mp
    (hL ▸ subset_adjoin F _ (Set.mem_insert_of_mem _ rfl))
  have hbn : B.natDegree ∣ G.natDegree :=
    Dvd.intro_left _ (by rw [hG₁, natDegree_comp])
  have hbm : B.natDegree ∣ H.natDegree :=
    Dvd.intro_left _ (by rw [hH₁, natDegree_comp])
  have htower := relfinrank_mul_finrank_top hGB
  rw [finrank_adjoin_polynomial, finrank_adjoin_polynomial, ← hL] at htower
  have hrel := relfinrank_adjoin_pair_le (monic_of_monic_comp (hV ▸ hQm) hHm hH)
    (by rw [hVdeg]; exact hn'0) (hV ▸ hQmem.1)
  rw [hVdeg] at hrel
  rw [hgcd]
  refine eq_of_dvd_of_mul_le hg hn'0 (hgcd ▸ Nat.dvd_gcd hbn hbm) ?_
  rw [← hn']
  exact htower.symm.trans_le (Nat.mul_le_mul_right _ hrel)

/-- Engstrom's theorem for monic `G` and `H`. -/
theorem engstrom_of_monic {G H : F[X]} (hGm : G.Monic) (hHm : H.Monic) (hG : 0 < G.natDegree)
    (hH : 0 < H.natDegree) (hP : ∃ P : F[X], 0 < P.natDegree ∧ (P.natDegree : F) ≠ 0 ∧
      (↑ₚ P) ∈ F⟮↑ₚ G⟯ ⊓ F⟮↑ₚ H⟯) :
    ∃ A B : F[X], F⟮↑ₚ G⟯ ⊓ F⟮↑ₚ H⟯ = F⟮↑ₚ A⟯ ∧ F⟮↑ₚ G, ↑ₚ H⟯ = F⟮↑ₚ B⟯ ∧
      A.natDegree = Nat.lcm G.natDegree H.natDegree ∧
      B.natDegree = Nat.gcd G.natDegree H.natDegree := by
  obtain ⟨P, hP0, hPchar, hPmem⟩ := hP
  obtain ⟨Q₀, hQ₀, hK⟩ := exists_polynomial_eq_adjoin ⟨P, hP0, hPmem⟩
  obtain ⟨Q, hQm, hQdeg, hQK⟩ := exists_monic_adjoin_eq hQ₀
  rw [← hQK] at hK
  obtain ⟨W, hW⟩ := (mem_adjoin_polynomial_iff Q P).mp (hK ▸ hPmem)
  have hQF : (Q.natDegree : F) ≠ 0 := by
    intro h0; apply hPchar; rw [hW, natDegree_comp, Nat.cast_mul, h0, mul_zero]
  have hA := natDegree_eq_lcm_of_inf_eq hGm hHm hG hH hQm hK hQF
  obtain ⟨B, hB0, hL⟩ := exists_polynomial_eq_adjoin (K := F⟮↑ₚ G, ↑ₚ H⟯)
    ⟨G, hG, subset_adjoin F _ (Set.mem_insert _ _)⟩
  exact ⟨Q, B, hK, hL, hA, natDegree_eq_gcd_of_adjoin_pair_eq hHm hG hH hQm hK hA hL⟩

/-- If `F(G)` contains a nonconstant polynomial, then the polynomial `G` is nonconstant. -/
theorem natDegree_pos_of_mem_adjoin {G P : F[X]} (hP : 0 < P.natDegree)
    (hmem : (↑ₚ P) ∈ F⟮↑ₚ G⟯) : 0 < G.natDegree := by
  obtain ⟨g, rfl⟩ := (mem_adjoin_polynomial_iff G P).mp hmem
  rw [natDegree_comp] at hP
  exact Nat.pos_of_mul_pos_left hP

/-- **Engstrom's theorem.** Let `G, H ∈ F[x]`, and suppose `F(G) ∩ F(H)` contains a polynomial
whose degree is not `0` in `F`, that is, a nonconstant polynomial whose degree is not divisible
by `char F`; then `G` and `H` are nonconstant. Then `F(G) ∩ F(H) = F(A)` and `F(G, H) = F(B)`
for polynomials `A, B` with `deg A = lcm(deg G, deg H)` and `deg B = gcd(deg G, deg H)`
(Schinzel, Theorem 5, p. 18). -/
theorem engstrom {G H : F[X]}
    (hP : ∃ P : F[X], (P.natDegree : F) ≠ 0 ∧ (↑ₚ P) ∈ F⟮↑ₚ G⟯ ⊓ F⟮↑ₚ H⟯) :
    ∃ A B : F[X], F⟮↑ₚ G⟯ ⊓ F⟮↑ₚ H⟯ = F⟮↑ₚ A⟯ ∧ F⟮↑ₚ G, ↑ₚ H⟯ = F⟮↑ₚ B⟯ ∧
      A.natDegree = Nat.lcm G.natDegree H.natDegree ∧
      B.natDegree = Nat.gcd G.natDegree H.natDegree := by
  obtain ⟨P, hPchar, hPmem⟩ := hP
  have hP0 : 0 < P.natDegree := Nat.pos_of_ne_zero fun h ↦ hPchar (by rw [h, Nat.cast_zero])
  have hG := natDegree_pos_of_mem_adjoin hP0 hPmem.1
  have hH := natDegree_pos_of_mem_adjoin hP0 hPmem.2
  have hP : ∃ P : F[X], 0 < P.natDegree ∧ (P.natDegree : F) ≠ 0 ∧
      (↑ₚ P) ∈ F⟮↑ₚ G⟯ ⊓ F⟮↑ₚ H⟯ := ⟨P, hP0, hPchar, hPmem⟩
  obtain ⟨G', hG'm, hG'deg, hG'eq⟩ := exists_monic_adjoin_eq hG
  obtain ⟨H', hH'm, hH'deg, hH'eq⟩ := exists_monic_adjoin_eq hH
  rw [← hG'eq, ← hH'eq] at hP
  obtain ⟨A, B, h1, h2, h3, h4⟩ :=
    engstrom_of_monic hG'm hH'm (hG'deg ▸ hG) (hH'deg ▸ hH) hP
  refine ⟨A, B, by rwa [← hG'eq, ← hH'eq], ?_, by rwa [← hG'deg, ← hH'deg],
    by rwa [← hG'deg, ← hH'deg]⟩
  rwa [adjoin_pair_eq_sup, ← hG'eq, ← hH'eq, ← adjoin_pair_eq_sup]

/-! ### Consequences for indecomposable polynomials -/

/-- If `F(p) = F(t)` for a polynomial `p`, then `p` is linear. -/
theorem natDegree_eq_one_of_adjoin_eq_top {p : F[X]} (h : F⟮↑ₚ p⟯ = ⊤) : p.natDegree = 1 := by
  have hX : F⟮↑ₚ (X : F[X])⟯ = ⊤ := by
    rw [_root_.RatFunc.algebraMap_X]
    exact _root_.RatFunc.adjoin_X
  obtain ⟨l, -, hl⟩ := (adjoin_polynomial_eq_iff p X).mp (h.trans hX.symm)
  have := congrArg natDegree hl
  rw [natDegree_X, natDegree_comp] at this
  exact Nat.eq_one_of_mul_eq_one_left this.symm

/-- **Engstrom's theorem when `F(G, H) = F(t)`.** Then `deg G` and `deg H` are coprime and
`F(G) ∩ F(H) = F(A)` with `deg A = deg G · deg H` (Schinzel, Theorem 5 and Corollary 1,
pp. 18–20). -/
theorem engstrom_of_adjoin_eq_top {G H : F[X]}
    (hP : ∃ P : F[X], (P.natDegree : F) ≠ 0 ∧ (↑ₚ P) ∈ F⟮↑ₚ G⟯ ⊓ F⟮↑ₚ H⟯)
    (htop : F⟮↑ₚ G, ↑ₚ H⟯ = ⊤) :
    ∃ A : F[X], F⟮↑ₚ G⟯ ⊓ F⟮↑ₚ H⟯ = F⟮↑ₚ A⟯ ∧ A.natDegree = G.natDegree * H.natDegree ∧
      Nat.Coprime G.natDegree H.natDegree := by
  obtain ⟨A, B, hA, hB, hAdeg, hBdeg⟩ := engstrom hP
  have hcop : Nat.Coprime G.natDegree H.natDegree := by
    rw [Nat.Coprime, ← hBdeg]
    exact natDegree_eq_one_of_adjoin_eq_top (hB ▸ htop)
  exact ⟨A, hA, hAdeg.trans hcop.lcm_eq_mul, hcop⟩

/-- Two indecomposable polynomials generating different fields generate `F(t)` together
(Schinzel, Corollary 3, p. 20, as used in the proof of Theorem 7, p. 22). -/
theorem adjoin_pair_eq_top_of_indecomposable {G H : F[X]} (hG : Indecomposable G)
    (hH : Indecomposable H) (hne : F⟮↑ₚ G⟯ ≠ F⟮↑ₚ H⟯) : F⟮↑ₚ G, ↑ₚ H⟯ = ⊤ := by
  have hle : F⟮↑ₚ G⟯ ≤ F⟮↑ₚ G, ↑ₚ H⟯ :=
    adjoin.mono F _ _ (Set.singleton_subset_iff.mpr (Set.mem_insert _ _))
  rcases (indecomposable_iff_forall_le hG.two_le_natDegree).mp hG _ hle with h | h
  · have hHG : F⟮↑ₚ H⟯ ≤ F⟮↑ₚ G⟯ := by
      rw [adjoin_simple_le_iff, ← h]
      exact subset_adjoin F _ (Set.mem_insert_of_mem _ rfl)
    rcases (indecomposable_iff_forall_le hH.two_le_natDegree).mp hH _ hHG with h' | h'
    · exact absurd h' hne
    · have := natDegree_eq_one_of_adjoin_eq_top h'
      have := hG.two_le_natDegree
      omega
  · exact h

/-- An arithmetic step: if `x > 0` and `x = e (a x)`, then `a ≤ 1`. -/
private theorem le_one_of_eq_mul_mul {x e a : ℕ} (hx : 0 < x) (h : x = e * (a * x)) : a ≤ 1 := by
  rcases Nat.eq_zero_or_pos e with rfl | he
  · omega
  by_contra ha
  have h1 : 2 * x ≤ a * x := Nat.mul_le_mul_right x (by omega)
  have h2 : a * x ≤ e * (a * x) := Nat.le_mul_of_pos_left _ he
  omega

/-- In the setting of Ritt's first theorem, the left factor `P₁` in a generator `P₁ ∘ G` of
`F(G) ∩ F(H)` with `deg P₁ = deg H` is indecomposable when `H` is (Schinzel, proof of
Theorem 7, p. 22). -/
theorem indecomposable_of_inf_eq {G H P₁ f : F[X]} (hG : 0 < G.natDegree)
    (hH : Indecomposable H) (hinf : F⟮↑ₚ G⟯ ⊓ F⟮↑ₚ H⟯ = F⟮↑ₚ (P₁.comp G)⟯)
    (hP₁ : P₁.natDegree = H.natDegree) (hfc : (f.natDegree : F) ≠ 0)
    (hfmem : (↑ₚ f) ∈ F⟮↑ₚ (P₁.comp G)⟯) : Indecomposable P₁ := by
  refine indecomposable_iff.mpr ⟨hP₁ ▸ hH.two_le_natDegree, fun a₁ a₂ ha ↦ ?_⟩
  rcases Nat.eq_zero_or_pos a₂.natDegree with h0 | ha₂
  · exact Or.inr (by omega)
  have hK : 0 < (a₂.comp G).natDegree := by rw [natDegree_comp]; positivity
  have hA : P₁.comp G = a₁.comp (a₂.comp G) := by rw [ha, comp_assoc]
  have hAmem : (↑ₚ (P₁.comp G)) ∈ F⟮↑ₚ G⟯ ⊓ F⟮↑ₚ H⟯ := hinf ▸ mem_adjoin_simple_self F _
  have hA0 : 0 < (P₁.comp G).natDegree := by
    rw [natDegree_comp, hP₁]; exact Nat.mul_pos (by have := hH.two_le_natDegree; omega) hG
  have hle : F⟮↑ₚ H⟯ ≤ F⟮↑ₚ H, ↑ₚ (a₂.comp G)⟯ :=
    adjoin.mono F _ _ (Set.singleton_subset_iff.mpr (Set.mem_insert _ _))
  rcases (indecomposable_iff_forall_le hH.two_le_natDegree).mp hH _ hle with h | h
  · left
    have hKH : (↑ₚ (a₂.comp G)) ∈ F⟮↑ₚ H⟯ := h ▸ subset_adjoin F _ (Set.mem_insert_of_mem _ rfl)
    have hKA : (↑ₚ (a₂.comp G)) ∈ F⟮↑ₚ (P₁.comp G)⟯ := hinf ▸ ⟨comp_mem_adjoin a₂ G, hKH⟩
    obtain ⟨e, he⟩ := (mem_adjoin_polynomial_iff _ _).mp hKA
    have hd := congrArg natDegree he
    simp only [natDegree_comp, ha] at hd
    exact le_one_of_eq_mul_mul (Nat.mul_pos ha₂ hG) (hd.trans (by ring))
  · right
    have hfK : F⟮↑ₚ (P₁.comp G)⟯ ≤ F⟮↑ₚ (a₂.comp G)⟯ :=
      adjoin_simple_le_iff.mpr (hA ▸ comp_mem_adjoin a₁ _)
    have hfH : F⟮↑ₚ (P₁.comp G)⟯ ≤ F⟮↑ₚ H⟯ := hinf ▸ inf_le_right
    have hH0 : 0 < H.natDegree := by have := hH.two_le_natDegree; omega
    obtain ⟨A', hA', hA'deg, -⟩ := engstrom_of_adjoin_eq_top
      ⟨f, hfc, hfH hfmem, hfK hfmem⟩ h
    obtain ⟨e, he⟩ := (mem_adjoin_polynomial_iff A' _).mp
      (hA' ▸ ⟨hAmem.2, hA ▸ comp_mem_adjoin a₁ _⟩ : (↑ₚ (P₁.comp G)) ∈ F⟮↑ₚ A'⟯)
    have hd := congrArg natDegree he
    rw [natDegree_comp, natDegree_comp, hA'deg, natDegree_comp, hP₁] at hd
    exact le_one_of_eq_mul_mul (Nat.mul_pos hH0 hG) (hd.trans (by ring))

/-- **The key step of Ritt's first theorem.** Let `G, H` be indecomposable with
`F(G) ≠ F(H)`, and let `f ∈ F(G) ∩ F(H)` be a nonconstant polynomial with `char F ∤ deg f`.
Then `deg G` and `deg H` are coprime and there are indecomposable `P₁, P₂` with
`P₁ ∘ G = P₂ ∘ H`, `deg P₁ = deg H`, `deg P₂ = deg G`, and `f = E ∘ P₁ ∘ G` for some `E`
(Schinzel, proof of Theorem 7, Case 2, p. 22). -/
theorem exists_comp_eq_comp_of_adjoin_ne {G H f : F[X]} (hG : Indecomposable G)
    (hH : Indecomposable H) (hne : F⟮↑ₚ G⟯ ≠ F⟮↑ₚ H⟯)
    (hfc : (f.natDegree : F) ≠ 0) (hfG : (↑ₚ f) ∈ F⟮↑ₚ G⟯) (hfH : (↑ₚ f) ∈ F⟮↑ₚ H⟯) :
    ∃ P₁ P₂ E : F[X], P₁.comp G = P₂.comp H ∧ Indecomposable P₁ ∧ Indecomposable P₂ ∧
      P₁.natDegree = H.natDegree ∧ P₂.natDegree = G.natDegree ∧
      Nat.Coprime G.natDegree H.natDegree ∧ f = E.comp (P₁.comp G) := by
  have hG0 : 0 < G.natDegree := by have := hG.two_le_natDegree; omega
  have hH0 : 0 < H.natDegree := by have := hH.two_le_natDegree; omega
  obtain ⟨A, hinf, hAdeg, hcop⟩ := engstrom_of_adjoin_eq_top ⟨f, hfc, hfG, hfH⟩
    (adjoin_pair_eq_top_of_indecomposable hG hH hne)
  have hAmem : (↑ₚ A) ∈ F⟮↑ₚ G⟯ ⊓ F⟮↑ₚ H⟯ := hinf ▸ mem_adjoin_simple_self F _
  obtain ⟨P₁, hP₁⟩ := (mem_adjoin_polynomial_iff G A).mp hAmem.1
  obtain ⟨P₂, hP₂⟩ := (mem_adjoin_polynomial_iff H A).mp hAmem.2
  have hA0 : 0 < A.natDegree := by rw [hAdeg]; positivity
  obtain ⟨E, hE⟩ := (mem_adjoin_polynomial_iff A f).mp (hinf ▸ ⟨hfG, hfH⟩)
  have hd₁ : P₁.natDegree = H.natDegree := by
    have := congrArg natDegree hP₁
    rw [natDegree_comp, hAdeg, mul_comm] at this
    exact (Nat.eq_of_mul_eq_mul_right hG0 this).symm
  have hd₂ : P₂.natDegree = G.natDegree := by
    have := congrArg natDegree hP₂
    rw [natDegree_comp, hAdeg] at this
    exact (Nat.eq_of_mul_eq_mul_right hH0 this).symm
  refine ⟨P₁, P₂, E, hP₁.symm.trans hP₂, ?_, ?_, hd₁, hd₂, hcop, hP₁ ▸ hE⟩
  · exact indecomposable_of_inf_eq hG0 hH (hP₁ ▸ hinf) hd₁ hfc (hP₁ ▸ hinf ▸ ⟨hfG, hfH⟩)
  · exact indecomposable_of_inf_eq hH0 hG (by rw [inf_comm, hinf, hP₂]) hd₂ hfc
      (hP₂ ▸ hinf ▸ ⟨hfG, hfH⟩)

end RatFunc

end POLY
