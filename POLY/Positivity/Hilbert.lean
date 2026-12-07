/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import Mathlib.Basic.Real.Basic
public import Mathlib.FieldTheory.IsRealClosed.Basic
public import POLY.Positivity.Homogenize
public import POLY.Positivity.HilbertExamples
public import POLY.Positivity.LowDegree
public import POLY.Positivity.HilbertTernary
public import POLY.Positivity.HilbertTransfer


/-!
# Hilbert's theorem on psd forms

Let `R` be a real closed field. Hilbert's theorem (1888, synopsis item 15.2) states that every
psd form of even degree `d` in `n` variables is a sum of squares exactly when `n ≤ 2`, or
`d = 2`, or `(n, d) = (3, 4)`; a psd ternary quartic is even a sum of three squares of
quadratic forms (`POLY.MvPolynomial.exists_sum_three_sq_of_mem_psdForms`). Homogenization
`x₀ᵈ f(x/x₀)` (`POLY.Positivity.Homogenize`) transfers psd and sos between polynomials of degree
at most `d` in `n - 1` variables and forms of degree `d` in `n` variables, which gives the
corresponding statement for polynomials.

## Main results

* `POLY.MvPolynomial.psdForms_eq_sosForms_iff`: Hilbert's theorem; the negative cases are
  proved from the examples of `POLY.Positivity.HilbertExamples`, the positive cases are
  `psdForms_eq_sosForms`. The cases `n ≤ 2` and `d = 2` reduce to `POLY.Positivity.LowDegree`
  (one variable after dehomogenization, completing the square); the ternary quartic case is
  `psdForms_fin_three_subset_sosForms`, from `POLY.Positivity.HilbertTransfer`: over `ℝ`,
  Pfister's construction for forms with a real zero (`POLY.Positivity.HilbertTernary`) and a
  continuity argument for positive definite forms (`POLY.Positivity.QuarticBad`), transferred to
  every real closed field by specialization.
* `POLY.MvPolynomial.forall_posSemidef_isSumSq_iff`: the dehomogenized form.

## References

* J. Bochnak, M. Coste, M.-F. Roy, *Real Algebraic Geometry*, Notation 6.3.1 and Remark 6.3.2,
  p. 111, Propositions 6.3.3 and 6.3.4, pp. 111–113, Proposition 6.3.6, pp. 113–114,
  Theorem 6.3.7, p. 114.
* M. Marshall, *Positive Polynomials and Sums of Squares*, Theorem 1.2.6, pp. 7–8.
* A. Pfister, C. Scheiderer, *An elementary proof of Hilbert's theorem on ternary quartics*,
  J. Algebra 371 (2012), 1–25.
* V. V. Prasolov, *Polynomials*, Theorem 7.1.8, p. 253.
-/

public section

open MvPolynomial Finsupp

namespace POLY

namespace MvPolynomial

variable {σ R : Type*}

section Hilbert

variable [Field R] [LinearOrder R] [IsStrictOrderedRing R] [IsRealClosed R]

/-- **Hilbert's theorem on ternary quartics.** Over a real closed field, every psd ternary quartic
form is a sum of squares (Bochnak–Coste–Roy, Theorem 6.3.7, p. 114; Marshall, Theorem 1.2.6,
pp. 7–8). -/
theorem psdForms_fin_three_subset_sosForms : psdForms (Fin 3) R 4 ⊆ sosForms (Fin 3) R 4 :=
  fun _ hf => mem_sosForms.2 ⟨(mem_psdForms.1 hf).1, isSumSq_of_mem_psdForms_fin_three hf⟩

/-- **Hilbert's theorem on psd forms, positive cases.** Over a real closed field, every psd form
of even degree `d` in `n ≥ 1` variables is a sum of squares when `n ≤ 2`, or `d = 2`, or `n = 3` and
`d = 4` (Bochnak–Coste–Roy, Theorem 6.3.7, p. 114; Marshall, Theorem 1.2.6, pp. 7–8). -/
theorem psdForms_eq_sosForms {n d : ℕ} (hn : 1 ≤ n) (hd : Even d)
    (h : n ≤ 2 ∨ d = 2 ∨ (n = 3 ∧ d = 4)) :
    psdForms (Fin n) R d = sosForms (Fin n) R d := by
  refine Set.Subset.antisymm (fun f hf => mem_sosForms.2 ⟨(mem_psdForms.1 hf).1, ?_⟩)
    (sosForms_subset_psdForms d)
  obtain ⟨hf1, hf2⟩ := mem_psdForms.1 hf
  rcases h with hn2 | rfl | ⟨rfl, rfl⟩
  · obtain rfl | rfl : n = 1 ∨ n = 2 := by omega
    · exact isSumSq_of_posSemidef_of_unique hf2
    · let e := _root_.finSuccEquiv 1
      have hF : rename e f ∈ psdForms (Option (Fin 1)) R d :=
        mem_psdForms.2 ⟨hf1.rename_isHomogeneous, posSemidef_iff.2 fun a => by
          rw [eval_rename]; exact hf2.nonneg _⟩
      have hs := isSumSq_of_mem_psdForms_option hd
        (fun g _ hg => isSumSq_of_posSemidef_of_unique hg) hF
      have hf' : f = rename e.symm (rename e f) := by
        rw [rename_rename, e.symm_comp_self, rename_id_apply]
      rw [hf']
      exact IsSumSq.map (rename e.symm).toRingHom hs
  · exact isSumSq_of_posSemidef_of_totalDegree_le_two hf1.totalDegree_le hf2
  · exact (mem_sosForms.1 (psdForms_fin_three_subset_sosForms hf)).2

/-- **Hilbert's theorem on psd forms.** Over a real closed field, for `n ≥ 1` and even `d ≥ 2`,
every psd form of degree `d` in `n` variables is a sum of squares if and only if `n ≤ 2`, or
`d = 2`, or `n = 3` and `d = 4` (Bochnak–Coste–Roy, Theorem 6.3.7, p. 114; Marshall,
Theorem 1.2.6, pp. 7–8). -/
theorem psdForms_eq_sosForms_iff {n d : ℕ} (hn : 1 ≤ n) (hd : Even d) (hd₂ : 2 ≤ d) :
    psdForms (Fin n) R d = sosForms (Fin n) R d ↔ n ≤ 2 ∨ d = 2 ∨ (n = 3 ∧ d = 4) := by
  refine ⟨fun h => ?_, psdForms_eq_sosForms hn hd⟩
  by_contra! hc
  obtain ⟨hn3, hd2, h34⟩ := hc
  have hd4 : 6 ≤ d ∨ d = 4 := by obtain ⟨j, rfl⟩ := hd; omega
  rcases hd4 with h6 | rfl
  · have := pow_mul_rename_motzkinForm_mem (R := R) hn3 hd h6
    exact this.2 (h ▸ this.1)
  · have := pow_mul_rename_choiLamForm_mem (R := R) (by omega : 4 ≤ n) hd le_rfl
    exact this.2 (h ▸ this.1)

/-- **Hilbert's theorem for polynomials, positive cases.** Over a real closed field, every psd
polynomial of total degree at most `d` (`d` even) in `m` variables is a sum of squares when
`m ≤ 1`, or `d = 2`, or `m = 2` and `d = 4` (Marshall, Theorem 1.2.6, pp. 7–8, with
Proposition 1.2.4, p. 7). -/
theorem forall_posSemidef_isSumSq {m d : ℕ} (hd : Even d) (h : m ≤ 1 ∨ d = 2 ∨ (m = 2 ∧ d = 4))
    (f : MvPolynomial (Fin m) R) (hdeg : f.totalDegree ≤ d) (hf : PosSemidef f) : IsSumSq f := by
  -- homogenize and rename `Option (Fin m)` to `Fin (m + 1)`
  let e := _root_.finSuccEquiv m
  have hF : rename e.symm (homogenize d f) ∈ psdForms (Fin (m + 1)) R d := by
    refine mem_psdForms.2 ⟨(isHomogeneous_homogenize hdeg).rename_isHomogeneous,
      posSemidef_iff.2 fun a => ?_⟩
    rw [eval_rename]
    exact posSemidef_iff.1 ((posSemidef_homogenize_iff hd hdeg).2 hf) _
  rw [psdForms_eq_sosForms (by omega) hd (by omega)] at hF
  obtain ⟨k, g, hg⟩ := IsSumSq.exists_fin (mem_sosForms.1 hF).2
  rw [← isSumSq_homogenize_iff hd hdeg]
  have : homogenize d f = rename e (rename e.symm (homogenize d f)) := by
    rw [rename_rename, e.self_comp_symm, rename_id_apply]
  rw [this, hg, map_sum]
  simpa only [map_pow] using IsSumSq.sum_sq Finset.univ _

/-- **Hilbert's theorem for polynomials.** Over a real closed field, for even `d ≥ 2`, every
psd polynomial of total degree at most `d` in `m` variables is a sum of squares if and only if
`m ≤ 1`, or `d = 2`, or `m = 2` and `d = 4` (Marshall, Theorem 1.2.6, pp. 7–8, with
Proposition 1.2.4, p. 7). -/
theorem forall_posSemidef_isSumSq_iff {m d : ℕ} (hd : Even d) (hd₂ : 2 ≤ d) :
    (∀ f : MvPolynomial (Fin m) R, f.totalDegree ≤ d → PosSemidef f → IsSumSq f) ↔
      m ≤ 1 ∨ d = 2 ∨ (m = 2 ∧ d = 4) := by
  refine ⟨fun h => ?_, fun h => forall_posSemidef_isSumSq hd h⟩
  by_contra! hc
  obtain ⟨hm, hd2, h24⟩ := hc
  have hd4 : 6 ≤ d ∨ d = 4 := by obtain ⟨j, rfl⟩ := hd; omega
  rcases hd4 with h6 | rfl
  · have hinj := Fin.castLE_injective (by omega : 2 ≤ m)
    refine not_isSumSq_motzkin (R := R) (IsSumSq.of_rename hinj (h _ ?_ ?_))
    · exact (totalDegree_rename_le _ _).trans (totalDegree_motzkin_le.trans h6)
    · exact posSemidef_iff.2 fun a => by
        rw [eval_rename]; exact posSemidef_motzkin.nonneg _
  · have hm3 : 3 ≤ m := by omega
    have hinj := Fin.castLE_injective hm3
    exact not_isSumSq_choiLam_dehomogenized (hinj.ne (by decide : (0 : Fin 3) ≠ 1))
      (hinj.ne (by decide : (0 : Fin 3) ≠ 2)) (hinj.ne (by decide : (1 : Fin 3) ≠ 2))
      (h _ (totalDegree_choiLamDehom_le _ _ _) (posSemidef_choiLamDehom _ _ _))

end Hilbert

end MvPolynomial

end POLY
