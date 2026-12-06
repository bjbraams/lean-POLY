/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import Mathlib.Algebra.Polynomial.RuleOfSigns
public import TauCeti.Algebra.Polynomial.Sturm.Infinity

/-!
# Descartes' rule of signs and the Budan–Fourier theorem

Mathlib's `Polynomial.roots_countP_pos_le_signVariations` is the inequality
`pos(f) ≤ Var(f)` of Descartes' rule of signs, where `Var(f) = f.signVariations` is the number
of sign variations of the coefficients of `f` and `pos(f) = f.roots.countP (0 < ·)` is the
number of positive roots counted with multiplicity. This file states the parity part of the
rule, its consequences for `Var(f) ∈ {0, 1}`, and the equality for polynomials all of whose
roots are real (synopsis item 7.3), and the Budan–Fourier theorem (synopsis item 7.4), which
counts the roots in a half-open interval `(a, b]` by the drop of the sign variations of the
sequence of derivatives `Der(f) = (f, f', …, f⁽ⁿ⁾)`.

Sign variations of a list of polynomials at a point, at `+∞` and at `-∞` are TauCeti's
`TauCeti.Sturm.signVariationsAt`, `TauCeti.Sturm.signVariationsAtTop` and
`TauCeti.Sturm.signVariationsAtBot`; at `±∞` they are computed from the leading coefficients
and the parities of the degrees. The hypothesis that all roots of `f ∈ R[x]` in `R[i]` lie in
`R` is expressed as `Multiset.card f.roots = f.natDegree`.

## Main definitions

* `POLY.Polynomial.fourierSequence f`: the list `[f, f', …, f⁽ⁿ⁾]`, `n = natDegree f`.

## Main results

* `POLY.Polynomial.exists_signVariations_eq_countP_pos_add_two_mul`: `Var(f) - pos(f)` is a
  nonnegative even number.
* `POLY.Polynomial.countP_pos_roots_eq_one_of_signVariations_eq_one` and
  `POLY.Polynomial.existsUnique_pos_root_of_signVariations_eq_one`: one sign variation forces
  exactly one positive root, which is simple.
* `POLY.Polynomial.signVariations_eq_countP_pos_of_card_roots_eq_natDegree`: equality
  `Var(f) = pos(f)` when all roots are real.
* `POLY.Polynomial.budan_fourier` and its variants at `±∞`: `Var(Der f; a) - Var(Der f; b)` is
  the number of roots in `(a, b]` plus a nonnegative even number, with equality when all roots
  are real.

## References

* S. Basu, R. Pollack, M.-F. Roy, *Algorithms in Real Algebraic Geometry*, Notation 2.32 and
  Theorem 2.33, p. 44, Notation 2.34 and Theorem 2.35, pp. 44–45, Remark 2.38, p. 47.
* M. Mignotte, *Mathematics for Computer Algebra*, Theorem 5.5 and its Complement, p. 197,
  Proposition 5.7, p. 199.
-/

public section

open Polynomial TauCeti.Sturm

namespace POLY

namespace Polynomial

variable {R : Type*}

section Descartes

section OrderedDomain

variable [CommRing R] [LinearOrder R] [IsStrictOrderedRing R]

/-- **Descartes' rule of signs, exact case.** If all roots of `f` are real, that is, `f` has
`natDegree f` roots in `R` counted with multiplicity, then the number of sign variations of the
coefficients of `f` equals the number of positive roots of `f` counted with multiplicity
(Mignotte, Proposition 5.7, p. 199; Basu–Pollack–Roy, Remark 2.38, p. 47). This holds over
every ordered integral domain. -/
theorem signVariations_eq_countP_pos_of_card_roots_eq_natDegree (f : R[X])
    (hf : Multiset.card f.roots = f.natDegree) :
    f.signVariations = f.roots.countP (0 < ·) := by
  sorry

/-- If the coefficients of `f` have no sign variation, `f` has no positive root (Mignotte,
Complement to Theorem 5.5, p. 197). This follows from Mathlib's
`Polynomial.roots_countP_pos_le_signVariations`. -/
theorem countP_pos_roots_eq_zero_of_signVariations_eq_zero {f : R[X]}
    (hf : f.signVariations = 0) : f.roots.countP (0 < ·) = 0 := by
  have := f.roots_countP_pos_le_signVariations
  omega

end OrderedDomain

variable [Field R] [LinearOrder R] [IsStrictOrderedRing R] [IsRealClosed R]

/-- **Descartes' rule of signs.** Over a real closed field, the number `Var(f)` of sign
variations of the coefficients of `f` is the number `pos(f)` of positive roots of `f`, counted
with multiplicity, plus a nonnegative even number (Basu–Pollack–Roy, Theorem 2.33, p. 44;
Mignotte, Theorem 5.5, p. 197). For `f = 0` both sides vanish. -/
theorem exists_signVariations_eq_countP_pos_add_two_mul (f : R[X]) :
    ∃ k : ℕ, f.signVariations = f.roots.countP (0 < ·) + 2 * k := by
  sorry

/-- The difference `Var(f) - pos(f)` is even (Basu–Pollack–Roy, Theorem 2.33, p. 44). -/
theorem even_signVariations_sub_countP_pos (f : R[X]) :
    Even (f.signVariations - f.roots.countP (0 < ·)) := by
  obtain ⟨k, hk⟩ := exists_signVariations_eq_countP_pos_add_two_mul f
  exact ⟨k, by omega⟩

/-- If the coefficients of `f` have exactly one sign variation, `f` has exactly one positive
root counted with multiplicity (Mignotte, Complement to Theorem 5.5, p. 197). -/
theorem countP_pos_roots_eq_one_of_signVariations_eq_one {f : R[X]}
    (hf : f.signVariations = 1) : f.roots.countP (0 < ·) = 1 := by
  obtain ⟨k, hk⟩ := exists_signVariations_eq_countP_pos_add_two_mul f
  have := f.roots_countP_pos_le_signVariations
  omega

/-- If the coefficients of `f` have exactly one sign variation, `f` has a unique positive root,
and this root is simple (Mignotte, Complement to Theorem 5.5, p. 197). -/
theorem existsUnique_pos_root_of_signVariations_eq_one {f : R[X]}
    (hf : f.signVariations = 1) :
    ∃ x, 0 < x ∧ f.IsRoot x ∧ f.rootMultiplicity x = 1 ∧
      ∀ y, 0 < y → f.IsRoot y → y = x := by
  have h1 := countP_pos_roots_eq_one_of_signVariations_eq_one hf
  have hf0 : f ≠ 0 := by
    rintro rfl
    simp at hf
  rw [Multiset.countP_eq_card_filter, Multiset.card_eq_one] at h1
  obtain ⟨x, hx⟩ := h1
  have hxm : x ∈ f.roots.filter (0 < ·) := by simp [hx]
  rw [Multiset.mem_filter] at hxm
  refine ⟨x, hxm.2, (mem_roots hf0).1 hxm.1, ?_, fun y hy hry => ?_⟩
  · rw [← count_roots, ← Multiset.count_filter_of_pos (p := (0 < ·)) hxm.2, hx]
    simp
  · have : y ∈ f.roots.filter (0 < ·) := Multiset.mem_filter.2 ⟨(mem_roots hf0).2 hry, hy⟩
    rw [hx] at this
    simpa using this

end Descartes

section BudanFourier

section Semiring

variable [Semiring R]

/-- The *Fourier sequence* `Der(f) = [f, f', f'', …, f⁽ⁿ⁾]` of a polynomial `f` of degree `n`,
the list of its successive derivatives up to order `natDegree f`. -/
noncomputable def fourierSequence (f : R[X]) : List R[X] :=
  (List.range (f.natDegree + 1)).map fun i => derivative^[i] f

theorem fourierSequence_def (f : R[X]) :
    fourierSequence f = (List.range (f.natDegree + 1)).map fun i => derivative^[i] f :=
  (rfl)

@[simp]
theorem length_fourierSequence (f : R[X]) : (fourierSequence f).length = f.natDegree + 1 := by
  simp [fourierSequence]

end Semiring

variable [Field R] [LinearOrder R] [IsStrictOrderedRing R] [IsRealClosed R]

/-- **Budan–Fourier theorem.** Let `a < b` in a real closed field. The number of sign
variations of `Der(f) = (f, f', …, f⁽ⁿ⁾)` at `a` exceeds that at `b` by the number of roots of
`f` in `(a, b]`, counted with multiplicity, plus a nonnegative even number (Basu–Pollack–Roy,
Theorem 2.35, pp. 44–45). No hypothesis on `f(a)`, `f(b)` is needed; for `f = 0` both counts
vanish. -/
theorem budan_fourier (f : R[X]) {a b : R} (hab : a < b) :
    ∃ k : ℕ, signVariationsAt (fourierSequence f) a =
      signVariationsAt (fourierSequence f) b + f.roots.countP (fun x => a < x ∧ x ≤ b) +
        2 * k := by
  sorry

/-- **Budan–Fourier theorem, exact case.** If all roots of `f` lie in `R`, the drop of the sign
variations of `Der(f)` from `a` to `b` is exactly the number of roots in `(a, b]`
(Basu–Pollack–Roy, Remark 2.38, p. 47). -/
theorem budan_fourier_of_card_roots_eq_natDegree (f : R[X])
    (hf : Multiset.card f.roots = f.natDegree) {a b : R} (hab : a < b) :
    signVariationsAt (fourierSequence f) a =
      signVariationsAt (fourierSequence f) b + f.roots.countP (fun x => a < x ∧ x ≤ b) := by
  sorry

/-- **Budan–Fourier theorem on `(a, +∞)`.** The variations of `Der(f)` at `a` exceed those at
`+∞`, computed from the leading coefficients, by the number of roots of `f` greater than `a`
plus a nonnegative even number (Basu–Pollack–Roy, Theorem 2.35, pp. 44–45). With `a = 0` this
is Descartes' rule of signs. -/
theorem budan_fourier_atTop (f : R[X]) (a : R) :
    ∃ k : ℕ, signVariationsAt (fourierSequence f) a =
      signVariationsAtTop (fourierSequence f) + f.roots.countP (a < ·) + 2 * k := by
  sorry

/-- **Budan–Fourier theorem on `(a, +∞)`, exact case** (Basu–Pollack–Roy, Remark 2.38,
p. 47). -/
theorem budan_fourier_atTop_of_card_roots_eq_natDegree (f : R[X])
    (hf : Multiset.card f.roots = f.natDegree) (a : R) :
    signVariationsAt (fourierSequence f) a =
      signVariationsAtTop (fourierSequence f) + f.roots.countP (a < ·) := by
  sorry

/-- **Budan–Fourier theorem on `(-∞, b]`.** The variations of `Der(f)` at `-∞`, computed from
the leading coefficients and the parities of the degrees, exceed those at `b` by the number of
roots of `f` at most `b` plus a nonnegative even number (Basu–Pollack–Roy, Theorem 2.35,
pp. 44–45). -/
theorem budan_fourier_atBot (f : R[X]) (b : R) :
    ∃ k : ℕ, signVariationsAtBot (fourierSequence f) =
      signVariationsAt (fourierSequence f) b + f.roots.countP (· ≤ b) + 2 * k := by
  sorry

/-- **Budan–Fourier theorem on `(-∞, b]`, exact case** (Basu–Pollack–Roy, Remark 2.38,
p. 47). -/
theorem budan_fourier_atBot_of_card_roots_eq_natDegree (f : R[X])
    (hf : Multiset.card f.roots = f.natDegree) (b : R) :
    signVariationsAtBot (fourierSequence f) =
      signVariationsAt (fourierSequence f) b + f.roots.countP (· ≤ b) := by
  sorry

/-- **Budan–Fourier theorem on the whole line.** The variations of `Der(f)` at `-∞` exceed those
at `+∞` by the number of roots of `f` in `R` plus a nonnegative even number
(Basu–Pollack–Roy, Theorem 2.35, pp. 44–45). -/
theorem budan_fourier_atBot_atTop (f : R[X]) :
    ∃ k : ℕ, signVariationsAtBot (fourierSequence f) =
      signVariationsAtTop (fourierSequence f) + Multiset.card f.roots + 2 * k := by
  sorry

/-- **Budan–Fourier theorem on the whole line, exact case.** If all roots of `f` lie in `R`,
the variations of `Der(f)` at `-∞` exceed those at `+∞` by exactly the number of roots
(Basu–Pollack–Roy, Remark 2.38, p. 47). -/
theorem budan_fourier_atBot_atTop_of_card_roots_eq_natDegree (f : R[X])
    (hf : Multiset.card f.roots = f.natDegree) :
    signVariationsAtBot (fourierSequence f) =
      signVariationsAtTop (fourierSequence f) + Multiset.card f.roots := by
  sorry

end BudanFourier

end Polynomial

end POLY
