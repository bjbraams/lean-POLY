import Mathlib
import TauCeti.LinearAlgebra.QuadraticForm.Witt.Pfister.Basic

/-!
# The Positivstellensatz and Hilbert's seventeenth problem: suggested statements

This file is not the roadmap: the roadmap is `README.md`, and this file is not an exhaustive
checklist. It states, against the pinned Mathlib and Tau Ceti, the statements of the README that
carry a Lean name, each with every conclusion the README attaches to it, together with the
definitions their statements need.

The headline theorems, each with `sorry`, are the formal Positivstellensatz
`exists_add_sq_add_eq_zero_iff` with the theorems on prime cones behind it
(`exists_le_isOrdering_of_isPreordering`, `isOrdering_iff_exists_ringHom`); the Positivstellensatz
of Krivine and Stengle `exists_add_sq_add_eq_zero_iff_forall_eval` and its three forms
`exists_mul_eq_one_add_iff`, `exists_mul_eq_pow_add_iff`, `exists_neg_pow_mem_iff`; the real
Nullstellensatz `vanishingIdeal_zeroLocus_eq_realRadical`; Artin's theorem
`isSumSq_algebraMap_fractionRing_iff` with its subfield and Archimedean forms
(`exists_sum_pos_mul_sq_of_nonneg`, `exists_sum_pos_mul_sq_of_nonneg_of_archimedean`); the theorem
of Pfister `exists_sum_pfisterForm_mul_sq_eq_of_isSumSq`; Cassels' lemma
`exists_X_sq_add_C_eq_sum_sq_iff` with the lower bounds `not_exists_one_add_sum_sq_eq_sum_sq` and
`pythagorasNumber_add_le`; Wörmann's theorem `isArchimedeanCone_preorderingClosure_iff` and
Schmüdgen's Positivstellensatz `mem_preorderingClosure_of_isCompact`; Hilbert's theorem on ternary
quartics `exists_eq_sum_three_sq_of_isHomogeneous` with its three steps
(`Polynomial.exists_quartic_decomposition`, `exists_eq_sum_three_sq_of_eval_eq_zero`,
`exists_sum_mul_eq_of_isHomogeneous`); Hilbert's classification `forall_isSumSq_of_nonneg_iff`;
and Pólya's theorem over Archimedean real closed fields `coeff_pos_of_forall_pos`. The other
statements with `sorry` are the finite formula for `T(g)`, the theory of real ideals and of the
real radical, the characterization of the Pythagoras number and the two statements on polynomials
in one variable.

Eight statements are short compositions of supplier lemmas and are proved here; they are API
of the owned definitions and not targets: `preorderingClosure_le_iff`,
`isPreordering_preorderingClosure_iff`, `map_preorderingClosure_le`, `map_preorderingClosure`,
`Ideal.isReal_realRadical`, `Ideal.realRadical_le_iff`, `pfisterForm_neg_one`, and Pfister's bound
`exists_eq_sum_sq_of_isSumSq_of_trdeg_le`, which is proved from the admitted
`exists_sum_pfisterForm_mul_sq_eq_of_isSumSq`.

The README's other targets are stated there in prose, each because it is a short step from a
Lean-named statement: the preordering of an empty family and the adjunction of one generator in
1.1 (the empty case of `mem_preorderingClosure_iff`, and `preorderingClosure_le_iff` with Tau
Ceti's `Subsemiring.IsPreordering.adjoin_le_iff`); the existence of an ordering on a semireal ring
in 1.2 (`exists_le_isOrdering_of_isPreordering` applied to the sums of squares); the emptiness
criterion in 2.2 (the case `f = -1` of `exists_mul_eq_one_add_iff`); the inclusion of the radical
in the real radical and the fixed points of the real radical in 3.2 (`Ideal.IsReal.isRadical`,
`Ideal.isReal_realRadical` and `Ideal.realRadical_le_iff`); the characterization of the ideals
with `I = 𝓘(𝓩(I))` in 3.3 (`vanishingIdeal_zeroLocus_eq_realRadical` with the same two facts);
rational functions and the control of denominators in 4.1 (`isSumSq_algebraMap_fractionRing_iff`
applied to `p q`, and `exists_mul_eq_pow_add_iff` with the empty family); the rational
numbers in 4.3 (`exists_sum_pos_mul_sq_of_nonneg_of_archimedean` and Lagrange's four squares);
the Pythagoras numbers of real closed fields and of `ℚ` in 5.1 (`pythagorasNumber_le_iff`);
the product of two sums of `2ᵐ` squares in 5.2 (roundness of the form `⟨1, …, 1⟩`);
Pfister's bound for nonnegative polynomials and the bounds `n + 1 ≤ p(R(x₁, …, xₙ)) ≤ 2ⁿ` in 5.3
(`exists_eq_sum_sq_of_isSumSq_of_trdeg_le` with `isSumSq_algebraMap_fractionRing_iff`, and
`pythagorasNumber_add_le`); the approximate form of Schmüdgen's theorem in 6.2
(`mem_preorderingClosure_of_isCompact` applied to `f + ε`); and the dehomogenized ternary quartic
in 7.4 (`exists_eq_sum_three_sq_of_isHomogeneous` after homogenization).

Conventions. An ordered real closed field is `[Field R] [LinearOrder R] [IsStrictOrderedRing R]
[IsRealClosed R]`. Cones are subsemirings: Mathlib's `Subsemiring.IsPreordering` (contains the
squares and not `-1`) and `Subsemiring.IsOrdering` (the prime cones of Bochnak–Coste–Roy), with
support `P.support` (`AddSubmonoid.support`); the sums of squares form `Subsemiring.sumSq`. Sums
of squares are Mathlib's `IsSumSq`; `IsSemireal` and `IsFormallyReal` are Mathlib's. Polynomials
are `MvPolynomial σ R`, points are functions `σ → R`, and the field of rational functions is
`FractionRing (MvPolynomial σ R)`; the index type `σ` is finite in 3.3 and in Layer 6 and
arbitrary elsewhere. Forms are `MvPolynomial.IsHomogeneous`; zero sets and vanishing ideals are
`MvPolynomial.zeroLocus` and `MvPolynomial.vanishingIdeal`. Pfister forms are Tau Ceti's
`TauCeti.pfisterForm`, with `⟨⟨a⟩⟩ = ⟨1, -a⟩`. The definitions carry no `sorry`.

Supplier lemmas of Mathlib that a route uses are checked by `#check` next to the statements that
use them. Supplier lemmas of Tau Ceti that occur in no statement are named, with their files, in
the docstrings of the statements that use them.

The declarations live in the namespace `TauCetiRoadmap.PositivstellensatzAndHilbertSeventeenth`;
in Tau Ceti they belong to the namespace `TauCeti` or to the namespaces of the objects they are
about. `IsArchimedeanCone` is a verbatim local copy of a definition owned by the roadmap on
multivariate moment problems (its §1.1).
-/

noncomputable section

open MvPolynomial

namespace TauCetiRoadmap.PositivstellensatzAndHilbertSeventeenth

universe u

/-! ## Local copy of a definition owned by another roadmap -/

section LocalCopy

variable {A : Type*} [CommRing A] [Algebra ℝ A]

/-- Verbatim copy of §1.1 of the roadmap on multivariate moment problems: a subset `Q` is
Archimedean when every element is bounded above by a scalar: `c - a ∈ Q` for some real `c`
(Schmüdgen 2017, Definition 12.5). -/
def IsArchimedeanCone (Q : Set A) : Prop :=
  ∀ a : A, ∃ c : ℝ, algebraMap ℝ A c - a ∈ Q

end LocalCopy

/-! ## Layer 1: Preorderings, prime cones and the formal Positivstellensatz -/

section Preordering

variable {A B : Type*} [CommRing A] [CommRing B] {ι κ ν : Type*}

/-- 1.1 The cone `T(g)` generated by a family `g`: the least subsemiring containing every square
and every `g i` (Bochnak–Coste–Roy, Example 4.2.2 d), p. 86; Marshall, §2.1, p. 24). It is a
preordering in Mathlib's sense exactly when it does not contain `-1`. -/
def preorderingClosure (g : ι → A) : Subsemiring A :=
  Subsemiring.closure ({x | IsSquare x} ∪ Set.range g)

/-- 1.1 `T(g)` is the least subsemiring containing the squares and the `g i`: the universal
property of `Subsemiring.closure`. Proved here; API of the definition. -/
theorem preorderingClosure_le_iff {g : ι → A} {S : Subsemiring A} :
    preorderingClosure g ≤ S ↔ (∀ x : A, IsSquare x → x ∈ S) ∧ ∀ i, g i ∈ S := by
  simp [preorderingClosure, Subsemiring.closure_le, Set.subset_def, or_imp, forall_and]

/-- 1.1 For a finite family, `T(g)` consists of the sums `∑_{e ⊆ ι} sₑ ∏_{i ∈ e} gᵢ` with sums of
squares `sₑ` (Prestel–Delzell, Notation 4.2.9, p. 90; Marshall, §2.1, p. 24). -/
theorem mem_preorderingClosure_iff [Fintype ι] {g : ι → A} {p : A} :
    p ∈ preorderingClosure g ↔ ∃ s : Finset ι → A, (∀ e, IsSumSq (s e)) ∧
      p = ∑ e ∈ Finset.univ.powerset, s e * ∏ i ∈ e, g i := by
  sorry

/-- 1.1 `T(g)` is a preordering exactly when it does not contain `-1`. Proved here; API of the
definition. -/
theorem isPreordering_preorderingClosure_iff (g : ι → A) :
    (preorderingClosure g).IsPreordering ↔ -1 ∉ preorderingClosure g :=
  ⟨fun h => h.neg_one_notMem, fun h => ⟨fun hx => Subsemiring.subset_closure (Or.inl hx), h⟩⟩

/-- 1.1 A ring homomorphism maps `T(g)` into `T(f ∘ g)`. Proved here; API of the definition. -/
theorem map_preorderingClosure_le (f : A →+* B) (g : ι → A) :
    (preorderingClosure g).map f ≤ preorderingClosure (f ∘ g) := by
  rw [preorderingClosure, RingHom.map_closureS, Subsemiring.closure_le]
  rintro _ ⟨x, hx | ⟨i, rfl⟩, rfl⟩
  · exact Subsemiring.subset_closure (Or.inl (hx.map f))
  · exact Subsemiring.subset_closure (Or.inr ⟨i, rfl⟩)

/-- 1.1 A surjective ring homomorphism maps `T(g)` onto `T(f ∘ g)`. Proved here; API of the
definition. -/
theorem map_preorderingClosure (f : A →+* B) (hf : Function.Surjective f) (g : ι → A) :
    (preorderingClosure g).map f = preorderingClosure (f ∘ g) := by
  refine le_antisymm (map_preorderingClosure_le f g) (preorderingClosure_le_iff.2 ⟨?_, fun i =>
    Subsemiring.mem_map.2 ⟨g i, Subsemiring.subset_closure (Or.inr ⟨i, rfl⟩), rfl⟩⟩)
  rintro _ ⟨y, rfl⟩
  obtain ⟨x, rfl⟩ := hf y
  exact Subsemiring.mem_map.2
    ⟨x * x, Subsemiring.subset_closure (Or.inl ⟨x, rfl⟩), map_mul f x x⟩

-- Route tools of 1.2: the criterion for a preordering to be an ordering, and the support of an
-- ordering.
#check @Subsemiring.IsPreordering.isOrdering_iff
#check @Subsemiring.IsOrdering.isPrime_supportIdeal

/-- 1.2 Every preordering of a commutative ring lies in an ordering (Bochnak–Coste–Roy, Theorem
4.3.7, (i) ⇒ (ii), p. 89). The case of a field is Tau Ceti's
`Subsemiring.IsPreordering.exists_le_isOrdering`; the route uses
`Subsemiring.IsPreordering.adjoin` and `Subsemiring.IsPreordering.iSup`
(TauCeti/Algebra/Order/Ring/Ordering/Basic.lean), and for the sums of squares of a semireal ring
`Subsemiring.IsPreordering.sumSq`. -/
theorem exists_le_isOrdering_of_isPreordering {P : Subsemiring A} (hP : P.IsPreordering) :
    ∃ Q : Subsemiring A, P ≤ Q ∧ Q.IsOrdering := by
  sorry

/-- 1.2 Prime cones are the pullbacks of nonnegative cones (Bochnak–Coste–Roy, Proposition 4.3.4,
p. 89, and Theorem 4.3.7, (ii) ⇒ (iii), p. 90): a subsemiring of `A` is an ordering exactly when
it is `{a | 0 ≤ φ a}` for a homomorphism `φ` into an ordered real closed field. The route takes
a real closure from Tau Ceti's `TauCeti.RealClosure.exists_realClosure`. -/
theorem isOrdering_iff_exists_ringHom {A : Type u} [CommRing A] (P : Subsemiring A) :
    P.IsOrdering ↔ ∃ (F : Type u) (_ : Field F) (_ : LinearOrder F)
      (_ : IsStrictOrderedRing F) (_ : IsRealClosed F) (φ : A →+* F), ∀ a, a ∈ P ↔ 0 ≤ φ a := by
  sorry

/-- 1.3 The formal Positivstellensatz for arbitrary families (Bochnak–Coste–Roy, Proposition
4.4.1, p. 91): `p + b² + c = 0` with `p ∈ T(f)`, `b` in the monoid generated by `g` and `c` in the
ideal generated by `h` exactly when no ordering contains every `f j`, has every `h l` in its
support and no `g k` in it. -/
theorem exists_add_sq_add_eq_zero_iff (f : ι → A) (g : κ → A) (h : ν → A) :
    (∃ p ∈ preorderingClosure f, ∃ b ∈ Submonoid.closure (Set.range g),
        ∃ c ∈ Ideal.span (Set.range h), p + b ^ 2 + c = 0) ↔
      ¬ ∃ P : Subsemiring A, P.IsOrdering ∧ (∀ j, f j ∈ P) ∧ (∀ k, g k ∉ P.support) ∧
        ∀ l, h l ∈ P.support := by
  sorry

end Preordering

/-! ## Layer 2: The Positivstellensatz over a real closed field -/

section Positivstellensatz

variable {R : Type*} [Field R] [LinearOrder R] [IsStrictOrderedRing R] [IsRealClosed R]
  {σ ι κ ν : Type*}

/-- 2.1 The Positivstellensatz of Krivine and Stengle in general form (Bochnak–Coste–Roy,
Theorem 4.4.2, p. 92): for finite families of polynomials over an ordered real closed field, the
set `{x | f j x ≥ 0, g k x ≠ 0, h l x = 0}` is empty exactly when `p + b² + c = 0` for some
`p ∈ T(f)`, `b` in the monoid generated by `g` and `c` in the ideal generated by `h`. The route
uses Tau Ceti's `RingHom.strictMono_of_isRealClosed` (TauCeti/FieldTheory/RealClosure/Hom.lean)
for the residue homomorphism. -/
theorem exists_add_sq_add_eq_zero_iff_forall_eval [Finite ι] [Finite κ] [Finite ν]
    (f : ι → MvPolynomial σ R) (g : κ → MvPolynomial σ R) (h : ν → MvPolynomial σ R) :
    (∃ p ∈ preorderingClosure f, ∃ b ∈ Submonoid.closure (Set.range g),
        ∃ c ∈ Ideal.span (Set.range h), p + b ^ 2 + c = 0) ↔
      ∀ x : σ → R,
        ¬ ((∀ j, 0 ≤ eval x (f j)) ∧ (∀ k, eval x (g k) ≠ 0) ∧ ∀ l, eval x (h l) = 0) := by
  sorry

variable [Finite ι]

/-- 2.2 Strict positivity on `K(g) = {x | g i x ≥ 0}` (Bochnak–Coste–Roy, Corollary 4.4.3 (ii),
p. 92; Marshall, Positivstellensatz 2.2.1 (1), p. 25; Prestel–Delzell, Positivstellensatz 4.2.10,
p. 90). -/
theorem exists_mul_eq_one_add_iff (g : ι → MvPolynomial σ R) (f : MvPolynomial σ R) :
    (∃ p ∈ preorderingClosure g, ∃ q ∈ preorderingClosure g, p * f = 1 + q) ↔
      ∀ x : σ → R, (∀ i, 0 ≤ eval x (g i)) → 0 < eval x f := by
  sorry

/-- 2.2 Nonnegativity on `K(g)` (Bochnak–Coste–Roy, Corollary 4.4.3 (i), p. 92; Marshall,
Positivstellensatz 2.2.1 (2), p. 25; Prestel–Delzell, Theorem 4.2.11, p. 90). -/
theorem exists_mul_eq_pow_add_iff (g : ι → MvPolynomial σ R) (f : MvPolynomial σ R) :
    (∃ m : ℕ, ∃ p ∈ preorderingClosure g, ∃ q ∈ preorderingClosure g,
        p * f = f ^ (2 * m) + q) ↔
      ∀ x : σ → R, (∀ i, 0 ≤ eval x (g i)) → 0 ≤ eval x f := by
  sorry

/-- 2.2 Vanishing on `K(g)` (Bochnak–Coste–Roy, Corollary 4.4.3 (iii), p. 92; Marshall,
Positivstellensatz 2.2.1 (3), p. 25). -/
theorem exists_neg_pow_mem_iff (g : ι → MvPolynomial σ R) (f : MvPolynomial σ R) :
    (∃ m : ℕ, -f ^ (2 * m) ∈ preorderingClosure g) ↔
      ∀ x : σ → R, (∀ i, 0 ≤ eval x (g i)) → eval x f = 0 := by
  sorry

end Positivstellensatz

/-! ## Layer 3: Real ideals and the real Nullstellensatz -/

section RealIdeal

variable {A : Type*} [CommRing A]

/-- 3.1 An ideal is real when a sum of squares lies in it only if each term does
(Bochnak–Coste–Roy, Definition 4.1.3, p. 84). -/
def Ideal.IsReal (I : Ideal A) : Prop :=
  ∀ (n : ℕ) (a : Fin n → A), ∑ i, a i ^ 2 ∈ I → ∀ i, a i ∈ I

/-- 3.2 The real radical: the intersection of the real ideals containing `I` (Bochnak–Coste–Roy,
Proposition 4.1.7, p. 85). The whole ring is real, so the intersection is over a nonempty
family. -/
def Ideal.realRadical (I : Ideal A) : Ideal A :=
  sInf {J : _root_.Ideal A | I ≤ J ∧ IsReal J}

/-- 3.1 `I` is real exactly when the quotient is formally real. -/
theorem Ideal.isReal_iff_isFormallyReal_quotient (I : Ideal A) :
    IsReal I ↔ IsFormallyReal (A ⧸ I) := by
  sorry

/-- 3.1 A real ideal is radical (Bochnak–Coste–Roy, Lemma 4.1.5, p. 84). -/
theorem Ideal.IsReal.isRadical {I : Ideal A} (hI : IsReal I) : I.IsRadical := by
  sorry

/-- 3.1 The minimal primes over a real ideal, Mathlib's `Ideal.minimalPrimes`, are real
(Bochnak–Coste–Roy, Lemma 4.1.5, p. 84, stated there for noetherian rings). -/
theorem Ideal.IsReal.of_mem_minimalPrimes {I P : Ideal A} (hI : IsReal I)
    (hP : P ∈ I.minimalPrimes) : IsReal P := by
  sorry

/-- 3.1 A prime ideal is real exactly when the fraction field of the quotient is real
(Bochnak–Coste–Roy, Lemma 4.1.6, p. 84). -/
theorem Ideal.isReal_iff_isSemireal_fractionRing (P : Ideal A) [P.IsPrime] :
    IsReal P ↔ IsSemireal (FractionRing (A ⧸ P)) := by
  sorry

/-- 3.2 The real radical is `{a | a^{2m} + s ∈ I}` with `s` a sum of squares
(Bochnak–Coste–Roy, Proposition 4.1.7, p. 85). -/
theorem Ideal.mem_realRadical_iff {I : Ideal A} {a : A} :
    a ∈ realRadical I ↔ ∃ m : ℕ, ∃ s : A, IsSumSq s ∧ a ^ (2 * m) + s ∈ I := by
  sorry

/-- 3.2 The real radical is real: an intersection of real ideals is real. Proved here; API of
the definition. -/
theorem Ideal.isReal_realRadical (I : Ideal A) : IsReal (realRadical I) :=
  fun n a h i => Ideal.mem_sInf.2 fun {_} hJ => hJ.2 n a (Ideal.mem_sInf.1 h hJ) i

/-- 3.2 The real radical is the least real ideal containing `I`. Proved here; API of the
definition. -/
theorem Ideal.realRadical_le_iff {I J : Ideal A} (hJ : IsReal J) : realRadical I ≤ J ↔ I ≤ J :=
  ⟨fun h => (le_sInf fun K (hK : I ≤ K ∧ Ideal.IsReal K) => hK.1).trans h,
    fun h => sInf_le ⟨h, hJ⟩⟩

/-- 3.2 The real radical is the intersection of the real prime ideals containing `I`
(Bochnak–Coste–Roy, Proposition 4.1.7, p. 85). -/
theorem Ideal.realRadical_eq_sInf (I : Ideal A) :
    realRadical I = sInf {P : _root_.Ideal A | I ≤ P ∧ P.IsPrime ∧ IsReal P} := by
  sorry

end RealIdeal

section Nullstellensatz

variable {R : Type*} [Field R] [IsRealClosed R] {σ : Type*} [Finite σ]

/-- 3.3 The real Nullstellensatz (Bochnak–Coste–Roy, Corollary 4.1.8, p. 86; Prestel–Delzell,
Real Nullstellensatz 4.2.12, p. 90; Marshall, Notes 2.2.2 (vi), p. 26): over a real closed field,
the polynomials vanishing on the zero set of `I` form the real radical of `I`. -/
theorem vanishingIdeal_zeroLocus_eq_realRadical (I : Ideal (MvPolynomial σ R)) :
    vanishingIdeal R (zeroLocus R I) = Ideal.realRadical I := by
  sorry

end Nullstellensatz

/-! ## Layer 4: Hilbert's seventeenth problem -/

section Artin

variable {σ : Type*}

-- Route tool of 4.1: a polynomial that vanishes on a product of infinite sets is zero.
#check @MvPolynomial.funext_set

/-- 4.1 Artin's theorem (Bochnak–Coste–Roy, Theorem 6.1.1, p. 103): over an ordered real closed
field a polynomial is a sum of squares of rational functions exactly when it is nonnegative. The
route uses Tau Ceti's `Subsemiring.IsPreordering.exists_le_isOrdering_mem`
(TauCeti/Algebra/Order/Ring/Ordering/Extension.lean). -/
theorem isSumSq_algebraMap_fractionRing_iff {R : Type*} [Field R] [LinearOrder R]
    [IsStrictOrderedRing R] [IsRealClosed R] (f : MvPolynomial σ R) :
    IsSumSq (algebraMap (MvPolynomial σ R) (FractionRing (MvPolynomial σ R)) f) ↔
      ∀ x : σ → R, 0 ≤ eval x f := by
  sorry

/-- 4.2 Artin's theorem with coefficients in a subfield (Bochnak–Coste–Roy, Theorem 6.1.3,
p. 104; Prestel–Delzell, Theorem 4.2.11, p. 90): if `K` is a subfield of an ordered real closed
field `R` and `f ∈ K[x]` is nonnegative on `Rⁿ`, then `f = ∑ cᵢ rᵢ²` with `cᵢ > 0` in `K` and
`rᵢ ∈ K(x)`. -/
theorem exists_sum_pos_mul_sq_of_nonneg {R : Type*} [Field R] [LinearOrder R]
    [IsStrictOrderedRing R] [IsRealClosed R] (K : Subfield R) {f : MvPolynomial σ K}
    (hf : ∀ x : σ → R, 0 ≤ eval₂ K.subtype x f) :
    ∃ (n : ℕ) (c : Fin n → K) (r : Fin n → FractionRing (MvPolynomial σ K)), (∀ i, 0 < c i) ∧
      algebraMap (MvPolynomial σ K) (FractionRing (MvPolynomial σ K)) f =
        ∑ i, algebraMap (MvPolynomial σ K) (FractionRing (MvPolynomial σ K)) (C (c i)) *
          r i ^ 2 := by
  sorry

-- Route tools of 4.3: the embedding of an Archimedean ordered field in `ℝ`, and Lagrange's
-- theorem for the corollary over `ℚ`.
#check @ConditionallyCompleteLinearOrderedField.inducedOrderRingHom
#check @Nat.sum_four_squares

/-- 4.3 The Archimedean form (Bochnak–Coste–Roy, Corollary 6.1.6, p. 104, for subfields of `ℝ`):
over an Archimedean ordered field `K` it suffices that `f` be nonnegative on `Kⁿ`. -/
theorem exists_sum_pos_mul_sq_of_nonneg_of_archimedean {K : Type*} [Field K] [LinearOrder K]
    [IsStrictOrderedRing K] [Archimedean K] {f : MvPolynomial σ K}
    (hf : ∀ x : σ → K, 0 ≤ eval x f) :
    ∃ (n : ℕ) (c : Fin n → K) (r : Fin n → FractionRing (MvPolynomial σ K)), (∀ i, 0 < c i) ∧
      algebraMap (MvPolynomial σ K) (FractionRing (MvPolynomial σ K)) f =
        ∑ i, algebraMap (MvPolynomial σ K) (FractionRing (MvPolynomial σ K)) (C (c i)) *
          r i ^ 2 := by
  sorry

end Artin

/-! ## Layer 5: Pfister's bound and the Pythagoras number -/

section Pythagoras

/-- 5.1 The Pythagoras number: the least `n` such that every sum of squares is a sum of `n`
squares, and `⊤` if there is none (Bochnak–Coste–Roy, Definition 6.4.1, p. 114). -/
def pythagorasNumber (F : Type*) [CommRing F] : ℕ∞ :=
  ⨅ (n : ℕ) (_ : ∀ x : F, IsSumSq x → ∃ v : Fin n → F, x = ∑ i, v i ^ 2), (n : ℕ∞)

/-- 5.1 `p(F) ≤ n` exactly when every sum of squares is a sum of `n` squares. -/
theorem pythagorasNumber_le_iff {F : Type*} [CommRing F] {n : ℕ} :
    pythagorasNumber F ≤ n ↔ ∀ x : F, IsSumSq x → ∃ v : Fin n → F, x = ∑ i, v i ^ 2 := by
  sorry

variable {R : Type*} [Field R] [IsRealClosed R] {F : Type*} [Field F] [Algebra R F] {n : ℕ}

/-- 5.2 Pfister's theorem on Pfister forms (Bochnak–Coste–Roy, Theorem 6.4.17, p. 120; Prasolov,
Theorem 7.3.4, p. 275): over a field of transcendence degree at most `n` (Mathlib's
`Algebra.trdeg`) over a real closed field, every `n`-fold Pfister form represents every sum of
squares. -/
theorem exists_sum_pfisterForm_mul_sq_eq_of_isSumSq (hF : Algebra.trdeg R F ≤ n)
    (a : Fin n → Fˣ) {b : F} (hb : IsSumSq b) :
    ∃ v : Fin (2 ^ n) → F, ∑ i, (TauCeti.pfisterForm a i : F) * v i ^ 2 = b := by
  sorry

/-- 5.2 The weights of the Pfister form `⟨⟨-1, …, -1⟩⟩` are all `1`: it is the sum of `2ⁿ`
squares. Proved here. -/
theorem pfisterForm_neg_one {F : Type*} [Field F] :
    ∀ (n : ℕ) (i : Fin (2 ^ n)), TauCeti.pfisterForm (fun _ : Fin n => (-1 : Fˣ)) i = 1
  | 0, _ => rfl
  | n + 1, i => by
    change TauCeti.pfisterForm (fun _ : Fin n => (-1 : Fˣ)) _ * ![1, -(-1 : Fˣ)] _ = 1
    rw [pfisterForm_neg_one n, one_mul, neg_neg]
    exact (by intro j; fin_cases j <;> rfl : ∀ j : Fin 2, (![1, 1] : Fin 2 → Fˣ) j = 1) _

/-- 5.2 Pfister's bound: every sum of squares is a sum of `2ⁿ` squares (Bochnak–Coste–Roy,
Theorem 6.4.17, p. 120, with `a₁ = ⋯ = aₙ = -1` in the sign convention of
`TauCeti.pfisterForm`). Proved here from `exists_sum_pfisterForm_mul_sq_eq_of_isSumSq`. -/
theorem exists_eq_sum_sq_of_isSumSq_of_trdeg_le (hF : Algebra.trdeg R F ≤ n) {b : F}
    (hb : IsSumSq b) : ∃ v : Fin (2 ^ n) → F, b = ∑ i, v i ^ 2 := by
  obtain ⟨v, hv⟩ := exists_sum_pfisterForm_mul_sq_eq_of_isSumSq hF (fun _ => -1) hb
  exact ⟨v, by simpa [pfisterForm_neg_one] using hv.symm⟩

/-- 5.3 Cassels' lemma (Bochnak–Coste–Roy, Proposition 6.4.7, pp. 116–117, for the form
`⟨1, …, 1⟩`): in characteristic not `2`, `X² + a` is a sum of `m + 1` squares in `F(X)` exactly
when `a` or `-1` is a sum of `m` squares in `F`. -/
theorem exists_X_sq_add_C_eq_sum_sq_iff {F : Type*} [Field F] (hF : (2 : F) ≠ 0) (a : F)
    (m : ℕ) :
    (∃ v : Fin (m + 1) → FractionRing (Polynomial F),
        algebraMap (Polynomial F) (FractionRing (Polynomial F))
          (Polynomial.X ^ 2 + Polynomial.C a) = ∑ i, v i ^ 2) ↔
      (∃ w : Fin m → F, a = ∑ i, w i ^ 2) ∨ ∃ w : Fin m → F, -1 = ∑ i, w i ^ 2 := by
  sorry

/-- 5.3 The Cassels–Pfister lower bound (Bochnak–Coste–Roy, Corollary 6.4.8 (i), p. 117;
Prasolov, Theorem 7.1.6, p. 251): over a real field `F`, `1 + x₁² + ⋯ + xₙ²` is not a sum of `n`
squares in `F(x₁, …, xₙ)`. -/
theorem not_exists_one_add_sum_sq_eq_sum_sq (F : Type*) [Field F] [IsSemireal F] (n : ℕ) :
    ¬ ∃ v : Fin n → FractionRing (MvPolynomial (Fin n) F),
      algebraMap (MvPolynomial (Fin n) F) (FractionRing (MvPolynomial (Fin n) F))
          (1 + ∑ i, X i ^ 2) = ∑ i, v i ^ 2 := by
  sorry

/-- 5.3 `p(F) + n ≤ p(F(x₁, …, xₙ))` for a real field `F` (Bochnak–Coste–Roy, Corollary 6.4.8
(ii), p. 117). -/
theorem pythagorasNumber_add_le (F : Type*) [Field F] [IsSemireal F] (n : ℕ) :
    pythagorasNumber F + n ≤ pythagorasNumber (FractionRing (MvPolynomial (Fin n) F)) := by
  sorry

end Pythagoras

/-! ## Layer 6: Schmüdgen's Positivstellensatz -/

section Schmuedgen

variable {σ ι : Type*} [Finite σ] [Finite ι]

/-- 6.1 Wörmann's theorem (Marshall, Theorem 6.1.1, p. 87): the cone `T(g)` of `ℝ[x]` is
Archimedean exactly when `K(g) = {x | g i x ≥ 0}` is compact. -/
theorem isArchimedeanCone_preorderingClosure_iff (g : ι → MvPolynomial σ ℝ) :
    IsArchimedeanCone (preorderingClosure g : Set (MvPolynomial σ ℝ)) ↔
      IsCompact {x : σ → ℝ | ∀ i, 0 ≤ eval x (g i)} := by
  sorry

/-- 6.2 Schmüdgen's Positivstellensatz (Marshall, Corollary 6.1.2, p. 88): if `K(g)` is compact,
every polynomial positive on `K(g)` lies in `T(g)`. -/
theorem mem_preorderingClosure_of_isCompact (g : ι → MvPolynomial σ ℝ)
    (hK : IsCompact {x : σ → ℝ | ∀ i, 0 ≤ eval x (g i)}) {f : MvPolynomial σ ℝ}
    (hf : ∀ x : σ → ℝ, (∀ i, 0 ≤ eval x (g i)) → 0 < eval x f) :
    f ∈ preorderingClosure g := by
  sorry

end Schmuedgen

/-! ## Layer 7: Ternary quartics -/

section Quartic

variable {R : Type*} [Field R] [LinearOrder R] [IsStrictOrderedRing R] [IsRealClosed R]

/-- 7.1 The univariate core of the three-squares construction, after the paper of Pfister and
Scheiderer, *An elementary proof of Hilbert's theorem on ternary quartics*; the route is written
in the README. If `deg p₂ ≤ 2`, `p₂ ≥ 0`, `p₄ ≥ 0` and `p₃² ≤ 4 p₂ p₄` pointwise, then
`p₂ z² + p₃ z + p₄ = ξ² + (h₁ + l₁ z)² + (h₂ + l₂ z)²` for polynomials `l₁, l₂, h₁, h₂, ξ`. -/
theorem Polynomial.exists_quartic_decomposition {p₂ p₃ p₄ : Polynomial R}
    (hdeg : p₂.natDegree ≤ 2) (h₂ : ∀ t, 0 ≤ p₂.eval t) (h₄ : ∀ t, 0 ≤ p₄.eval t)
    (hD : ∀ t, p₃.eval t ^ 2 ≤ 4 * p₂.eval t * p₄.eval t) :
    ∃ l₁ l₂ h₁ h₂ ξ : Polynomial R, l₁ ^ 2 + l₂ ^ 2 = p₂ ∧ 2 * (h₁ * l₁ + h₂ * l₂) = p₃ ∧
      ξ ^ 2 + h₁ ^ 2 + h₂ ^ 2 = p₄ := by
  sorry

/-- 7.2 A nonnegative ternary quartic form with a nontrivial zero is a sum of three squares of
quadratic forms; the route, through 7.1, is written in the README. -/
theorem exists_eq_sum_three_sq_of_eval_eq_zero {f : MvPolynomial (Fin 3) R}
    (hf : f.IsHomogeneous 4) (hnn : ∀ x : Fin 3 → R, 0 ≤ eval x f) {v : Fin 3 → R} (hv : v ≠ 0)
    (h0 : eval v f = 0) :
    ∃ q : Fin 3 → MvPolynomial (Fin 3) R, (∀ i, (q i).IsHomogeneous 2) ∧ f = ∑ i, q i ^ 2 := by
  sorry

end Quartic

section QuadricNet

/-- 7.3 The linear step of Hilbert's argument (Prasolov, proof of Lemma 7.1.10, pp. 256–258): if
three ternary quadratic forms over `k` have no common nonzero zero over an algebraically closed
extension `K`, every ternary quartic form over `k` is `∑ qᵢ pᵢ` with quadratic forms `pᵢ`. -/
theorem exists_sum_mul_eq_of_isHomogeneous {k K : Type*} [Field k] [Field K] [IsAlgClosed K]
    [Algebra k K] {q : Fin 3 → MvPolynomial (Fin 3) k} (hq : ∀ i, (q i).IsHomogeneous 2)
    (h0 : ∀ z : Fin 3 → K, (∀ i, aeval z (q i) = 0) → z = 0) {f : MvPolynomial (Fin 3) k}
    (hf : f.IsHomogeneous 4) :
    ∃ p : Fin 3 → MvPolynomial (Fin 3) k, (∀ i, (p i).IsHomogeneous 2) ∧ f = ∑ i, q i * p i := by
  sorry

end QuadricNet

section HilbertTernary

variable {R : Type*} [Field R] [LinearOrder R] [IsStrictOrderedRing R] [IsRealClosed R]

-- Route tools of 7.4: openness of a map at a point with surjective strict derivative, the
-- Hausdorff dimension of a differentiable image, and density of complements of small sets.
#check @HasStrictFDerivAt.map_nhds_eq_of_surj
#check @Differentiable.dimH_range_le
#check @dense_compl_of_dimH_lt_finrank

/-- 7.4 Hilbert's theorem on ternary quartics (Prasolov, Theorem 7.1.8, p. 253, over `ℝ`;
Bochnak–Coste–Roy, Proposition 6.3.4, p. 112, for sums of squares): over an ordered real closed
field every nonnegative ternary quartic form is a sum of three squares of quadratic forms. -/
theorem exists_eq_sum_three_sq_of_isHomogeneous {f : MvPolynomial (Fin 3) R}
    (hf : f.IsHomogeneous 4) (hnn : ∀ x : Fin 3 → R, 0 ≤ eval x f) :
    ∃ q : Fin 3 → MvPolynomial (Fin 3) R, (∀ i, (q i).IsHomogeneous 2) ∧ f = ∑ i, q i ^ 2 := by
  sorry

end HilbertTernary

/-! ## Layer 8: Nonnegative polynomials over a real closed field -/

section Transfer

variable {R : Type*} [Field R] [LinearOrder R] [IsStrictOrderedRing R] [IsRealClosed R]

/-- 8.1 Hilbert's 1888 theorem over an ordered real closed field (Bochnak–Coste–Roy, Theorem
6.3.7, p. 114): for even `d ≥ 2`, every nonnegative form of degree `d` in `n` variables is a sum
of squares exactly when `n ≤ 2`, `d = 2` or `(n, d) = (3, 4)`. -/
theorem forall_isSumSq_of_nonneg_iff {n d : ℕ} (hd : 2 ≤ d) (he : Even d) :
    (∀ f : MvPolynomial (Fin n) R, f.IsHomogeneous d → (∀ x : Fin n → R, 0 ≤ eval x f) →
        IsSumSq f) ↔
      n ≤ 2 ∨ d = 2 ∨ (n = 3 ∧ d = 4) := by
  sorry

/-- 8.2 One variable over an ordered real closed field: a polynomial is nonnegative exactly when
it is a sum of two squares (Prasolov, §7.1.1, p. 243, over `ℝ`; Bochnak–Coste–Roy, Example 6.4.2,
p. 114). The route uses Tau Ceti's `Polynomial.natDegree_le_two_of_irreducible`
(TauCeti/FieldTheory/RealClosure/AlgebraicClosed.lean). -/
theorem Polynomial.forall_nonneg_iff_exists_eq_sq_add_sq (f : Polynomial R) :
    (∀ a : R, 0 ≤ f.eval a) ↔ ∃ g h : Polynomial R, f = g ^ 2 + h ^ 2 := by
  sorry

/-- 8.2 One variable: a polynomial is nonnegative exactly when it is zero, or its leading
coefficient is positive and every root has even multiplicity. The route uses Tau Ceti's
`Polynomial.sign_eval_eq_neg_sign_eval_iff_odd_rootMultiplicity`
(TauCeti/Algebra/Polynomial/RealClosed/Sign.lean). -/
theorem Polynomial.forall_nonneg_iff_even_rootMultiplicity (f : Polynomial R) :
    (∀ a : R, 0 ≤ f.eval a) ↔
      f = 0 ∨ (0 < f.leadingCoeff ∧ ∀ a : R, Even (f.rootMultiplicity a)) := by
  sorry

/-- 8.3 Pólya's theorem over an Archimedean real closed field: if a form `f` of degree `d` is
positive on the standard simplex, then for some `N` every monomial of degree `N + d` has a
positive coefficient in `(x₁ + ⋯ + xₙ)ᴺ f`. Over `ℝ` this follows from the theorem with the bound
of Powers and Reznick, NonnegativePolynomialsAndSumsOfSquares §4.1. -/
theorem coeff_pos_of_forall_pos [Archimedean R] {n d : ℕ} {f : MvPolynomial (Fin n) R}
    (hf : f.IsHomogeneous d)
    (hpos : ∀ x : Fin n → R, (∀ i, 0 ≤ x i) → ∑ i, x i = 1 → 0 < eval x f) :
    ∃ N : ℕ, ∀ β : Fin n →₀ ℕ, β.degree = N + d → 0 < ((∑ i, X i) ^ N * f).coeff β := by
  sorry

end Transfer

end TauCetiRoadmap.PositivstellensatzAndHilbertSeventeenth
