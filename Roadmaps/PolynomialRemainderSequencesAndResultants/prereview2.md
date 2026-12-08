# Second pre-review: PolynomialRemainderSequencesAndResultants

**Verdict: CHANGES NEEDED** (one P2 finding on ownership; no statement found false)

## Summary

Reviewed at the head of the draft directory (README.md 1002 lines, Suggested.lean 627 lines,
body.md, metadata.toml), against Mathlib `1b1ccf4`, Tau Ceti `2fd255d`, roadmaps `upstream/main`
at `77d86a980` and the 405 open pull requests. `Suggested.lean` compiles with 41 `sorry` warnings
and nothing else. No Lean-named statement failed a hand check at degenerate cases or a numerical
test (counts under "What was checked"). Every fix claimed in the response of `prereview.md`
(F01–F09, C01–C13, N01–N02, the Layer 1 redesign) is in the head. The one finding is a roadmap on
main that states the equal-degree field case of 7.1 and is named nowhere.

## Findings

**F01 (P2) — 7.1 overlaps ArithmeticDynamics 0.12 and 0.15 on main, and neither the README nor
body.md names that roadmap.**
Evidence. `TauCetiRoadmap/ArithmeticDynamics/README.md` on main: 0.4 (line 171) states
`Res_{m,n}(homogenize f m, homogenize g n) = resultant f g m n`; 0.12 (line 337), "The resultant
vanishes exactly at a common zero": for a field `K`, `d ≥ 1` and binary forms of degree `d`,
`Res_{d,d}(F₀, F₁) = 0` if and only if the forms have a common zero in `ℙ¹(K̄)`, the common zero at
infinity being the vanishing of both leading coefficients; 0.15 (line 379), the resultant as a
Nullstellensatz certificate, by `Polynomial.exists_mul_add_mul_eq_C_resultant`. Through 0.4, 0.12
is `map_resultant_eq_zero_iff` (README:685–689) for `A = K` a field, `φ` the embedding into `K̄`
and equal formal degrees; 0.15 is the membership statement of the prose corollary
(README:691–695). `grep -n ArithmeticDynamics README.md body.md` returns nothing, and body.md:33
says "No roadmap on main or open PR states ... the specialization criterion for resultants".
Smallest fix. In "Scope and ownership" add ArithmeticDynamics 0.4, 0.12 and 0.15 with a link
reference, as not owned, and say what 7.1 adds: a commutative-ring source with an arbitrary
`φ : A →+* K`, unequal degrees, the affine form with natural degrees, and the two-variable
elimination corollaries. Correct the Ownership sentence of body.md accordingly. Whether 7.1 should
instead be stated as a consequence of 0.12 is a question for the owner (Q1).

## Small corrections (non-blocking)

**C01.** README:18–19 (Summary): "`sᵢ` has the degree `deg g − deg rᵢ₋₁`" and "`tᵢ` has the
degree `deg f − deg rᵢ₋₁`" carry no index range. `s₁ = 0` has degree `⊥`, and `t₀ = 0`. The Lean
statements have `2 ≤ i ≤ ℓ + 1` and `1 ≤ i ≤ ℓ + 1` (README:293–294). Add the ranges to the
Summary.

**C02.** README:542–543: "(Lang, p. 195; Prasolov, Theorem 4.3.2, p. 155; both for nonconstant
`f` and `g`)". Lang's statement on p. 195 has the hypothesis `f³ − g² ≠ 0`, not coprimality or
nonconstancy; Prasolov's has relatively prime polynomials of nonzero degree. Say which hypotheses
each source has, or cite Lang for the inequality and Prasolov for the form stated.

**C03.** README:771–772: the Check at `a = 0` is restricted to "`2 ≤ n ≤ 8`". The reduction of
Swan's formula at `a = 0` to `Polynomial.discr_X_pow_sub_C` at `−b` holds for all `0 < k < n`
(checked symbolically for `n ≤ 9`, every `k`); the restriction reads as a limit of the formula.
Drop it or say it is the range computed.

**C04.** README:849 names "the quintic `X⁵ + aX + b`" in prose only. The pinned Tau Ceti has
`TauCeti.discr_X_pow_five_add_C_mul_X_add_C` and `TauCeti.discr_depressedQuartic`
(`TauCeti/RingTheory/Polynomial/Resultant/Discriminant.lean:1033, 1052`), the cases
`(n, k) = (5, 1)` and `(4, 1)` of 7.3. Swan gives `256a⁵ + 3125b⁴` for the first, in agreement.
Add both as Checks of 7.3 and to the Tau Ceti contract with a `#check`, or say in Scope that they
are the pinned special cases.

**C05.** body.md:37 gives Tau Ceti main as `92cc747` (2026-12-07). The local `origin/main` is
`f98bd9c` of the same day, later. It contains
`TauCeti/RingTheory/Polynomial/Resultant/BinaryForm.lean`, not at the pin, with
`binaryResultant`, its agreement with `Polynomial.resultant` on homogenisations, and
`MvPolynomial.IsHomogeneous.eq_zero_of_eval_eq_zero_of_binaryResultant_ne_zero`: the direction
"common zero implies resultant zero" of ArithmeticDynamics 0.12 and so of 7.1. Name it in "Related
Tau Ceti work after the pin" and restate the commit searched.

**C06.** body.md:29: "none of the 41 closes by `rfl`, `simp`, `decide`, `omega`, `ring` or
`exact?`". With a separate budget of 200000 heartbeats per tactic, `rfl`, `simp`, `simp_all`,
`decide`, `omega`, `ring` and `aesop` close none of the 41; `exact?` closes none but runs out of
heartbeats on 18, so for those the claim is "not found within the default budget". Say so.

## Format notes (non-blocking)

**N01.** References: each entry gives the edition; add one sentence that page numbers are those
of the printings listed (Basu–Pollack–Roy 2nd ed. 2006, not the authors' later online version,
whose numbering differs; von zur Gathen–Gerhard 3rd ed. 2013).

**N02.** Five of the 25 supporting targets have proofs of three to six lines from the
definitions (the cofactor determinant `sᵢ tᵢ₊₁ − tᵢ sᵢ₊₁ = (−1)ⁱ` by induction and
`linear_combination`; `sᵢ f + tᵢ g = rᵢ` by `Nat.twoStepInduction`; monicity of
`squarefreeFactor`; the strict degree drop of consecutive nonzero remainders; `d ∣ pseudoRem f g`
from `C_leadingCoeff_pow_mul_eq`). They are not one-tactic and may stay as targets; proving them
in `Suggested.lean` as API, next to the five already proved, would lower the `sorry` count to 36
at no cost.

**N03.** The pinned `TauCeti/RingTheory/Polynomial/SquarefreeBasis.lean` (`IsSquarefreeBasis`,
from RealAlgebraicGeometry) is a different object from the squarefree decomposition of Layer 4;
one clause in Scope saying so would pre-empt the question.

## Questions for the author

**Q1.** Should 7.1 keep its own affine statement over a commutative ring, with ArithmeticDynamics
0.12 named as the equal-degree field case, or cite 0.12 and own only the extension? The first
seems right, since 0.12 is stated for binary forms and has no ring homomorphism, but it is the
owner's decision.

**Q2.** 5.1 already names Mathlib's `Polynomial.abc` in its Needs line and route (README:509,
524), so what `mason_stothers` adds is the count "`natDegree` of the radical equals the number of
distinct roots in an algebraically closed extension" (Mathlib has only
`Polynomial.natDegree_radical_le`). Should that count be the Lean-named target, with
Mason–Stothers in `n₀` a derived corollary?

## Source issues

- Mignotte–Ştefănescu, (36), p. 51, prints the sign of the binomial resultant as `(−1)^s`. By
  Sylvester determinants for `1 ≤ r, s ≤ 7` this is right exactly when `r` or `s` is even; the
  README's `(−1)^{(r+1)s}` is right in all 49 cases, and the README already records the
  discrepancy.
- Not a source issue but a tool one: `sympy.resultant` (1.14) returns the wrong sign when
  `deg f < deg g` are both odd (`resultant(x − 2, x³ − 5)` gives `−3`; the Sylvester determinant
  and `∏ g(root)` give `3`). Anyone recomputing 7.2 should use the Sylvester determinant.

## What was checked

- Compilation of `Suggested.lean` at the pins: 41 `sorry` warnings, no other message. Elaborated
  forms of eleven statements with `pp.numericTypes` (casts and `ℕ` subtraction as intended).
  `#print axioms` on the definitions and proved statements: no `sorryAx` in any definition;
  `IsXgcdLength.xgcdRemainder_eq` depends on `sorryAx` through a target it uses, which is
  expected.
- One-tactic probes on all 41 `sorry`s with a per-tactic budget: none closes (C06 for `exact?`).
- Numerics, all with 0 failures: pseudo-division, 20000 cases over `ℤ`, `ℤ/4`, `ℤ/6`, `ℤ/9`,
  `ℤ/5` including `g = 0` and base change; Euclidean sequences, 6000 cases over `ℚ` and
  `GF(2, 3, 7)` including indices past the length, cofactor degrees, the quotient sum and
  `sturmSeq`; squarefree decomposition and Yun, 3500 cases over `ℚ` and `GF(5, 7, 11, 13)`;
  Mason–Stothers, 17280 cases over `GF(2, 3, 5)` with 1128 equalities; Davenport, exhaustive over
  `GF(5)` for `deg f ≤ 2`, `deg g ≤ 3` (62480 coprime pairs), about 52000 random cases over
  `GF(5, 7, 11, 13)` with `3 deg f = 2 deg g`, and `p`-th power inputs; Bézout rank, signature
  against the Cauchy index, both Euclidean steps and the determinant at formal degrees, 400
  cases; specialization with `A = ℤ` and reduction mod `p`, 16641 cases; binomial resultant for
  `1 ≤ r, s ≤ 7`; Swan for `n ≤ 9`, every `k`. All numbers in the README Checks recomputed.
- No junk value is asserted: degree statements are in `degree` or guarded by nonzero hypotheses,
  the interpolation targets carry `Set.InjOn`, and indices past the length are covered by the
  recurrences as stated.
- Every Summary headline has a Lean statement or is marked as a prose corollary; every Lean-like
  code span of the README occurs in `Suggested.lean`; the 49 `#check`s are all named in the
  README. `bezout` is a verbatim copy of HypergeometricMotives 3.8 on main.
- Locators read in the sources (printed pages): von zur Gathen–Gerhard Algorithm 3.6, Lemmas 3.8
  and 3.10, pp. 48–52, Exercise 5.11, Algorithms 14.19 and 14.21, Theorems 14.20 and 14.23,
  Lemma 14.22; Basu–Pollack–Roy Notation 9.3 to Proposition 9.10, pp. 326–329; Prasolov
  pp. 26, 154–156; Lang pp. 194–195; Mignotte–Ştefănescu p. 51; Bourbaki A.IV.10; Mishra p. 168;
  Winkler pp. 40–41; Cox–Little–O'Shea pp. 164, 167, 168. Not re-read: Prasolov p. 135 and the
  text of Cox–Little–O'Shea Corollary 7.
- Ownership: content search of all 952 READMEs on main (only ArithmeticDynamics is a neighbour
  not named); titles of all open pull requests and the READMEs of #4688, #4683, #4337, #4334,
  #4385, #4359, #3528, #3498, #3365, #3353, #3349, #3347, #3198 and #986 (no overlap; #4337 uses
  Mathlib's `Polynomial.resultant_eq_zero_iff` only); pinned Tau Ceti and `origin/main` by
  content; Mathlib at the pin. All link targets of the README exist on main.
- Format: lines at most 100 characters, no broken code span, no status wording, PR numbers or
  notes references in the README; `metadata.toml` has `topic` only.

## Response to pre-review 2

Every item was verified before it was answered. `Suggested.lean` compiles at the pins with 41
`sorry` warnings and nothing else.

- **F01: fixed.** Verified on main (`77d86a980`): ArithmeticDynamics 0.4, 0.12 and 0.15 are as
  the review says. One correction to the review: 0.12 is at formal degrees `d, d`, and the
  former 7.1 was at the actual degrees, so 0.12 was not literally its case `A = K`. 7.1 is
  restated at formal degrees: `f.natDegree ≤ m`, `g.natDegree ≤ n`, `0 < m ∨ 0 < n`, and
  `φ (resultant f g m n) = 0 ↔ (φ (f.coeff m) = 0 ∧ φ (g.coeff n) = 0) ∨ ∃ a, …`. The former
  statement is its case `m = deg f`, `n = deg g` (by `le_rfl`, compiled in a scratch file), and
  0.12 is its case `A` a field, `φ` the embedding into an algebraic closure, `m = n = d ≥ 1`
  (also compiled). 7.1 names that case as owned by ArithmeticDynamics and not a separate target;
  Scope names 0.4, 0.12 and 0.15 as not owned and says what 7.1 adds; body.md's Ownership and
  supplier list follow. Tested with Sylvester determinants: 1445 cases over `ℚ` at formal
  degrees up to `3` including zero polynomials and constants, and 1800 specializations
  `ℤ[a] → ℚ`, no mismatch. Checks added: formal degrees above the actual ones
  (`Res_{2,2}(X, X + 1) = 0`), `Res_{2,2}(X, X² + 1) = 1`, and a negative control for the
  hypothesis `deg f ≤ m`. The one-tactic probe does not close the new statement.
- **C01: fixed.** The index ranges `2 ≤ i ≤ ℓ + 1` and `1 ≤ i ≤ ℓ + 1` are in the Summary.
- **C02: fixed.** Read again: Prasolov, Theorem 4.3.2, p. 155, has relatively prime polynomials
  of nonzero degree; Lang, p. 195, has nonconstant `f, g` with `f³ − g² ≠ 0`. 5.2 says so.
- **C03: fixed.** The Check at `a = 0` is stated for every `0 < k < n`, with the reason
  (`S^d = nⁿ b^{n−k}`).
- **C04: fixed.** `TauCeti.discr_X_pow_five_add_C_mul_X_add_C` and
  `TauCeti.discr_depressedQuartic` (checked at the pin in a scratch file) are Checks of 7.2
  (`(n, k) = (5, 1)` and `(4, 1)`), in the Tau Ceti contract, in Scope and in the docstring of
  Swan's formula; their module is not imported, so they have no `#check`.
- **C05: fixed.** body.md gives `f98bd9c` and names `BinaryForm.lean` with what it proves.
- **C06: fixed.** body.md states the probe result with the `exact?` budget.
- **N01: fixed.** One sentence in References.
- **N02: not applied.** The five statements are not one-tactic, so they are targets by the
  standing rule; proving them changes no statement. Left for the owner.
- **N03: fixed.** One bullet in Scope.
- **Q1, Q2: for the owner.** 7.1 keeps its own statement (Q1); `mason_stothers` is unchanged
  (Q2).
- **Source issues.** The sign `(−1)ˢ` is printed in Prasolov, Example 1.3.10, p. 26, not in
  Mignotte–Ştefănescu; the README cites Prasolov. Every resultant in the Checks of 7.1 and 7.2
  was recomputed as the determinant of Mathlib's Sylvester matrix, not with `sympy.resultant`.
