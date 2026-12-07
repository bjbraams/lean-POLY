# Working notes: RealRootCountingAndIsolation

These notes are not part of the roadmap.

## GAPS entry → README target

- 7.1 (real closed fields): 1.1 `HasPolynomialIntermediateValue`,
  `isRealClosed_iff_hasPolynomialIntermediateValue` ((iii) ⇒ (i), with the converse from Tau
  Ceti); 1.2 `isRealClosed_iff_isSemireal_and_maximal` ((iv)). Uniqueness of the ordering as
  prose (Mathlib). Uniqueness of real closures up to unique isomorphism is
  QuadraticFormInvariantsPartII §6.0 on main: consumed, named in Scope, not restated.
- 7.3 (Descartes): 2.1 list parity; 2.2 reflection bound with `natTrailingDegree` and equality
  for split `f` over an ordered domain (GAPS: real closed, real-rooted); 2.3 parity criterion and
  `exists_signVariations_eq_countP_pos_add_two_mul`. `Var ∈ {0, 1}` cases as prose.
- 7.4 (Budan–Fourier): 3.1 `fourierSequence` with API; 3.2 Lemma 2.36; 3.3 parity forms over a
  real closed field on `(a, b]`, `(a, +∞)`, `(−∞, b]`; 3.4 inequalities and the exact case over
  every ordered field (exact case: COVERAGE general form). Whole line and `{0, 1}` cases as prose.
- 7.7 (Hermite): 4.1 `hermiteMatrix` (trace definition), entries as power sums; 4.2 rank under
  `ringChar K = 0 ∨ deg f < ringChar K` over every field; 4.3 inertia + signature = TaQ, PSD, PD
  over a real closed field; 4.4 owned `hornerMatrix` and the congruence with the Bezoutian.
  Sylvester–Hermite (`g = 1`) as prose. ZeroDimensionalIdeals §3.1–3.2 (multivariate, over ℝ)
  named in Scope.
- 7.8 (interval, three circles, termination): 5.1–5.2 `mobiusTransform`,
  `intervalSignVariations`, `bernsteinBasis`, the Bernstein equality, roots of the transform,
  change of field; interval Descartes with parity as prose; 6.1 normal polynomials and sector
  (BPR §2.2); 6.2 both parts of the three-circles theorem; 6.3 short intervals; 6.4 termination
  over an archimedean ordered field.
- 7.9 (Vincent): 7.1 convergents and determinant; 7.2 `vincent` and the isolation corollary.

All six entries are covered; nothing assigned is left out.

## Decisions

- **Hermite's route.** Owned here by the direct route (BPR proof of Theorem 4.57: linear forms,
  Vandermonde, Sylvester's law of inertia), not through the sibling draft on remainder sequences
  and resultants, which is unfiled and owns the Bézoutian rank and the signature = Cauchy index
  theorem. The link to the Bezoutian is the owned congruence 4.4 (BPR Prop. 9.20, Rem. 9.21),
  whose Hankel form the sibling lists as beyond its scope. With the sibling's signature theorem
  and 4.4, Hermite's signature would be a corollary (BPR Cor. 9.8); this is an ownership
  question for the owner.
- **Trace route without the post-pin lemma.** POLY uses Tau Ceti's
  `Matrix.trace_aeval_eq_sum_roots_charpoly_of_splits`, which is after the pin (added
  2026-11-05). The route of 4.1 uses Mathlib's base change, CRT and nilpotent trace instead.
- **Rank hypothesis.** `ringChar K = 0 ∨ deg f < ringChar K` (multiplicities nonzero in `K`);
  POLY's `rank_hermiteMatrix` has the same hypothesis. Controls: `x²` over `𝔽₂` and `x³` over
  `𝔽₃` give `Her = 0`.
- **Three circles.** BPR Theorem 10.44 states the second part without `f(a) f(b) ≠ 0`; it is
  false for `x − 1` on `[0, 1]`. Kept the hypothesis (as GAPS does). The short-interval statement
  6.3 needs no endpoint condition (checked with 168 endpoint-root configurations), so it is
  more general than GAPS 7.8.
- **Termination.** Stated as a uniform subdivision of any `[a, b]`, archimedean ordered field;
  the start from Cauchy's interval is prose.
- **Locators corrected against POLY.** POLY cites BPR "Algorithm 10.5, p. 379" for termination:
  it is Algorithm 10.4 with its correctness, pp. 373–374. POLY cites Prop. 10.27 for the interval
  bound: the bound is Prop. 10.32, p. 362 (10.27 is the basis change). McNamee Thm 3.3.3 (p. 56)
  omits squarefreeness in Vincent's theorem; the control `(x² − x − 1)²` shows it is needed.
- **`IsNormal`.** BPR's definition (log-concave consecutive triples, no internal zero); POLY's
  variant uses `aᵢ aⱼ₊₁ ≤ aᵢ₊₁ aⱼ` for all `i ≤ j`.
- **Universe.** 1.2 quantifies over extensions in the universe of `R`.
- **No open PR consumed.** 383 open PRs surveyed (titles and READMEs); none states Descartes'
  parity, Budan–Fourier, Hermite's form, three circles, Vincent or Tarski queries.

## Numerical checks

Exact arithmetic with sympy, `python3 -I`; outputs kept next to the scripts.

- `notes/checks_descartes_budan.py` → `.out`: IVT over `ℚ`/`ℝ`; list parity (3000 lists);
  reflection bound (800); Descartes parity, criterion and `Var = 1` (500); split equality (300);
  Budan–Fourier finite (400), half-lines (600), `±∞` values (300), Lemma 2.36 (300), BPR
  Ex. 2.37; controls over `ℚ`.
- `notes/checks_hermite.py` → `.out`: entries, rank, inertia, signature = TaQ (120); PSD/PD
  (80); characteristic `2`, `3` controls; Bézout formula convention; Bezout–Horner congruence
  (60) and its negative control.
- `notes/checks_isolation.py` → `.out`: BPR Ex. 10.33; Bernstein equality (200); transform roots
  and interval parity (200); normal polynomials and Prop. 2.44 (300); three circles (197 + 26);
  endpoint and squarefree controls; separated intervals (280 + 168 with endpoint roots);
  bisection depth; convergents and determinant; Vincent examples and the double-root control.
- `notes/check_form.py`: line lengths, backticks, tables, Lean-like README spans present in
  `Suggested.lean`; the link targets were checked on main.
- Compilation: 38 `sorry` warnings (42 theorems, 4 proved), no errors; `pp.numericTypes` copy in
  the work directory
  (`SuggestedNumeric.lean`, `numeric.log`).

## Revision after the pre-review

- `notes/fix_checks.py`, `notes/fix_checks2.py` → `.out`: the concrete instances now in the README
  Checks; the rank formula over `𝔽_p` (exhaustive in small degree, with the failures for
  `deg f ≥ p`); `a = b` and `a > b` cases; continued fractions in Mathlib's indexing
  (`nums 0 = h`, `dens 0 = 1`), non-integer partial denominators, terminated fractions and the
  divergent negative control.
- Lean scratch (probe, `pp.numericTypes` copy, name check) in the work directory `fix/`.

## Sync with POLY (commit 41d413c)

- Compared every Lean-named statement with the current `POLY/RealRoots/` declaration. The draft
  already had the `a ≤ b`, no-order, `f = 0`, `T = 0`, characteristic and `SimpContFract`
  forms. One statement changed: `intervalSignVariations_map`, from ordered fields to linearly
  ordered commutative rings (POLY's generality), with a route sentence and two Checks in 5.2
  (`ℤ → ℚ`; the conjugation of `ℚ(√2)` as negative control, computed by hand).
- Draft beyond POLY (kept): 2.1 list parity and the 2.3 parity criterion (not in POLY);
  `signVariationsAtBot_fourierSequence` as an equality (POLY: `≤`); `bernsteinBasis` and the
  Bernstein form; `hornerMatrix` and 4.4; BPR's `IsNormal` with `Var((X − x) A) = 1` (POLY:
  variant definition, `≤ 1`); half-line forms without the term at `+∞` (which is `0`).
- POLY beyond the draft (not changed): `diameterDisc` and `circumscribedDiscs` are defined in
  POLY over a linearly ordered field, here with the real closed instances of their section;
  every statement that uses them is over a real closed field.
- Counts unchanged: 42 theorems, 38 `sorry`, 4 proved, 11 owned definitions, 1 local copy.
