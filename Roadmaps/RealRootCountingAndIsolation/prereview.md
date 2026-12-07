# Pre-review: RealRootCountingAndIsolation

Reviewed: `README.md` (824 lines), `Suggested.lean` (663 lines), `body.md`, `metadata.toml`.
Pins: Mathlib `1b1ccf4`, Tau Ceti `2fd255d`; Tau Ceti main `92cc747`; roadmaps `upstream/main`
`aad422fad`. Scratch: `/ufs/braams/TauCetiRoadmap/scratch_poly/work/prereview/`
`RealRootCountingAndIsolation/`.

## Verdict

CHANGES NEEDED.

## Summary

No false statement was found: the 42 admitted theorems were tested numerically (Layers 2 to 7)
and against the sources, and the two reported source errors are real and correctly repaired in
the draft. The blocking items are of form and ownership: `Suggested.lean` is not in the house
form (F01); the continued-fraction convergents and their determinant formula re-define Mathlib
at the pin (F02); the trace formula 4.1 has an owner on main that the draft does not name
(F03). The remaining items are redundant or missing hypotheses in the prose, wrong route
locators, small API lemmas presented as headlines, and Checks that are random samples without
a named instance.

## Findings

### F01 (P2) `Suggested.lean` is not in the house form

Evidence.
- `Suggested.lean:1` is `module`; lines 2 to 29 are `public import` of individual Mathlib
  modules and of 11 Tau Ceti modules; line 78 is `@[expose] public section`.
- `Suggested.lean:605` is a `/-! ## Supplier declarations named in the README -/` header with
  no declaration under it: lines 607 to 663 are 57 `#check` lines. They include core types and
  definitions (`IsRealClosed`, `IsSemireal`, `QuadraticAlgebra`, `Multiset.toFinset`,
  `Multiset.countP`, `Polynomial.roots`, `Archimedean`, `Polynomial.natTrailingDegree`,
  `Matrix.rank`).
- Seven Tau Ceti imports serve only the `#check` block. With `import Mathlib` and only
  `TauCeti.Algebra.Polynomial.Sturm.Infinity`, `TauCeti.Algebra.Polynomial.Sturm.OneSided`,
  `TauCeti.Data.List.SignVariations` and
  `TauCeti.Geometry.RealAlgebraic.SignDetermination.Defs`, all declarations compile with the
  42 `sorry` warnings and nothing else (scratch `MinImp.lean`, `MinImp.out`). Not needed by any
  declaration: `Ordering.Semireal`, `Polynomial.RealClosed.Sign`, `RealClosure.AlgebraicClosed`,
  `RealClosure.Basic`, `RealClosure.Hom`, `RealClosure.IVT`, `RealClosure.OddExtension`.
- `Suggested.lean:60` ("listed at the end by `#check`") and the Compilation paragraph of
  `body.md` (line 32, "imports individual Mathlib modules and the Tau Ceti modules …") describe
  the old form.

Smallest fix. First line `import Mathlib`, then the four Tau Ceti modules above; delete
`module`, `public`, `@[expose] public section`; replace the closing section header by a plain
`--` comment and keep a short block of pins for declarations whose exact form a statement
depends on (for example `Polynomial.roots_countP_pos_le_signVariations`,
`Polynomial.tarskiQuery`, `Polynomial.signVariationsAt`, `sigPos`, `sigNeg`); name the Tau Ceti
lemmas of the seven dropped modules in prose only. Update the module docstring and the
Compilation paragraph of `body.md`.

### F02 (P2) Layer 7.1 re-defines Mathlib's convergents and re-states a Mathlib theorem

Evidence.
- `Suggested.lean:559` `convergentNum` and `:566` `convergentDen` are the numerators and
  denominators of the convergents of a simple continued fraction. Mathlib at the pin has them
  as `GenContFract.nums` and `GenContFract.dens`, with `SimpContFract` and `ContFract` on top.
- `Suggested.lean:572` `convergentNum_mul_convergentDen_sub` is, up to the index shift
  (`convergentNum a 0 = 1`, `convergentDen a 0 = 0`), `SimpContFract.determinant` in
  `Mathlib/Algebra/ContinuedFractions/Determinant.lean`:
  `nums n * dens (n + 1) - dens n * nums (n + 1) = (-1) ^ (n + 1)`.
- `README.md:614` and `:717` name only `GenContFract.convs`, "named only"; the determinant
  theorem of Mathlib is not mentioned.
- Independently, the formula is not a target: an eight-line induction closes it at the pins
  (`induction m`; `simp [convergentNum, convergentDen]`; `simp only […]; push_cast;
  rw [pow_succ]; linear_combination (-1 : ℤ) * ih`; scratch `Extra.lean`, theorem `t_det`).

Smallest fix. Either state Vincent's theorem with Mathlib's `GenContFract.nums` and `dens` of
the simple continued fraction with the given partial quotients, or keep the two `ℕ` recurrences
as a convenience, say in 7.1 that they are Mathlib's numerators and denominators shifted by one
index, name `SimpContFract.determinant`, and give the determinant formula with its proof rather
than as an admitted target. Drop it from the count of targets.

### F03 (P2) The trace formula 4.1 has an owner on main that the draft does not name

Evidence.
- 4.1 `algebraMap_hermiteMatrix_apply` (`Suggested.lean:309`): the entries of Hermite's matrix
  are `∑ μ(α) g(α) α^(j+k)` over the roots in an algebraically closed extension, by the trace
  of multiplication on `K[X]/(f)`.
- ZeroDimensionalIdeals on main, section 2.3, owns the characteristic polynomial of
  multiplication on a zero-dimensional quotient (`charpoly_lmul_eq_finprod`, base field
  algebraically closed) and states the trace formula `trace(m_f) = ∑ μ(a) f(a)` as its
  consequence, by the same route (local factors and nilpotents). 4.1 is its one-variable case
  after base change.
- The draft's Scope names ZeroDimensionalIdeals 3.1 and 3.2 only.

Smallest fix. Name ZeroDimensionalIdeals 2.3 in Scope and in the *Needs* line of 4.1 and say
how the forms differ (base field not algebraically closed, quotient `AdjoinRoot f`, roots as a
multiset with the entries indexed by `Fin f.natDegree`), or derive 4.1 from it in the route.

## Small corrections

- C01. Redundant `hf : f ≠ 0`. In `algebraMap_hermiteMatrix_apply` (`Suggested.lean:309`) the
  index `j : Fin f.natDegree` already excludes `f = 0`. In `rank_hermiteMatrix`,
  `sigPos_sigNeg_hermiteMatrix`, `nonneg_hermiteMatrix_one_iff` and
  `posDef_hermiteMatrix_one_iff` the case `f = 0` is true: the matrix is `0 × 0`,
  `roots 0 = 0`, `tarskiQuery 0 g = 0` (the rank and Tarski-query cases compile in
  `Extra.lean`). Same for `hT : T ≠ 0` in `signVariations_eq_countP_not_mem_sector`
  (`Suggested.lean:494`): both sides are `0` for `T = 0` (compiles by `simp`), and the README
  bullet (line 520) does not state it. Drop the hypotheses or state them in the bullets.
- C02. `a < b` is a hypothesis in Lean and missing in the README bullets of 3.4 (lines 284 to
  291), 5.2 second bullet (473), 6.2 both parts (544 to 549) and 6.3 (568). Conversely it is
  not needed in both parts of 6.2 (the discs are symmetric in `a, b`), and `a ≤ b` suffices in
  3.3, 3.4 and 5.2. Make prose and Lean agree.
- C03. 6.3 route, `README.md:573–574`: "diameter `2(b − a)/√3`" is the diameter of one
  circumscribed disc. The union of the two has diameter `√3 (b − a)`, which is still
  `< 2(b − a)`, so the argument stands; correct the number. Basu–Pollack–Roy, Remark 10.46,
  p. 372, uses the disc of radius `b − a`.
- C04. 6.2 route, `README.md:551–553` and References line 805: Proposition 10.41, p. 370, is
  the subdivision inequality `Var(b′) + Var(b″) ≤ Var(b)`, not the Möbius map. The map and the
  reduction are in the proof of Theorem 10.44, pp. 371–372, with Propositions 2.39, 2.44 and
  10.27. Replace the locator.
- C05. `Suggested.lean:122–123`: Prestel–Delzell, Definition 1.2.8, "p. 13". The book and the
  README have p. 14.
- C06. 7.2 route, `README.md:645`: "Mignotte, proof of Theorem 5.6, pp. 202–204" is cited for
  a route through 6.3. Mignotte's proof is a perturbation argument (the roots of the transform
  cluster near `−1`; his Lemma 5.1), not the three-circles route. Say that the route differs
  from the source. The route also omits the reversal needed when
  `p_(m−1)/q_(m−1) > p_m/q_m` (sign variations are invariant under reversal of coefficients).
- C07. 1.2 route: "`R(√c)`, ordered by declaring `√c > 0`" has no supplier at the pin (Tau Ceti
  `RealClosure/Sqrt.lean` has `nonnegSqrt` only). The claim needed is only that `R(√c)` is
  semireal for `c > 0`: from `−1 = ∑ (x_i + y_i √c)²` one gets `−1 = ∑ x_i² + c ∑ y_i² ≥ 0`.
  Give this argument, and name the related pinned lemmas
  `OrderedIntermediateField.isRealClosed_of_isMax` and
  `isRealClosed_iff_isAlgClosed_adjoinRoot`.
- C08. Summary, `README.md:21–23`: the bound of the roots in `(a, b)` by `V_{a,b}(f)` with even
  difference is named as a result, but 5.2 gives it only as a prose target although it is
  statable at the pins. State it in `Suggested.lean` or remove it from the Summary. The
  three-circles sentence (lines 23 to 26) omits squarefreeness and `f(a) f(b) ≠ 0`, which the
  second part needs.
- C09. Descartes' rule is the Lean-named 2.3 and again a "prose target" in 3.3
  (`README.md:264–265`, `Suggested.lean:45–46`) as the case `a = 0` of `budan_fourier_atTop`.
  Make it a remark. `countP_roots_Ioi_add_signVariationsAtTop_le` (`Suggested.lean:244`)
  carries a summand `signVariationsAtTop (fourierSequence f)` that is always `0` by the
  draft's own `signVariationsAtTop_fourierSequence`; state the inequality without it.
- C10. 4.4 prose target (`README.md:412–413`: Hermite's counts are those of the Bezoutian of
  `f` and `f′ g % f`) restates results of the neighbouring resultants draft (its 6.2 gives
  the signature of that Bezout matrix as the Tarski query and the rank formula;
  Basu–Pollack–Roy, Corollaries 9.8 and 9.9), while Scope (lines 686 to 690) says 4.4 "does
  not restate them". Reword the prose target as a remark that the congruence transports the
  counts, or delete it.
- C11. `body.md`, "Related Tau Ceti work after the pin", omits `Polynomial.aeval_homogenize`
  (`TauCeti/Algebra/Polynomial/Homogenize/Basic.lean` on main, describing the action
  `p ↦ (cX + d)^n p((aX + b)/(cX + d))`), the post-pin relative of `eval_mobiusTransform`.
  Mathlib at the pin has `Polynomial.eval_homogenize`; name it in the 5.1 route.
- C12. Proved API presented as targets. These close in a few lines at the pins (scratch
  `Extra.lean`, no errors): `eval_mobiusTransform` (`Suggested.lean:401`, 12 lines: unfold,
  `eval_finsetSum`, `Finset.sum_congr`, `field_simp`); `fourierSequence_eq_cons`
  (`Suggested.lean:207`, 6 lines: `natDegree` of the derivative and `List.range_succ_eq_map`);
  the determinant formula (F02). Give them with proofs, or mark them as API in the README.
  `body.md:30` ("42 Lean-named headline theorems"), `body.md:45`, `:50` and the module
  docstring call every theorem a headline; name the headline theorems and call the rest API.
  No statement closes by a single tactic (`Probe1.lean`, `Probe2.lean`).
- C13. Locators. 4.1: "§4.3.2 and Proposition 4.53, p. 128": §4.3.2 begins on p. 127 (the
  References list has it right). References: "Theorem 10.44, p. 371, with its proof and Remark
  10.46, p. 372": the proof begins on p. 371. "Mignotte §5.4" is Chapter 5, §4, subsection 4.

## Format notes

- N01. Checks without a named instance. The bullets at `README.md:145, 167, 168, 195, 229,
  250, 273, 302, 340, 400, 423, 489, 491, 529, 558, 578, 627` report counts of random cases
  ("3000 random lists", "800 random integer polynomials … equality in 696", "25 indices of a
  random expansion"). They cannot be reproduced from the README, and the scripts behind them
  are not filed. Replace each by one or two concrete instances with their values.
- N02. `hornerMatrix` has one Check (`README.md:341–342`) and no negative control.
  `diameterDisc` and `circumscribedDiscs` have no membership Check that separates them; for
  `[0, 1]` the point `1/2 + (4/5) i` lies in a circumscribed disc
  (`(4/5 − 1/(2√3))² ≈ 0.261 ≤ 1/3`) and not in the diameter disc (`0.64 > 1/4`). The
  characteristic-2 negative control in 4.1 concerns the rank formula 4.2, not 4.1.
- N03. `metadata.toml` has only `topic = "math.AG"`; no line exceeds 100 characters; no code
  span is broken across lines; no TeX; all 56 declarations of `Suggested.lean` occur in the
  README and every Lean-like code span of the README occurs in `Suggested.lean`. Nothing to
  change.

## Questions

- Q01. The family plan (section 7) says this roadmap consumes the rank and signature of the
  Bezoutian from the resultants draft, and that draft's "Downstream consumers" paragraph says
  real-root counting by Hermite's form uses its signature and rank theorems. This draft proves
  4.2 and 4.3 by its own route and consumes neither; it owns only the congruence 4.4. Which
  description should stand? The pieces are compatible: `deg (f′ g % f) ≤ deg f` always holds,
  so the hypothesis of the sibling's rank and signature theorems is met, and the sibling's
  signature theorem is over a real closed field as here. The `bezout` copy is identical in
  this draft, the sibling draft and HypergeometricMotives 3.8 on main (definition body
  verbatim).
- Q02. ZeroDimensionalIdeals 3.1–3.2 over `ℝ` covers the real case of the signature in 4.3.
  The draft keeps the univariate form over every real closed field and cites 3.2; confirm that
  the overlap over `ℝ` is acceptable to that roadmap's owner.
- Q03. Layer 1.2 (real closed if and only if semireal with no proper semireal algebraic
  extension): Tau Ceti at the pin proves one direction of a neighbouring statement
  (`OrderedIntermediateField.isRealClosed_of_isMax`, maximal ordered intermediate fields).
  Should 1.2 be phrased so as to consume it? No roadmap on main states 1.1 or 1.2 (keyword
  search of all READMEs and `Suggested.lean` files).

## Source issues

- Basu–Pollack–Roy, 2nd ed., Theorem 10.44, p. 371 (PDF page 377): the second part ("exactly
  one root in `C1 ∪ C2` implies `Var = 1`") is false as printed, the discs being closed:
  `x − 1` on `[0, 1]` has its only root on the boundary and `V = 0`. Affects the stated
  result. The draft adds `f(a) ≠ 0`, `f(b) ≠ 0` (and squarefree): correct.
- McNamee, Theorem 3.3.3, p. 56 (PDF page 68): omits "without multiple roots".
  `(x² − x − 1)²` has 2 sign variations for every `m = 0, …, 9`. Affects the stated result.
  Akritas, Theorem 7.3.8, p. 366, and Mignotte, Theorem 5.6, p. 202, have the hypothesis. The
  draft has `Squarefree f`: correct.
- Basu–Pollack–Roy, Proposition 2.39, p. 45: stated for monic polynomials only; the draft's
  form for arbitrary nonzero leading coefficient is a harmless generalization.

## What was checked

- Compilation at the pins: the draft as written (`Orig.out`), the house form with all imports
  (`House.out`) and with four Tau Ceti imports (`MinImp.out`): 42 `sorry` warnings only.
- One-tactic probes on all 42 `sorry` (`rfl`, `simp`, `decide`, `omega`, `ring`, `aesop`;
  `simp` with all owned definitions; `exact?`): none closes.
- `pp.numericTypes` on all statements: index arithmetic of `hermiteMatrix` and `hornerMatrix`
  is in `ℕ`, not in `Fin`; casts and binders as intended.
- Numerics in `python3 -I` (`chk1.py`, `chk2.py`, `chk3.py`), no failure: the Hermite–Bezout
  congruence over `ℚ` and `GF(2), GF(3), GF(5), GF(7)` (400 cases each, non-monic `f` and
  `deg g ≥ deg f` included); the rank formula in characteristic `3, 5, 7, 11` for
  `deg f < p` (1679 cases) and its failure for `x²(x + 1)` in characteristic 2; the inertia
  formula over `ℚ` (400 cases, `g` vanishing at real and at complex roots included);
  Descartes, the reflection bound and parity; Budan–Fourier with one-sided variations and
  `±∞`; normal polynomials; three circles, both parts; short intervals with endpoint roots;
  the README values of 4.1–4.4, 6.2–6.4, 7.1–7.2.
- Sources read in the PDFs: every Basu–Pollack–Roy locator of the README (Chapters 2, 4, 9,
  10), Bochnak–Coste–Roy pp. 9, 109, 110, Prestel–Delzell p. 14, Mignotte pp. 196–204,
  Akritas p. 366, McNamee p. 56. Wrong or imprecise: C04, C05, C06, C13.
- Tau Ceti and Mathlib names and paths cited: all exist at the pins; `tarskiQuery` argument
  order checked against its definition.
- Owners: all roadmaps on `upstream/main` by keyword and by content for each owned definition
  (found: F03; none for Descartes parity, Budan–Fourier, three circles, Vincent, Layer 1);
  cited sections exist with the cited content (ZeroDimensionalIdeals 3.1–3.2,
  HypergeometricMotives 3.8, EffectiveDiophantineMethods 0.2, ComputationalNumberTheory 4.19,
  QuadraticFormsAndIsotropy Part II 6.0); Mathlib at the pin by content (found: F02);
  Tau Ceti main `92cc747` (found: C11); the sibling resultants draft, current README and
  `Suggested.lean` (names, hypotheses and the `bezout` copy match; see Q01).
- Comparison with the POLY library (`COVERAGE.md` 7.1–7.9, `POLY/RealRoots/*.lean`, no
  `sorry`): the draft's statements have the POLY forms, including `Squarefree`, the endpoint
  hypotheses and `Archimedean` for Vincent; no generalization beyond POLY was found except
  `deg f < p` in place of characteristic zero in the rank formula, which the numerics above
  support.
- Form: line lengths, code spans, metadata, counts in `body.md` (42 theorems, 42 `sorry`,
  13 owned definitions and one copy: correct), Tau Ceti main hash in `body.md` (correct).

Not verified.
- Open pull requests were surveyed from the list of 386 titles and the family landscape file;
  the contents of four were read (#3499, #3337, #3468, #3353). A target owned by another open
  pull request under an unrelated title would have been missed.
- The rank formula under `ringChar K = 0 ∨ f.natDegree < ringChar K` (`Suggested.lean:319`),
  which goes beyond the characteristic-zero form of the POLY library, rests on the numerics
  above and the trace argument, not on a source locator.
- The routes were read for plausibility, not checked step by step, except where noted.

## Response to pre-review

Every item was re-verified before acting (compilation at the pins, `python3 -I` with exact
arithmetic, the PDFs, `upstream/main`, Tau Ceti main `92cc747`).

- F01: fixed. `import Mathlib` and the four Tau Ceti modules that statements use; no `module`,
  `public import` or `@[expose] public section`; no closing catalogue: 20 `#check` pins of route
  lemmas after the layers, under plain `--` comments, no core type, none twice; Tau Ceti lemmas of
  modules no statement uses are named in the module docstring.
- F02: fixed. `convergentNum`, `convergentDen` and the determinant formula are removed. `vincent`
  and `countP_roots_between_convs_le_one` are stated for Mathlib's `SimpContFract K` with
  `GenContFract.nums`, `dens`, `convs`, under "all partial denominators `≥ 1`"; the route consumes
  `SimpContFract.determinant`. This is more general than before (partial denominators in `K`, any
  head, terminated fractions allowed); the route covers it, and it was checked with partial
  denominators `3/2`, a terminated fraction and a divergent negative control
  (partial denominators `2^-(k+1)`).
- F03: fixed (verified: ZeroDimensionalIdeals 2.3 on main owns `charpoly_lmul_eq_finprod` and
  states the trace formula as its consequence). `algebraMap_hermiteMatrix_apply` is no longer a
  Lean-named target: 4.1 has the entries as a prose corollary of ZeroDimensionalIdeals 2.3, with
  the differences of form; Scope, suppliers and `body.md` name 2.3.
- Rank formula under `deg f < char K` ("Not verified"): kept in the general form, with a full
  route in 4.2 (`Vᵀ D V`, `V` of full row rank, multiplicities nonzero). Checked exhaustively
  over `𝔽₃` (degree ≤ 2), `𝔽₅` (degrees 1 to 4, 96875 cases in degrees 2 to 4) and on a sample
  over `𝔽₇`: no failure for `deg f < p`; for `deg f ≥ p` it fails (54 of 729 over `𝔽₃` in degree
  3), and the sharper count "multiplicity not divisible by `p`" predicted by the route never
  fails.
- C01: fixed. `f ≠ 0` dropped from `rank_hermiteMatrix`, `sigPos_sigNeg_hermiteMatrix`,
  `nonneg_hermiteMatrix_one_iff`, `posDef_hermiteMatrix_one_iff`, and `T ≠ 0` from
  `signVariations_eq_countP_not_mem_sector`; the README bullets follow.
- C02: fixed. `a ≤ b` in `budan_fourier`, the inequality and exact case of 3.4,
  `countP_pos_roots_mobiusTransform` and 6.3, in Lean and prose (`a = b` checked; `a > b` fails
  for the root count); no order hypothesis in both parts of 6.2 (`a > b` and `a = b` checked).
- C03, C04, C05, C06, C13: fixed (locators read again in the PDFs; route of 7.1 says how it
  differs from Mignotte's and includes the reversal).
- C07: fixed. The route of 1.2 uses the sums-of-squares argument for `R(√c)` and names the two
  pinned neighbours.
- C08: fixed. Descartes' bound on an interval and its parity are in `Suggested.lean`, derived
  from the admitted `countP_pos_roots_mobiusTransform`; the Summary states the hypotheses of the
  three-circles theorem.
- C09: fixed. Descartes' rule in 3.3 is a remark; `countP_roots_Ioi_le_signVariationsAt` and
  `budan_fourier_atTop` are stated without the vanishing term at `+∞`.
- C10: fixed. The prose target of 4.4 is a remark on the congruence; Scope describes the
  neighbouring Bézoutian theorems by content.
- C11: fixed (`body.md`; `Polynomial.eval_homogenize` named in 5.1).
- C12: fixed. `fourierSequence_eq_cons` and `eval_mobiusTransform` are proved; the docstring
  names 14 headline theorems and calls the rest steps and variants; the one-tactic probe was
  rerun on the 38 remaining `sorry` (none closes).
- N01: fixed. Every random-sample bullet is replaced by named instances with their values.
- N02: fixed. `hornerMatrix` has four Checks and a negative control (the unshifted Hankel
  matrix, also in 4.4); disc membership Checks added; the characteristic-`2` control moved to
  4.2, and 4.1 has its own control.
- N03: nothing to change.
- Q01, Q02, Q03: not decided here. For Q01 the draft states no dependency on the sibling and
  describes its theorems in Scope as neighbours.

Result: 42 theorems, 38 admitted (`sorry`), 4 proved; 11 owned definitions and 1 local copy;
compilation at the pins with the 38 `sorry` warnings only.

## Verification of statement changes

Independent check of the statements that the response above weakened or generalized beyond the
POLY library (`POLY/RealRoots/`, no `sorry`) and the printed sources. Each was derived in Lean
from the POLY theorems in two scratch files, checked with `lake env lean` against the compiled
POLY library (no error, no `sorry`; axioms `propext`, `Classical.choice`, `Quot.sound`), and
hunted for counterexamples with exact rational arithmetic. The scratch statements are textually
those of `Suggested.lean` (the POLY definitions of `mobiusTransform`, `intervalSignVariations`,
`fourierSequence`, `hermiteMatrix`, `sector`, `diameterDisc`, `circumscribedDiscs` are verbatim
those of the draft). Files, in `scratch_poly/work/RealRootCountingAndIsolation/verify/`:
`Reductions.lean`, `VincentGeneral.lean`, `hunt_vincent.py`, `hunt_degenerate.py` with their
`.out` files.

Verdict: every changed statement is JUSTIFIED; nothing was restored.

- (a) `vincent`, `countP_roots_between_convs_le_one`. Change from POLY: a sequence `a : ℕ → ℕ`
  with `a (m + 1) ≥ 1` and POLY's own convergents became a `SimpContFract K` with all partial
  denominators `≥ 1` and Mathlib's `nums`, `dens`, `convs` (index shifted by one, immaterial
  under `∃ M, ∀ m ≥ M`); so partial denominators in `K`, any head term in `K` (also negative),
  terminated fractions. The sources have positive integers (Mignotte, Theorem 5.6, p. 202:
  "an arbitrary sequence of positive rational integers"). JUSTIFIED by a Lean proof of both
  statements in the roadmap form (`vincent_general`,
  `countP_roots_between_convs_le_one_general`). The proof isolates the analytic core of POLY's
  argument over `ℝ` for arbitrary reals `P, P′, Q, Q′` with `Q′ ≥ 1`, `Q ≥ M₀ + 1` and
  `(P Q′ − P′ Q)² = 1`, and nothing else; these follow for a non-terminating fraction from
  `qₙ ≥ 1` and `qₙ ≥ n` (induction on `GenContFract.dens_recurrence`, using only `bₙ ≥ 1`) and
  `SimpContFract.determinant`; no integrality and no property of the head term enters. If the
  fraction terminates at `n`, then for `m ≥ n` the transform is `c (1 + y)ⁿ`, with no variation,
  and the interval between the equal convergents is empty: the conclusion holds trivially, not
  vacuously and not falsely. Computation (12 fractions × 17 polynomials, `m < 59`): constant
  `1`, constant `3/2` (limit `2`, with roots at `2`, `2 ± 10⁻⁶`, `2 + 10⁻⁹` and a complex pair
  at distance `10⁻⁴`), `1 + 2⁻ⁿ`, `1 + (n mod 3)/(n + 2)`, random in `[1, 3]`, negative head
  `−7/3`, terminated of length `0, 1, 2` (one with value a root of `f`), root at `0`, no
  positive root, constants and `0`: the last `m` with more than one variation or more than one
  root between convergents is at most `13`; determinant, `qₘ ≥ m` and
  `|pₘ/qₘ − pₘ₊₁/qₘ₊₁| = 1/(qₘ qₘ₊₁)` hold for the non-integer fractions. Controls:
  `(x² − x − 1)²` keeps `2` variations; partial denominators `2⁻⁽ⁿ⁺¹⁾` with three roots between
  the two limits of the convergents keep `3`.
- (b) `f ≠ 0` dropped in `rank_hermiteMatrix`, `sigPos_sigNeg_hermiteMatrix`,
  `nonneg_hermiteMatrix_one_iff`, `posDef_hermiteMatrix_one_iff`; `T ≠ 0` dropped in
  `signVariations_eq_countP_not_mem_sector` (POLY has the hypothesis in all five). JUSTIFIED,
  Lean reductions. For `f = 0`: `natDegree 0 = 0`, the matrix is `0 × 0`, so `rank = 0`,
  `sigPos + sigNeg + dim rad = 0`, every `v` is `0` (semidefinite and, vacuously, definite),
  `roots 0 = 0` on the right, and `tarskiQuery 0 g = 0` (`Polynomial.tarskiQuery_zero_left`).
  For `T = 0`: `signVariations 0 = 0` and no roots. The third conjunct of
  `sigPos_sigNeg_hermiteMatrix` is POLY's `sigPos_sub_sigNeg_hermiteMatrix`.
- (c) `a < b` to `a ≤ b` in `budan_fourier`, `countP_roots_Ioc_add_signVariationsAt_le`,
  `signVariationsAt_fourierSequence_eq_of_card_roots_eq_natDegree`,
  `countP_pos_roots_mobiusTransform` (and the two statements derived from it in
  `Suggested.lean`), `intervalSignVariations_eq_countP_of_separated`. JUSTIFIED, Lean
  reductions. For `a = b` the count over `a < x ∧ x ≤ a` or `a < x ∧ x < a` is `0`; in 3.3,
  `k = 0`; `mobiusTransform f a a 1 1 = C c * (X + 1) ^ natDegree f` (proved), which is `0` or
  has the only root `−1` and nonnegative coefficients up to sign, so no positive root and
  `V_{a,a}(f) = 0`. Computation: 1200 cases with `a = b` (roots at `a` included), no failure;
  for `a > b` these statements fail (`x − 1`, `(a, b) = (2, 0)`: `V = 1`, no root), so `a ≤ b`
  is needed there.
- (d) No order hypothesis in `intervalSignVariations_eq_zero_of_diameterDisc` and
  `intervalSignVariations_eq_one_of_circumscribedDiscs` (POLY: `a < b`). JUSTIFIED, Lean
  reductions. First part: POLY's `intervalSignVariations_eq_zero_of_forall_nonneg` needs only
  `a ≠ b`, and `a = b` is `V_{a,a}(f) = 0`. Second part: POLY's proof repeated with
  `(Re z − a)(Re z − b) < 0` for the real root in place of `a < Re z < b`, and with the
  symmetry in `a, b` of the discs and of POLY's `mobiusSector`; `a ≠ b` follows from the
  hypotheses, since for `a = b` the root would be `a`, against `f(a) ≠ 0`. Computation:
  `V_{a,b} = V_{b,a}` in 5903 random cases, the first part in 2980 and the second in 1891 cases
  with `a, b` in either order (exact disc membership without `√3`), no failure.
- (e) `rank_hermiteMatrix` under `ringChar K = 0 ∨ natDegree f < ringChar K` (POLY:
  `CharZero K`). JUSTIFIED, Lean proof: POLY's proof verbatim except for one step, where
  characteristic zero is replaced by "a multiplicity `1 ≤ μ ≤ deg f < p` is not divisible by
  `p`"; the trace formula `algebraMap_hermiteMatrix_apply` and the Vandermonde lemmas of POLY
  have no hypothesis on the characteristic. Boundary, exhaustive in monic `f` over `𝔽₂`, `𝔽₃`,
  `𝔽₅` (all `g` of degree `< deg f`, or `g = 1` and 59 random ones): `deg f = p − 1`: no failure
  in 4, 81 and 37500 cases; `deg f = p`: failures in 4 of 16, 54 of 729 and 248 of 187500
  cases; the sharper count "multiplicity not divisible by `p`" never fails.

Edits made in this round: `README.md` only. The routes of 3.3, 5.2, 6.2, 6.3 and 7.1 now say
that the sources have `a < b`, respectively positive integers as partial denominators, and how
the route covers the general case; Checks added in 6.2 (`a > b` for the second part, `a = b`)
and 6.3 (`a = b`). `Suggested.lean` and `body.md` are unchanged. Compilation at the roadmap pins
(`scratch_poly/compile.sh`): 38 `sorry` warnings, no other warning, no error; no line over 100
characters.

## Sync with POLY

Compared at lean-POLY commit `41d413c` (`POLY/RealRoots/`), declaration by declaration.

- Changed: `intervalSignVariations_map` is now stated for a strictly monotone ring homomorphism
  of linearly ordered commutative rings, as in POLY (before: ordered fields). README 5.2 has
  the bullet, a route sentence and two Checks (`ℤ → ℚ`; the conjugation of `ℚ(√2)` as negative
  control). The one-tactic probe (`rfl`, `simp`, `decide`, `omega`, `ring`, `exact?`, `aesop`)
  does not close it.
- Already in step (no change): `a ≤ b` in 3.3, 3.4, 5.2, 6.3; no order hypothesis in 6.2; no
  `f ≠ 0` in Layer 4 and no `T ≠ 0` in 6.1; the rank hypothesis of 4.2; `SimpContFract` with
  partial denominators at least `1` in 7.1.
- Sentences about lean-POLY re-derived from the code: the *Prior formalization* section of the
  README (commit; Descartes, Hermite, Isolation and Vincent items) and the paragraph of the same
  name in `body.md`. No longer said: rank only in characteristic `0`; Vincent for convergents
  of a sequence of natural numbers. Newly said: 2.1, the parity criterion of 2.3 and the exact
  count at `−∞` are not in lean-POLY.
- Draft more general than POLY, kept: `signVariationsAtBot_fourierSequence` (equality; POLY
  `≤`), `IsNormal.signVariations_X_sub_C_mul` (`= 1`; POLY `≤ 1`, variant definition), and the
  targets without a POLY counterpart (2.1, `even_countP_pos_roots_iff`, the Bernstein form,
  4.4).
- POLY more general than the draft, kept: the instance arguments of `diameterDisc` and
  `circumscribedDiscs` (POLY: a linearly ordered field).
- Compilation at the roadmap pins: 38 `sorry` warnings, no other warning, no error; no line over
  100 characters; counts unchanged (42 theorems, 4 proved, 11 owned definitions, 1 local copy).

