# Notes: PositivstellensatzAndHilbertSeventeenth

Working notes for the draft; the README is the roadmap.

## Pins and sources

- Mathlib `1b1ccf4`, Tau Ceti `2fd255d`.
- At the pin Tau Ceti has preorderings of commutative rings (`adjoin`, `iSup`) but the extension
  to an ordering only for fields (Ordering/Extension.lean). Ring-level prime cones, real ideals,
  the real radical, the Positivstellensatz and the Pythagoras number are absent from both
  libraries and from the roadmaps on main.
- TauCeti/Algebra/Order/Ring/Ordering/Map.lean and
  TauCeti/FieldTheory/RealClosure/QuadraticExtension.lean exist at the pin but have no object
  file in the compile overlay used by compile.sh, so `Suggested.lean` does not import them and
  the README names them by file path, in prose, without a code span.
- Locators were read in pdftotext dumps in the work directory. Offsets (PDF page = printed + k):
  Bochnak–Coste–Roy 1998, k = 7 in Chapter 4 and k = 6 in Chapter 6; Marshall 2008, k = 13;
  Prasolov 2004, k = 10; Prestel–Delzell 2001, k = 6 (p. 90 is PDF 96).
- Pfister–Scheiderer (J. Algebra 371, 2012) is not in References/; it is cited by section only
  and the route of 7.1, 7.2, 7.4 is written out in the README.
- Not cited because not located or not needed: Prasolov "Theorem 7.1.1" (the one-variable
  statement is unnumbered text of §7.1.1, p. 243); Prestel–Delzell Theorem 3.4.8.

## GAPS map (lean-POLY)

- 15.2 remaining case (ternary quartics are sums of three squares, over every real closed
  field): Layer 7 (7.1–7.4).
- 15.4 (Artin; subfield and Archimedean forms): Layer 4.
- 15.5 (Pfister's bound `2ⁿ`, lower bound `n + 1`): Layer 5. Multiplicativity (1.4),
  Cassels–Pfister (2.2) and Tsen–Lang (5.6) are consumed from QuadraticFormInvariantsPartII.
- 15.6 (Krivine–Stengle, finite families): Layers 1–2.
- 15.7 (real Nullstellensatz): Layer 3. Artin–Lang is consumed from RealSurfacePeriodIndex §0.5a.
- 15.8 (Schmüdgen): Layer 6.
- 15.1–15.3 over every real closed field: 8.1 and 8.2. 15.10 (Pólya): only the form without a
  bound over Archimedean real closed fields, 8.3; the theorem with the Powers–Reznick bound is
  NonnegativePolynomialsAndSumsOfSquares §4.1 and is not a target here.
- Not covered: 15.9 (Putinar), owned by the open PR MultivariateMomentProblemsAndPositivstellensatze
  (#3501) §3.3; the forms of 15.6–15.7 with coefficients in a subfield and weights in its
  positive cone (Prestel–Delzell 4.2.10–4.2.12), listed in *Beyond*.

## Decisions

- Transfer. The ternary-quartic step and the corollaries of Layer 8 are sentences with an inner
  universal quantifier (nonnegativity at all points) and there is no homomorphism between `ℝ` and
  `R`; they consume completeness for sentences, K3BlochGroups §5.8 (on main). The point-existence
  steps (prime cone to a point of `Rⁿ`; Artin's theorem) consume the Artin–Lang theorem of
  RealSurfacePeriodIndex §0.5a (on main). The sibling draft on uniform quantifier elimination
  (polynomial transfer along homomorphisms, projection theorem) is described by content in
  *Scope* and is not a dependency. lean-POLY's route for 7.4 (Positivstellensatz certificate,
  Artin–Lang, embedding of the real algebraic numbers in `ℝ`) is in *Prior formalization*.
- Owner decision: Krivine–Stengle and Schmüdgen are here; Putinar stays with #3501.
- Layer 6 copies `IsArchimedeanCone` verbatim from #3501 §1.1 and consumes its §1.2 and §3.2.
- One-step corollaries carry no Lean name: empty family, adjunction of a generator, existence of
  orderings on semireal rings, emptiness criterion, `I = 𝓘(𝓩(I))`, rational functions, `ℚ`,
  `p(R) = 1`, `p(ℚ) = 4`, Pfister's bound for nonnegative polynomials, `n + 1 ≤ p ≤ 2ⁿ`, `f + ε`,
  the dehomogenized quartic.
- `Ideal.IsReal.of_mem_minimalPrimes` is stated without the noetherian hypothesis of BCR Lemma
  4.1.5 (localization at a minimal prime of a reduced ring is a field).
- Cassels' lemma (5.3) is BCR Proposition 6.4.7 for `⟨1, …, 1⟩`, extended to `m = 0` (checked:
  `X² + a` is a square iff `a = 0` when `2 ≠ 0`).
- The linear step 7.3 is stated in every characteristic, over a field `k` with an algebraically
  closed extension; lean-POLY proves it in characteristic zero over an algebraically closed field.
- Pólya. Owner decision: the theorem with the Powers–Reznick bound, `coeff_pos_of_lt`, holds
  over every ordered field (the route of NonnegativePolynomialsAndSumsOfSquares §4.1 uses only
  ordered-field arithmetic) and so generalizes §4.1 of that roadmap under the same name. It is
  not a target here; body.md records the generalized statement as a proposed edit to §4.1. 8.3
  keeps `coeff_pos_of_forall_pos` (Archimedean real closed fields), which consumes §4.1 over `ℝ`
  through the elementary embedding `R → ℝ` (K3BlochGroups §5.8).
- Owner decision: body.md names RingsOfContinuousFunctions (#3345) as a neighbour (real ideals
  of `C(X, ℝ)` in the sense of Gillman and Jerison); it is not consumed, and the README does not
  name it.
- `Suggested.lean` has the house form: `import Mathlib` and one Tau Ceti module; no `module`
  header. Eight statements are proved there as API (four on `preorderingClosure`, two on the
  real radical, `pfisterForm_neg_one` and Pfister's bound from the theorem of 5.2).

## Ownership questions for the owner

- Decided for Pólya's theorem with the bound (see *Decisions*). Still open: should §2.1 of
  NonnegativePolynomialsAndSumsOfSquares (one variable) be generalized there to real closed
  fields instead of being stated in 8.2 here?
- Once the roadmap on uniform quantifier elimination is filed, should the Needs lines of 2.1,
  4.1 and 7.4 name it in place of RealSurfacePeriodIndex §0.5a and K3BlochGroups §5.8?
- The ring-level `exists_le_isOrdering_of_isPreordering` generalizes Tau Ceti's field lemma; it
  could replace it.
- #3501 lists Schmüdgen's theorem in its *Beyond* and says Krivine–Stengle waits for a roadmap
  owning the abstract Positivstellensatz; that text should name this roadmap after filing.

## Open PRs

The open PRs of TauCetiRoadmap were listed (read-only API; work directory prs/); the READMEs of
those touching orderings, sums of squares or Positivstellensätze were read. Only #3501 is
consumed. No other open PR owns this material.

## Checks

- notes/checks.py, run with `python3 -I checks.py > checks.out`: 60 checks, all OK. They cover
  the certificates of Layers 1–3, the Motzkin identity of 4.1, Bochnak–Coste–Roy Example 6.1.7,
  the weights of Pfister forms, `7d²` and three squares, Cassels' lemma in small cases and in
  characteristic 2, the rank of the linear step (15, and 12 for the negative control), the
  three-square identities, the quartic decomposition identity, Pólya's least `N`, the
  non-Archimedean control, and the Schmüdgen and Wörmann identities. Two of the 60 (the bound at
  `ε = 1/10` and `ε = 1/40`) concern §4.1 of NonnegativePolynomialsAndSumsOfSquares and no
  longer a Check of this README.
- notes/checks_fix.py (`checks_fix.out`): 13 checks, all OK, for the route of 7.1 (norm form,
  discriminant, the explicit `h₁`, `h₂`) and for `x² − xy + y²` over `ℚ`.
- notes/checks_owner.py (`checks_owner.out`): the numbers of the Checks of 8.3 as they stand:
  least `N` is 9 and 39 for `ε = 1/10`, `1/40`; least `N` is 3 for `x² − xy + y²`, with the two
  expansions; no `N ≤ 60` for `(x² − 2y²)²`; `(x + y)^N (x − y)²` has a coefficient `≤ −1` for
  `N < 30`.
- The README has 23 numbered sections, each with a Checks block; 102 Check bullets in all.

## Counts

- `Suggested.lean`: 562 lines; 41 theorems, of which 33 admitted (33 `sorry`) and 8 proved; of
  the 33, 23 are the headline theorems named in the module docstring and 10 are supporting
  statements. 4 owned definitions (`preorderingClosure`, `Ideal.IsReal`, `Ideal.realRadical`,
  `pythagorasNumber`) and 1 local copy (`IsArchimedeanCone`). 8 `#check` lines, all of Mathlib
  names.
- Layer 8 has three sections and four Lean-named theorems: `forall_isSumSq_of_nonneg_iff` (8.1),
  `Polynomial.forall_nonneg_iff_exists_eq_sq_add_sq` and
  `Polynomial.forall_nonneg_iff_even_rootMultiplicity` (8.2), `coeff_pos_of_forall_pos` (8.3).

## Compilation

`compile.sh <absolute path>/Suggested.lean`: 33 `sorry` warnings, nothing else (the options
`autoImplicit false` and `relaxedAutoImplicit false` are set by the script). A scratch copy with
`set_option pp.numericTypes true` and `#check` of every headline (work directory, fix/pp.lean)
was compiled in the fix round and the binders inspected. A one-tactic probe on the admitted
statements closes none (work directory, fix/Probe.lean).
