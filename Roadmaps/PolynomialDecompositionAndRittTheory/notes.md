# Working notes: PolynomialDecompositionAndRittTheory

Not part of the roadmap. Map from lean-POLY GAPS entries to targets, decisions, and the numerical
checks (scripts and outputs in `notes/`).

## GAPS entries and targets

- 17.2 decompositions and uniqueness: 1.1 `Indecomposable`, `compList`, `IsCompleteDecomposition`,
  `natDegree_compList` (proved), `comp_right_cancel`, `exists_isCompleteDecomposition`,
  `nextCoeff_comp`, `indecomposable_comp_iff`; 2.1 Lüroth for polynomials and the correspondence;
  3.1 `engstrom`, `Indecomposable.map`. Uniqueness of normal decompositions: 8.1 (commutative
  rings, `r` a unit), extending Tau Ceti's characteristic-`0` `eq_of_comp_eq_comp_of_monic`.
- 17.3 Ritt's first theorem: 3.2 `RittMove`, `ritt_first` (length, degree permutation, moves).
  Schinzel's Examples 3 and 4 (wild case) are Checks, not Lean names.
- 17.4 Ritt's second theorem in every characteristic: Layer 5, Schinzel Theorem 8 with
  `G′ H′ ≠ 0`; Zannier/Schinzel normal forms in `IsRittSolution`; `ritt_second_counterexample`.
  The tame Zieve–Müller counting route of POLY is not used (source not local).
- 17.6 Dickson/Chebyshev: (a) explicit formula 4.1 `dickson_one_eq_sum` with `dicksonCoeff`;
  (b) `dickson_one_one_comp_two_mul_X` over every commutative ring; (c) composition law for
  general `a` and evaluation: consumed from ArithmeticDynamics §6.25 (on main, no hypotheses),
  4.2 prose; commuting for `a ∈ {0, 1}` prose. Rigidity, Pell, characteristic `2`: 4.3.
- 17.7 commuting: 6.1 Rivlin 4.1–4.4 (over a field of characteristic `0`, Rivlin over `ℝ`;
  `ε^(n−1) = 1` replaces `±1`), 6.2 `ritt_commuting_map` as an iff (the converse is the commuting
  of normal forms).
- 17.8 Fried: Layer 7, Schinzel Theorem 10 with `char F = 0 ∨ char F > n`, TFAE with the
  cyclotomic field `K` of level `n`; monodromy Lemmas 3–6 as Lean names, Lemma 7 prose in routes.
  Schur and Burnside in 7.3 (route differs: Schinzel cites Wielandt, Burnside).
- 17.9 Kozen–Landau: Layer 8, vzGG Exercise 20.3(i)–(iv), Algorithm 20.4. The operation count
  `O(M(n) log r)` is Beyond.

## Decisions

- Owner's rule on pins: every supplier exists at Mathlib `1b1ccf4`, Tau Ceti `2fd255d`. POLY's
  Composition imports of Tau Ceti (Blocks, MultipleTransitivity, Orbits, LaurentSeries.Rescale,
  PowerSeries.Hensel) all exist at the pin; no post-pin item.
- Ritt II route: Schinzel's argument (Lemmas 7–20) carried out on the parametrization
  `t ↦ (B(t), A(t))` as a count of the roots of `B′`, as POLY does in its wild case; no genus
  theory is used (AlgebraicCurves §§7.2, 7.4 and Tau Ceti's function-field genus are named in
  Scope only).
- Ritt's commuting theorem: sources give no proof; route is POLY's (Dorfer–Woracek Euclidean
  descent), described as "route differs". Dorfer–Woracek not cited (not read locally).
- Counts: 48 Lean-named theorems, of which 44 admitted (44 `sorry`), 3 proved API and
  `ritt_second` assembled from three admitted targets; 16 owned definitions; 8 `#check` lines.
  No merge into SymmetricPolynomialsAndBinaryForms.
- Open PRs: changed files of all open PRs fetched; READMEs scanned for Ritt, Engstrom, Lüroth,
  Dickson, Chebyshev, Fried, Kozen, decomposition, Schur, Burnside. Hits unrelated (Dickson's
  lemma, Burnside's lemma, Schur's test). None consumed.
- Ownership questions for the owner (not in the README):
  - ArithmeticDynamics §6.25 owns the Bilu–Tichy polynomial decomposition (their §§4–9,
    Theorem 9.3), which contains a form of Ritt's second theorem in characteristic `0`. Overlap
    with Layer 5?
  - ArithmeticDynamics §6.23 (common iterates) vs Layer 6.
  - Prime-degree Burnside and Schur theorems (7.3): here, or a permutation-group roadmap
    (PrimitiveGroupSocles family)?
  - Dickson evaluation identity stated in both ArithmeticDynamics §6.25 and CurvesOverFiniteFields
    §1.4 (and proved in Tau Ceti).
- Printed misprint: Schinzel Example 3 (p. 21) says `𝔽₄`; the decomposition needs `𝔽₈`.

## Locators read

Schinzel: §1.2 Thm 4 pp. 16–17; §1.3 Lemmas 1–3, Thm 5 p. 18, Examples 1–2 p. 19, Def. 1,
Cors 1–3, Thm 6 p. 20, Example 3, Thm 7 p. 21 (proof pp. 21–23), Example 4 p. 23; §1.4 Def. 3,
Cor. 1, Thm 8, Lemma 1 p. 24, Lemma 2 pp. 25–27, Lemmas 3–4 p. 27, Lemma 5 p. 28, Lemma 7 p. 30,
Lemma 11 p. 35, Lemma 12 p. 39, Lemmas 13–17 pp. 42–43, Lemma 18 p. 44, Lemma 19 p. 45, Lemma 20
pp. 45–49, proof of Thm 8 pp. 49–50; §1.5 Thm 10, Lemma 1 p. 52, Lemma 2 p. 53, Lemma 3 p. 54,
Lemmas 4–6 p. 55, Lemma 7 p. 56, proof and Remark pp. 56–57; App. C Thms 1, 2, 4, Cor. 5 p. 496.
Rivlin Thms 4.1–4.4 pp. 193–196, p. 197. Prasolov Thm 3.4.2 and Cor., 3.4.3 p. 102; 3.4.4 p. 103.
Lidl–Niederreiter (7.6), (7.7) p. 355; Thm 7.16 p. 356. vzGG p. 576; Notes p. 580; Exercise 20.3,
Algorithm 20.4 pp. 581–582.

## Numerical checks (python3 -I, outputs `*.out`)

- `polylib.py`: exact polynomial arithmetic over `ℚ`, `𝔽ₚ`, `𝔽_{2^k}` (loaded with `exec`).
- `check_layers123.py`: degree of `compList`; `ℤ/4` and constant-`h` controls for right
  cancellation; `nextCoeff_comp` and the `deg B = 1` control; indecomposables over `𝔽₂`; Schinzel
  Examples 1–4 (Example 3 over `𝔽₈`, misprinted `𝔽₄`); Ritt moves; right components of `x⁶` and
  `x⁶ + x²` over `𝔽₇`.
- `check_dickson_ritt2.py`: `dicksonCoeff` integrality; explicit formula and `n = 0` control;
  `Dₙ(2x, 1) = 2Tₙ`; rigidity over `𝔽₇`, `𝔽₁₁` with the `n = 7` control; Pell formula;
  characteristic `2` identities and `𝔽₃` control; Ritt II normal forms and counterexample.
- `check_commuting_fried_kl.py`: Chebyshev composition and sign; commutants of `x^n` over `𝔽₁₃`;
  quadratic uniqueness and the `𝔽₂` control; normal forms of commuting pairs; separated
  difference identities; Dickson factorization; `x⁵ − x` over `𝔽₅`; Schur and Burnside over
  `S₄`–`S₇`; vzGG 20.3(v); Kozen–Landau over `ℚ`, `none` case, `𝔽₂` with `r = 2`.
- `check_spans.py`: README code spans against Suggested.lean, line lengths. The remaining flags
  are mathematical spans with subscripts (`D_d`, `T_N`, `∑_{…}`, `ord_y`, `e_A`) and Mathlib
  names of *Needs* lines that Suggested.lean uses through `open Polynomial`, dot notation or
  notation (`Polynomial.comp_eq_zero_iff`, `Polynomial.reverse`, `Polynomial.divByMonic`, …).
- `check_sync.py`: the 5.1 Check of descent at the non-coprime degrees `m = 4`, `n = 2`.
- Compilation output with `pp.numericTypes`: `numericTypes.out`.

## Sync with POLY at `41d413c`

- POLY/Composition at `41d413c` (unchanged at `be3d095`) has, with the draft's hypotheses and
  conclusions: `mem_adjoin_polynomial_iff`, `engstrom`, `exists_eq_dickson_of_sub_C_mul_sub_C_eq`
  (Pell, every field with `2 ≠ 0`), `isRittSolution_of_map`, `ritt_second`,
  `ritt_second_counterexample`, `kozenLandau_eq_some_iff`.
- Draft changed: `isRittSolution_of_map` lost `hcop`, `hG`, `hA`, `hH` (as in POLY); `hB` kept
  as in POLY, although a normal form of the images with `G′ ≠ 0` also gives `deg B = m`.
- Still more general in the draft than in POLY: `indecomposable_comp_iff` (iff), `nextCoeff_comp`
  (constant `A`), rigidity, `exists_X_mul_sq_eq_dickson` (a simple root instead of separable),
  `exists_isCycle_gal_monodromyPoly` (every field), the two monodromy criteria (iff),
  `isMultiplyPretransitive_or_exists_dickson` (no fixed-point hypothesis), `ritt_commuting_map`
  (iff), 7.3 (any finite set), `exists_isNormalDecomposition` (non-monic `f`). Not in POLY:
  `irreducible_map_C_sub_C`, `eq_of_comp_comm_of_natDegree_eq_two`.
