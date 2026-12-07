# Notes: GroebnerEliminationAndBezout

Working notes for the draft; not part of the roadmap. Pins: Mathlib `1b1ccf4`, Tau Ceti `2fd255d`.

## GAPS entries and targets

- 12.5 Buchberger's first criterion: 1.3 (`isRemainder_sPolynomial_zero_of_degree_inf_degree_eq_zero`,
  over a commutative ring without zero divisors), with 1.1, 1.2 and the second criterion 1.4.
- 12.7 extension theorem: 2.1 (resultant specialization), 2.2 (`exists_extension`, any generating set).
- 12.8 degree of the Hilbert polynomial = dimension: 4.3 over any field (Krull dimension of `k[x]/I`),
  4.5 over an algebraically closed field (`dim V(I) = deg P`), with 4.1, 4.2, 4.4.
- 12.9 Hermann's bound and Dubé's bound: 5.1, 5.2 (Hermann), 5.3 (Dubé, homogeneous), 5.4 (all ideals).
- 13.3 radical membership over a commutative ring: 3.1 (proved), 3.2 (Gröbner decision over a field).
- 13.6, 13.7 Bézout: 6.3 (`n` equations, any field, finite-codimension leading forms; count with
  multiplicity over an algebraically closed field), 6.5 (plane Bézout), with 6.1, 6.2, 6.4. The GAPS
  form "leading forms have only the trivial common zero" is the prose corollary of 6.3 via 4.4.

## Decisions

- The Hilbert-series regular-sequence module, S-polynomial completion, weighted initial forms and
  Noether normalization of Tau Ceti are later than the pin. 6.1 is owned and proved from the pinned
  one-element lemma `TauCeti.GradedAlgebra.finrank_quotientPiece_span_singleton_add`; 4.2 is routed
  through `TauCeti.ringKrullDim_eq_toNat_trdeg` (at the pin) instead of Noether normalization; 6.2
  is consumed from ReflectionInvariantTheory 1.2 (fix round).
- The Hilbert polynomial is GroebnerGeometry 4.9's; `hilbertPolynomial` is a local copy written
  from its prose (owner's decision, third revision). Existence for homogeneous ideals is a prose
  corollary of 4.1 through 4.9.
- `hilbertFunction` is copied verbatim from MacaulayHilbertFunctions 3.1 (open PR #3528) and
  `pointMultiplicity` from ZeroDimensionalIdeals 2.1.
- `chartIndex` uses `Fin.find` over Tau Ceti's `Projectivization.affineOpen` rather than
  lean-POLY's choice; 6.4 proves chart independence, so the choice does not matter.
- 1.3 needs `NoZeroDivisors` (counterexample over `ℤ/4` in `notes/layer1_criteria.out`).
- 6.2 needs positive degrees (counterexample `(0, 1)` in `notes/layer6_bezout.out`).

## Ownership questions (for the owner; not decided here)

- 12.8: AlgebraicModuliForArithmeticGeometry 1.5 states "dim support F = deg P" for a very ample
  bundle (sheaf form). This draft owns the algebraic form for homogeneous ideals over any field.
- 13.6: SchemeAndStackFoundations 5.12 states Bézout's inequality/equality for subschemes of `ℙⁿ`.
  This draft owns the polynomial forms (affine `n` equations; plane curves with chart multiplicities).
- MacaulayHilbertFunctions (#3528) owns `hilbertFunction` but not `deg P + 1 = dim`.

## Checks and scripts

All scripts in `notes/` run with `python3 -I` and SymPy; outputs are the `.out` files.

- `groebner_tools.py`: standard monomials, Hilbert functions, quotient dimensions, local
  multiplicities `dim K[x]/(I + m_p^N)`.
- `layer1_criteria.py`: CLO pp. 105–107 examples; first criterion; `{y − x², z − x³}`; negative
  control `{xy − 1, y² − 1}`; the `ℤ/4` counterexample.
- `layer1_second.py`: the identity `b S(g₁, g₂) = c s₁ S(g₁, p) + a s₂ S(p, g₂)` in 200 random cases;
  negative control without divisibility.
- `layer2_3_extension_radical.py`: `xy = 1, xz = 1` extension; non-extension at `(0, 0)`; real
  negative control; vanishing leading coefficient; radical membership of `x + y` and not `x − 1`
  in `(x², y³)`; `ℤ/4` unit `2w − 1`.
- `layer4_hilbert.py`: Hilbert functions of the polynomial ring, twisted cubic, `(x²)`, `(x, y, z)²`,
  `(x² + y²)` over `ℝ`, unit ideal, `n = 0`.
- `layer5_degree.py`: reduced grevlex basis of `(x³ − yzw, xy − z², x²z − y²w)` contains
  `z⁵ − y⁴w` of degree 5 > 3; cofactor of `xᵏ − 1`.
- `layer6_bezout.py`: circle/ellipse; `xy − 1, xy + y − 2` negative control; `(1, y²)`, `(x + x², y)`,
  `(x² + 1, y)`; CLO Example 9 (multiplicities 5, 3, 1, chart independence at `[1 : 1 : 1]`);
  Hilbert series of `(x², y³)` and of `(x², xy)`; `(0, 1)`.

## Fix round after the pre-review (FIX-J)

- F01: `projectiveZeroLocus` follows the pinned `TauCeti.complexProjectiveZeroLocus` (vanishing
  on the line `p.submodule`), with a proved comparison over `ℂ`; `affineChartPoint` is dropped
  for the pinned `Projectivization.affineChart`; `chartIndex` is `Fin.find` over
  `Projectivization.affineOpen`. Both pinned files were compiled into the overlay.
- F02 (family rule): `hilbertFunction_bot` is a prose corollary of the pinned
  `TauCeti.finrank_homogeneousSubmodule_eq_multichoose` (AlgebraicModuliForArithmeticGeometry
  1.5 named); `isWeaklyRegular_ofFn_of_finite` is consumed from ReflectionInvariantTheory 1.2
  (6.2 has no target); `projectiveZeroLocus_eq_empty_iff` stays for any finite set of
  variables, CanonicalModelsAndGonality 4.3 named in Scope as the case of three variables.
- F03: the route of 5.3 is written from `POLY/Groebner/{HilbertFiltration, ConeSplit,
  ConeDecomposition, ExactCone, HomogeneousDegree, DegreeBounds}.lean`; cone families are
  route-internal; Dubé by title only.
- F04: the route of 5.4 is written from `POLY/Groebner/{Homogenize, SmallWeight,
  ReducedDegree, DegreeBounds}.lean`; GroebnerGeometry 4.3 is not used.
- F05: the route of 6.5 is Fulton's Steps 1–3 with a linear form `ℓ`, as in
  `POLY/Nullstellensatz/{CoprimeCurves, BezoutCount, Chart, PlaneBezout}.lean`; 6.4 has the
  target `projectivePointMultiplicity_eq_pointMultiplicity_sup_span`. The bound over any field
  uses the invariance of standard monomials under field extension (GroebnerGeometry 1.10), so
  relative primality is not carried to the algebraic closure.
- `finsum_pointMultiplicity_eq_prod_totalDegree` is a prose corollary of 6.3 through
  ZeroDimensionalIdeals 2.3; `module_finite_quotient_iff` is renamed
  `module_finite_quotient_iff_zeroLocus_subset`; 3.2 is proved over a nontrivial commutative
  ring.
- Script `notes/fix_checks.py` (output `notes/fix_checks.out`): the inequality of 5.2 fails at
  `n = 0`; reduced bases of the negative control of 3.1 for two variable orders; chart indices;
  fans and the cone count for `(x², y³)`; `(max(d, 1) + 1) ^ (2 ^ N) + 1 ≤ (d + 2) ^ (3 ^ N)`;
  the Hilbert function `m n` of two coprime forms; the chart `ℓ = 1` for the cubics of 6.5.

Owner questions carried from the pre-review (not decided): 6.5 next to
SchemeAndStackFoundations 5.12; `IsHilbertPolynomial` as an interface next to GroebnerGeometry
4.9; ownership of `hilbertFunction` if MacaulayHilbertFunctions is not merged first; a
comparison of `projectivePointMultiplicity` with the lengths of
`TauCeti/RingTheory/Intersection.lean`.

## Compilation

`Suggested.lean` copied to
`/ufs/braams/TauCetiRoadmap/scratch_poly/work/GroebnerEliminationAndBezout/fix/S.lean` and
compiled with `scratch_poly/compile.sh` (`fix/final.log`): 30 `sorry` warnings, no errors, no
other warnings; `fix/T.lean` with `pp.numericTypes` for the changed statements.

## Second revision (conformance, 2026-12-07)

- House form: `import Mathlib` and seven Tau Ceti modules; 22 `#check` pins after the layers;
  supplier lemmas of modules that no statement needs are named in docstrings.
- Proved as API: `HasTRepresentation.mono`, `IsHilbertPolynomial.unique` (six proved in all).
- Demoted: `mk_hilbertFunction_mul_one_sub_X_pow` (Tau Ceti main, after the pin, proves the
  general form; prose step of 6.1), `ringKrullDim_quotient_eq_sup` (Tau Ceti main, after the
  pin, has both halves; prose step 4.2), `module_finite_quotient_iff_zeroLocus_subset` (prose
  corollary of ZeroDimensionalIdeals 1.1 in 4.4).
- Scope gains AffineMorseLefschetz 0.1–0.3, AlgebraicCurves 10.5, CanonicalModelsAndGonality
  2.3, ZeroDimensionalIdeals 1.1, the private bounded spans of Tau Ceti's Buchberger file and
  the chart taken by choice in Tau Ceti's charted-space structure.
- The Check of 1.4 names one instance: `notes/second_checks.py`, output
  `notes/second_checks.out`.
- Counts: 31 theorems, 25 `sorry`, 6 proved, 6 owned definitions, 2 copies. Compile log:
  `scratch_poly/work/GroebnerEliminationAndBezout/conform/final.log`.

## Third revision (owner decisions, 2026-12-07)

- (1) `IsHilbertPolynomial` is retired. GroebnerGeometry 4.9 on main defines the eventual
  Hilbert polynomial of a finitely generated graded module over a standard graded polynomial
  ring in prose; its `Suggested.lean` has no definition (only the existential
  `exists_hilbertPolynomial_pluckerMap_two`). Local copy `hilbertPolynomial I : Polynomial ℚ`,
  in the section of local copies: the polynomial that agrees with `hilbertFunction I` in all
  large degrees (`dite` on existence, `Exists.choose`), `0` if there is none.
  - `hilbertFunction I d` is the dimension of the image of the forms of degree `d`, so it sees
    only the forms in `I`: it is the Hilbert function of the homogeneous core. Hence a
    polynomial exists for every ideal (Hilbert's theorem for the core) and the `0` branch is
    never taken, but showing that needs 4.9; for a non-homogeneous ideal the value is the
    Hilbert polynomial of the core. Control: `(x − 1)` in `k[x]` gets `1`, `(x)` gets `0`.
  - Restated: `hilbertPolynomial_eq_of_eventually_eq` (proved; replaces
    `IsHilbertPolynomial.unique`), `hilbertPolynomial_bot`,
    `ringKrullDim_quotient_eq_natDegree_hilbertPolynomial_add_one`,
    `hilbertPolynomial_eq_zero_iff`,
    `ringKrullDim_quotient_vanishingIdeal_eq_natDegree_hilbertPolynomial_add_one`.
  - Small cases (by hand): `⊥` for `n = 0, 1, 2` (`P = 0, 1, s + 1`; `dim = 0, 1, 2`; the
    degree theorem excludes `n = 0` through `P ≠ 0`); `⊤` (`P = 0`, `idealOfVars ^ 0 = ⊤`);
    `(x²)` in `k[x, y]` (`P = 2`, `dim = 1`); `(x, y)` (`P = 0`, `r = 1`).
  - `hilbertPolynomial_eq_zero_iff` is in fact true for every ideal (pass to the homogeneous
    core; `idealOfVars ^ r` is homogeneous). The hypothesis `hI` is kept by the owner's
    instruction to state the theorems for homogeneous ideals; reported.
- (2) `hilbertFunction` stays a verbatim copy; `body.md` keeps `- depends on: #3528` and says
  the roadmap is filed after it.
- (3) Comparison target `projectivePointMultiplicity_span_pair_eq_length` in 6.4.
  - `TauCeti/RingTheory/Intersection.lean` at `2fd255d` has no definition: its theorems are
    about `Module.length R (R ⧸ Ideal.span {f, g})` for `f g : R`, `R` any commutative ring
    (local, Noetherian, of Krull dimension two in the later sections). It does not localize;
    the user supplies the local ring. So the statement uses Mathlib's `Module.length` and an
    `IsLocalization.AtPrime` model `R` of the local ring of the chart point, and the module is
    NOT imported (house rule: no Tau Ceti import only for a `#check`; no declaration of the
    module can occur in a statement). It is also not in the compile overlay.
  - Hypotheses: forms, `IsRelPrime f g`, `v i ≠ 0`; any field (the chart point is rational, so
    the residue field is `k`). Route tool at the pin: Mathlib
    `IsLocalRing.length_restrictScalars` with `A = k`.
  - `notes/third_checks.py` (no SymPy; output `notes/third_checks.out`): `d_N = dim
    Q[x, y]/((f_i, g_i) + m^N)` and the factors of the m-adic chain. Tangent line and conic 2;
    two lines 1; cusp with `y` 3 and with `x` 2; off one curve 0; the cubics of 6.5 at
    `[0:0:1]` 5 (`d_N = 1, 3, 4, 5, 5`), at `[1:1:1]` 3 in two charts, at `[4:−8:7]` 1.
    Negative controls: common component `x z, x y` and the non-homogeneous pair `x₂ − 1, x₀`
    give `d_N = N` (finrank `0`, length `⊤`).
- Counts: 32 theorems, 26 `sorry`, 6 proved, 5 owned definitions, 3 local copies (two verbatim,
  one from prose), 23 `#check` pins. Compile log and probes:
  `scratch_poly/work/GroebnerEliminationAndBezout/owner/` (`final.log`, `P.lean`/`probe.log`,
  `P3.lean`/`probe3.log`).
