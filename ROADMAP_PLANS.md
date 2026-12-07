# Roadmap plans: polynomials

This file plans a family of Tau Ceti roadmaps for the principal results of [GAPS.md](GAPS.md):
the theory of polynomials that neither Mathlib nor Tau Ceti proves. The roadmaps follow the rules
of the Tau Ceti roadmap repository
([CONTRIBUTING](https://github.com/TauCetiProject/TauCetiRoadmap/blob/main/CONTRIBUTING.md) and the
README checklist "Writing a roadmap"):
- every milestone rests on Mathlib, Tau Ceti, earlier material in the same roadmap, or a cited
  roadmap;
- nothing is optional, deferred or "for later";
- conventions are pinned;
- the README is definitive, and `Suggested.lean` gives suggested forms.

The mathematical source of every target is the numbered statement of [SYNOPSIS.md](SYNOPSIS.md)
cited by its number; [STRUCTURE.md](STRUCTURE.md) records what the pinned libraries prove. Every
selected statement of GAPS.md is formalized and proved in the Lean library of this project,
published at [github.com/bjbraams/lean-POLY](https://github.com/bjbraams/lean-POLY);
[COVERAGE.md](COVERAGE.md) maps each statement to its declarations. Each roadmap cites that
library in its section "Prior formalization", by commit and module path, as a source and not as
the specification. Where the library proves a statement in greater generality than GAPS.md (the
**Hypotheses** notes of COVERAGE.md), the roadmap target is the general statement.

The family consumes what the roadmaps of the Tau Ceti roadmap repository own, on main or in an
open pull request, and keeps as targets only material that no other roadmap owns. An open roadmap
owns what it states; the drafts of this family are not filed and yield to it.

## 1. Position in the Tau Ceti landscape

The roadmaps that own material of GAPS.md, or border it, are listed with what they own. Each
roadmap of the family records, in its supplier contracts, the precise sections it consumes.

Roadmaps on main that own selected statements, so that the family states them at most as prose
corollaries or Checks:
- ClassicalArithmeticCompletion: Perron's criterion (3.1, 3.2, 3.21, 3.30, 3.39, 3.45: GAPS 5.5,
  Perron part), Cohn's criterion (3.10, 3.31: GAPS 5.7), integer-valued polynomials (3.6, 3.38,
  3.43, 3.57: GAPS 16.1 in part), Mignotte's bound (3.15: GAPS 10.6), Lehmer's number,
  Dobrowolski's and Smyth's theorems (6.5, 6.48, 6.59, 6.60, 6.70, 6.73: GAPS 16.6, 16.7).
- InverseGaloisAndArithmeticFundamentalGroups IG.2.4–2.5: Hilbert's irreducibility theorem for
  number fields (GAPS 5.10, except the arithmetic-progression form).
- SymmetricFunctions 1.4–1.5: the power-sum expansions in the ring of symmetric functions (GAPS
  6.4(b)).
- QuadraticFormInvariantsPartII: uniqueness of real closures (6.0: GAPS 7.1 in part), Pfister's
  multiplicativity (1.4), Cassels–Pfister (2.2) and Tsen–Lang (5.6), the suppliers of GAPS 15.5.
- RealSurfacePeriodIndex 0.5a: the Artin–Lang homomorphism theorem (GAPS 15.7 in part).
- NonnegativePolynomialsAndSumsOfSquares: nonnegative polynomials and sums of squares over `ℝ`
  (2.1–2.2, 3.1–3.4: GAPS 15.1–15.3 over `ℝ`), Pólya's theorem (4.1: GAPS 15.10).
- ZeroDimensionalIdeals: finiteness and multiplicities (1.1, 1.2, 2.1–2.3: GAPS 13.4, 13.5), the
  trace form and the real-solution count over `ℝ` (3.1–3.2, bordering GAPS 7.7).
- GroebnerGeometry: elimination (Layer 1), Buchberger's criterion (1.4) and the Hilbert polynomial
  (4.9: GAPS 12.8, existence).
- HabiroCyclotomicCompletions 4.1: the resultant of two cyclotomic polynomials (GAPS 8.5(b)).
- PolynomialGaloisGroupsPartIII 3.1–3.2: Galois's solvability theorem (GAPS 11.7).
- Completed/PolynomialGaloisGroups: cubic and quartic Galois groups, Dedekind's reduction theorem
  (GAPS 11.9(b)); Completed/RealAlgebraicGeometry: Sturm, subresultants, CAD and quantifier
  elimination over `ℝ`.
- ComputationalNumberTheory: Rabin's test (0.15), the monic Hensel lift (1.26: GAPS 10.5 in part).
- GeometryOfNumbersAndQuadraticArithmetic Layer 5: the LLL inequalities (GAPS 10.8 in part).
- SplinesAndMultiresolution 1.1–1.2: divided differences over `ℝ` (bordering GAPS 1.8).
- CrystallineCohomologyPartII: the Ax–Katz theorem (bordering GAPS 9.10).

Open pull requests that own or border selected statements are named in prose:
- MultivariateMomentProblemsAndPositivstellensatze (#3501, same author): Putinar's
  Positivstellensatz (3.3: GAPS 15.9). Krivine–Stengle and Schmüdgen are owned by this family
  (PositivstellensatzAndHilbertSeventeenth); the Beyond section of #3501 is to name it.
- ReflectionInvariantTheory: Fleischmann–Fogarty (1.1: GAPS 14.3), Hochster–Eagon (1.2: GAPS
  14.7), the Chevalley–Shephard–Todd converse over algebraically closed fields of characteristic
  `0` (2.4) and degrees of real reflection groups (3.6). This family owns the nonmodular form.
- RiffleShufflesAndFiniteFieldPolynomials (#3453) 2.1: the count of monic irreducible polynomials
  over a finite field (GAPS 9.2, 9.3 in part).
- MacaulayHilbertFunctions (#3528): borders GAPS 12.8.

## 2. The family

The family consists of twelve roadmaps. Each has its own directory `Roadmaps/<Name>/` with the
files `README.md` (the roadmap), `Suggested.lean` (suggested signatures, compiled with `sorry`),
`metadata.toml` (the arXiv topic), `body.md` (the pull request description) and `notes.md`
(working notes that are not part of the roadmap: the map from GAPS entries to targets, decisions,
numerical checks) with its scripts in `notes/`.

Each roadmap is listed with its topic, the selected statements of GAPS.md it owns, and what it
consumes:
- **PolynomialRemainderSequencesAndResultants** (`math.AC`): the Newton form of interpolation over
  a field (1.8), pseudo-division (2.2), the extended Euclidean algorithm and its invariants (2.6),
  squarefree decomposition and Yun's algorithm (3.7), the Mason–Stothers bound, Fermat's equation
  for polynomials and Davenport's inequality (3.8), the Bézoutian (4.1), Swan's trinomial
  discriminant (4.8), and 4.10. Consumes the signed remainder sequences of Tau Ceti and the
  subresultants of Completed/RealAlgebraicGeometry.
- **RealRootCountingAndIsolation** (`math.AG`): characterizations of real closed fields (7.1, the
  part not owned), Descartes' rule with parity (7.3), Budan–Fourier (7.4, the inequalities over
  ordered fields), Hermite's quadratic form for one variable over a real closed field (7.7), the
  three-circles theorems and Descartes' method (7.8), Vincent's theorem over archimedean fields
  (7.9). Consumes the Bézoutian.
- **UniformQuantifierEliminationForRealClosedFields** (`math.LO`): realizability of sign
  conditions by Tarski queries, the projection theorem over every real closed field, uniformly
  semialgebraic sets, and the transfer of solvability of polynomial sign conditions between real
  closed fields (the material of `POLY/Semialgebraic`, GAPS 15.7 in part). First-order quantifier
  elimination and completeness are cited from K3BlochGroups 5.8.
- **PositivstellensatzAndHilbertSeventeenth** (`math.AG`): ternary quartics as sums of three
  squares (15.2, the remaining case), Artin's theorem (15.4), Pfister's `2ⁿ` bound and the lower
  bound (15.5, the part not owned), the Krivine–Stengle Positivstellensatz (15.6), the real
  Nullstellensatz (15.7), Schmüdgen's theorem (15.8); the statements of 15.1–15.3 over every real
  closed field as transfer corollaries. Consumes the transfer principle.
- **IrreducibilityCriteriaAndPrimeDivisors** (`math.NT`): Newton polytopes (5.4), Osada's and
  Brauer's criteria (5.5), small values (5.6), Ljunggren–Selmer trinomials (5.9), the
  arithmetic-progression form of Hilbert irreducibility (5.10), the rest of 16.1, Schur's theorem
  on prime divisors (16.2).
- **CyclotomicPolynomialsAndMahlerMeasure** (`math.NT`): the cyclotomic discriminant (8.5(a)),
  coefficients of cyclotomic polynomials (8.6), cyclotomic factors and `2cos(rπ)` (16.5), the
  multivariate Mahler measure (16.8).
- **PolynomialsOverFiniteFields** (`math.NT`): the bounds for the number of irreducible
  polynomials and the factorization over extensions (9.2, 9.3, the part not owned), primitive
  polynomials (9.5), the order of a polynomial (9.7), linearized and permutation polynomials
  (9.8), Warning's second theorem (9.10), 11.9(a).
- **FactorizationOfPolynomials** (`math.NT`): distinct-degree, equal-degree and Berlekamp
  factorization (10.1, 10.3, 10.4), the quadratic Hensel step (10.5, the part not owned), 10.7,
  LLL termination and factorization (10.8, the part not owned), Trager's norm method (10.10).
  Consumes the remainder sequences and the finite-field roadmap.
- **SolvingPolynomialEquationsByRadicals** (`math.RA`): 11.1, Cardano (11.4), Ferrari (11.5),
  Kummer theory and Lagrange resolvents (11.6), the general polynomial (11.8), the density of
  factorization patterns (11.9(c)), Gauss–Wantzel (11.10). Consumes Galois's theorem.
- **GroebnerEliminationAndBezout** (`math.AC`): Buchberger's first criterion (12.5), the extension
  theorem (12.7), the degree of the Hilbert polynomial (12.8), Hermann's bound (12.9), the
  Rabinowitsch trick (13.3), Bézout's theorem (13.6, 13.7).
- **SymmetricPolynomialsAndBinaryForms** (`math.AC`): Artin's basis (6.2), the power-sum and
  Newton identities in finitely many variables (6.4(a,c,d)), 6.7, invariants of binary forms
  (14.8), the Chevalley–Shephard–Todd converse and degree formula when the group order is
  invertible (14.6).
- **PolynomialDecompositionAndRittTheory** (`math.AC`): Ritt's first and second theorems,
  Engstrom's theorem, Dickson polynomials, commuting polynomials and Fried's theorem (17.2–17.4,
  17.6–17.9).

A roadmap also owns, as basic theory, the definitions and lemmas its targets need and that no
other roadmap owns. Each roadmap has one subject and stands alone; none is merged with another on
account of its size.

## 3. Parallelism and order of submission

The dependencies inside the family are:
- RealRootCountingAndIsolation uses no roadmap of the family: it proves Hermite's theorem by its
  own route, and names the rank and signature of the Bézoutian in
  PolynomialRemainderSequencesAndResultants as neighbours.
- PositivstellensatzAndHilbertSeventeenth uses no roadmap of the family: its transfer steps rest
  on RealSurfacePeriodIndex 0.5a and K3BlochGroups 5.8, both on main, and it names
  UniformQuantifierEliminationForRealClosedFields as a neighbour.
- FactorizationOfPolynomials uses no roadmap of the family: no route rests on a target of
  PolynomialRemainderSequencesAndResultants or of PolynomialsOverFiniteFields, which it names as
  neighbours.
- The other nine roadmaps use no roadmap of the family.

The twelve roadmaps are therefore independent of one another and can be filed in any order.
Each depends only on roadmaps on main and, where its description says so, on an open pull
request.

## 4. Conventions for the whole family

- **Generality.** Each statement is made over the most general coefficient ring or field the
  route allows, as in the POLY library: commutative rings for pseudo-division, resultants and
  symmetric polynomials; fields with a characteristic condition (`ringChar F = 0 ∨ n <
  ringChar F`) rather than `CharZero` where the route allows; ordered fields for the inequalities
  of real-root counting and real closed fields for parity and equality; archimedean ordered fields
  for Vincent's theorem.
- **Polynomials.** Mathlib's `Polynomial R` (`R[X]`), `MvPolynomial σ R`, `Polynomial.roots`,
  `Polynomial.resultant`, `Polynomial.discr`, `Polynomial.Splits`, `MonomialOrder`.
- **Real algebra.** Real closed fields are `[Field R] [LinearOrder R] [IsStrictOrderedRing R]
  [IsRealClosed R]`; semialgebraic sets and projections use Tau Ceti's `IsSemialgebraic` and
  `HasSemialgebraicProjections`.
- **External definitions.** A definition owned by another roadmap that a target needs is a
  verbatim local copy in `Suggested.lean`, in a section labelled with its owner and section. Open
  pull requests are named in prose with their section numbers, never linked and never set as code
  spans; roadmaps on main are linked.

## 5. Lean conventions for `Suggested.lean`

- Each file opens with `import Mathlib`, followed by the Tau Ceti modules its declarations use,
  and `noncomputable section`; it has no `module` header, no `public import` and no `@[expose]
  public section`. Its module docstring opens with the standard note that `README.md` is the
  roadmap and the file suggests forms only.
- The Tau Ceti imports are individual modules that exist at the submission pins. No module is
  imported only for a `#check`, and no section consists of `#check` lines alone. A file never
  imports another roadmap's `Suggested.lean` or the `POLY` library.
- A statement that closes by `rfl`, `simp` or one `exact` is proved in the file as API and is not
  a target.
- Declarations live in the namespace `TauCetiRoadmap.<Name>`, with Mathlib-style namespaces
  inside it.
- `sorry` is honest: definitions have real bodies whenever the Mathlib vocabulary allows; a
  condition that cannot yet be stated is omitted, never replaced by a `Prop` field; stand-ins for
  declarations owned by another roadmap are labelled with that roadmap and section.
- A draft compiles at the submission pins with `~/TauCetiRoadmap/scratch_poly/compile.sh
  Roadmaps/<Name>/Suggested.lean`, and only `sorry` warnings are acceptable.

## 6. Source baseline

The plan rests on [STRUCTURE.md](STRUCTURE.md), whose baseline is the project pin: Mathlib
`fc4f59e577feb1a4956671bc04ac18aaaf8cd842` (2026-11-16) and Tau Ceti
`d91980bdc255e6e50506be147ad9bcb88eb9fcc0` (2026-11-19). The drafts are written at the submission
pins of the roadmap repository, Mathlib `1b1ccf4` and Tau Ceti `2fd255d` (2026-11-04), which are
older than the project pin: seventeen Tau Ceti modules that the POLY library imports do not exist
there, among them the fundamental theorem of symmetric polynomials, Newton's identities, Hilbert
series and Noether normalization. A README describes only what exists at the submission pins;
later results are named in the pull request descriptions. The roadmap repository was consulted at
`main` `5bf1356` (2026-12-07), together with the heads of its 382 open pull requests, and Tau
Ceti at `361a4dae` (2026-12-07). The prior formalization is
[lean-POLY](https://github.com/bjbraams/lean-POLY). Tau Ceti and the roadmap repository change
quickly, so each roadmap is rechecked against their current main before it is filed.

## 7. Decisions

Settled with the owner of the family:
- Twelve roadmaps, kept separate whatever their size.
- PositivstellensatzAndHilbertSeventeenth owns the Krivine–Stengle Positivstellensatz and
  Schmüdgen's theorem; MultivariateMomentProblemsAndPositivstellensatze (#3501) keeps Putinar's
  theorem.
- SymmetricPolynomialsAndBinaryForms owns the Chevalley–Shephard–Todd converse and the degree
  formula when the group order is invertible, in their general form; the characteristic-`0`
  statements of ReflectionInvariantTheory (2.2, 2.4, 3.6) are named as special cases in Scope and
  not restated.
- UniformQuantifierEliminationForRealClosedFields keeps its boundary: it owns the polynomial and
  semialgebraic forms (the projection theorem over every real closed field, uniformly
  semialgebraic sets, the transfer of solvability of sign conditions) and cites K3BlochGroups 5.8
  for first-order quantifier elimination, completeness and model completeness.
- PolynomialRemainderSequencesAndResultants keeps the rank and the signature of the Bézoutian
  (the Bézout matrix is a local copy from HypergeometricMotives 3.8);
  RealRootCountingAndIsolation names them as neighbours and does not consume them.
- UniformQuantifierEliminationForRealClosedFields does not keep as a target the description of
  semialgebraic subsets of the line, which Tau Ceti proves after the pin; a target that Tau Ceti
  main proves verbatim is demoted.
- GroebnerEliminationAndBezout keeps Bézout's theorem for plane curves in its polynomial form as
  a target; SchemeAndStackFoundations 5.12, the scheme form, is named in Scope.
- The `notes/` directory and `notes.md` of a draft are not filed, and no filed file refers to
  them.
- IrreducibilityCriteriaAndPrimeDivisors owns the arithmetic-progression form of Hilbert
  irreducibility and the descent to number fields, consuming
  InverseGaloisAndArithmeticFundamentalGroups IG.2.5 with its hypotheses.

Settled inside the family:
- Artin's basis (6.2(d)) is consumed from KLRAlgebras 0.2.
- The signed resultant of two cyclotomic polynomials (8.5(b)) is a prose corollary of
  HabiroCyclotomicCompletions 4.1; CyclotomicPolynomialsAndMahlerMeasure states only its sign.
- IrreducibilityCriteriaAndPrimeDivisors owns the Newton polytope over a commutative semiring;
  NonnegativePolynomialsAndSumsOfSquares 1.2 (real coefficients) is cited.
- SolvingPolynomialEquationsByRadicals owns ruler-and-compass constructibility; Dedekind's
  reduction theorem is consumed from NumberFieldArithmetic 3.10.
- PolynomialsOverFiniteFields does not keep as targets the results that Tau Ceti main proves
  after the pin (Gauss's formula, the bounds for the number of irreducible polynomials, the count
  of primitive polynomials); the permutation-polynomial results stay; permutation properties of
  Dickson polynomials belong there, their algebraic identities to
  PolynomialDecompositionAndRittTheory. A depends-on entry is listed only for an open pull
  request that a route consumes.
- A definition that Tau Ceti main has after the pin, and that remaining targets need, is kept in
  `Suggested.lean` with the body of main (the Newton polytope and the exponent vector in
  IrreducibilityCriteriaAndPrimeDivisors, primitive polynomials in PolynomialsOverFiniteFields);
  the pull request description says that it is replaced when the pin advances.
- RealRootCountingAndIsolation proves Hermite's theorem by its own route and owns the
  Hermite–Bézoutian congruence.
- PolynomialDecompositionAndRittTheory consumes the composition law of ArithmeticDynamics 6.25,
  keeps Ritt's second theorem in every characteristic, and keeps the Schur and Burnside steps of
  Fried's theorem unless a permutation-group roadmap owns them.
- The statements of 15.1–15.3 and 15.10 over every real closed field are transfer corollaries in
  PositivstellensatzAndHilbertSeventeenth; their `ℝ` forms belong to
  NonnegativePolynomialsAndSumsOfSquares.
- Hermite's quadratic form in RealRootCountingAndIsolation is univariate and over every real
  closed field; ZeroDimensionalIdeals 3.2 is cited for the multivariate form over `ℝ`.
- Galois's solvability theorem (11.7) is consumed, not owned.
- An owned definition is retired where Mathlib or a roadmap on main has the notion: the truncated
  exponential is Mathlib's `PowerSeries.trunc` of `PowerSeries.exp`, Waring's formula is a sum
  over Mathlib's `Nat.Partition`, and the Hilbert polynomial is that of GroebnerGeometry 4.9.
- Pólya's theorem over an ordered field is proposed as a generalization of
  NonnegativePolynomialsAndSumsOfSquares 4.1 and is not a target of
  PositivstellensatzAndHilbertSeventeenth.
- SolvingPolynomialEquationsByRadicals states the Galois group of the general polynomial as a
  corollary of ArithmeticDynamics 5.59 and names ClassicalArithmeticCompletion 7.71 for the
  Galois case of its Layer 2.
- GroebnerEliminationAndBezout depends on the open MacaulayHilbertFunctions pull request for the
  Hilbert function and is filed after it; it compares its multiplicity of a projective point with
  Tau Ceti's intersection lengths.
- FactorizationOfPolynomials keeps Hensel lifting by its own route, with ComputationalNumberTheory
  1.26 named as the monic case; keeps the existence of an LLL-reduced basis as a target; and owns
  squarefree decomposition over a finite field in the inseparable case.
- SymmetricPolynomialsAndBinaryForms keeps the converse of the Chevalley–Shephard–Todd theorem
  and names ModularCurvesPartII 0.2 in Scope.
