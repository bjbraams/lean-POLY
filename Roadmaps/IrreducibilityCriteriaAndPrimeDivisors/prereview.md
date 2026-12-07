# Pre-review: IrreducibilityCriteriaAndPrimeDivisors (PR-E)

Reviewed against Mathlib `1b1ccf4`, Tau Ceti `2fd255d` (pin) and Tau Ceti main `92cc747`
(local `origin/main`, not fetched); roadmap main as the local `upstream/main` ref.

## Verdict

CHANGES NEEDED.

## Summary

`Suggested.lean` compiles at the pin with 43 `sorry` warnings and nothing else, and no Lean
statement was found false: every statement was read with `pp.numericTypes` and tested numerically
or at its degenerate cases. The changes needed are of four kinds: the two owner rules (references
to the unfiled notes; five declarations that Tau Ceti main already proves verbatim), one false
sentence that is repeated in four places ("dimension is additive"), four proof routes that cite a
supplier or a source for a step it does not contain (3.3, 2.2, 7.2, 7.3/7.4), and one wrong source
locator. Five Lean-named targets are one-step corollaries of their neighbours.

## Findings

### F01 (P2) The README refers to the unfiled notes; the sampled Checks cannot be reproduced

`README.md` cites "(notes)" 15 times: lines 129, 208, 210, 239, 318, 319, 352, 353, 386, 412, 414,
449, 451, 549, 684. `notes/` and `notes.md` are not filed. Several of these Checks are random
samples that name no cases ("299 random products", "420 random", "280 random antitone", "400
random"), and line 353 says the slopes "were confirmed", which is an account of process.

Fix: delete every "(notes)" and state each Check as an exhaustive named range that a reader can
recompute. Ranges that I recomputed and that pass: Brauer, all antitone `c` with `n ≤ 6`,
`cᵢ ≤ 4` (209 cases, exactly one root outside the closed disc, smallest distance of a root to the
unit circle `0.0237` for `n ≥ 2`); Osada, all monic `f` of degree `≤ 4` with the tested prime
range (7740 strict cases, 901 equality cases); Ljunggren, all `(n, m, signs)` with `n ≤ 26`
(624 cases); `xⁿ + x + 1` for `n < 40`; Schur's products, the 466 subsets tested.

### F02 (P2) Tau Ceti main already proves the definition and four lemmas of 1.1 verbatim

`TauCeti/Algebra/MvPolynomial/NewtonPolytope.lean` on main (`92cc747`) has, over a commutative
semiring and with the same body `convexHull ℝ (exponentVector '' f.support)`:

| Draft (`Suggested.lean`) | Main |
|---|---|
| `MvPolynomial.newtonPolytope`, line 79 | `MvPolynomial.newtonPolytope` |
| `newtonPolytope_zero`, line 84 | `MvPolynomial.newtonPolytope_zero`, line 100 |
| `newtonPolytope_monomial`, line 88 | `MvPolynomial.newtonPolytope_monomial`, line 109 |
| `convex_newtonPolytope`, line 94 | `MvPolynomial.convex_newtonPolytope`, line 76 |
| `isCompact_newtonPolytope`, line 98 | `MvPolynomial.isCompact_newtonPolytope`, line 92 |

Not on main: `newtonPolytope_add_subset`, `newtonPolytope_mul_subset`, `newtonPolytope_mul`,
`newtonPolytope_pow`, `vectorSpan_newtonPolytope_mul`, the segment criterion, and everything in
`AddMonoidAlgebra`. No other headline has a duplicate on main (searched: Osada, Brauer, Pólya,
Schur products, `expTrunc`, Ljunggren, `xⁿ + x + 1`, fixed divisor and denominators,
integer-valued rational functions, `primeDivisors`, Jordan's lemma, primes without roots, extreme
points of a Minkowski sum, `specialize`, the resolvent, Schinzel's Lemma 2, Theorem 46).

Fix: demote the five rows. Because the README may name nothing after the pin, state the
definition in prose in 1.1 ("the convex hull of the exponent vectors of the support"), drop the
four lemma names from the README, and keep the definition in `Suggested.lean` only as the local
definition the later statements need. `body.md` already lists this file; it says "the definition
and API of 1.1", which should then read as the reason for the demotion.

### F03 (P2) "The dimension of the polytope is additive" is false

`README.md:10` (Summary), `README.md:129` (Check "dimensions add"), `Suggested.lean:152`
(docstring "**Additivity of dimension**") and `body.md` ("additivity of dimension"). For
`f = g = 1 + x` the polytopes are `[0,1]`, `[0,1]`, `[0,2]`: dimensions `1`, `1`, `1`.
The Lean statement `vectorSpan_newtonPolytope_mul` is correct: the direction space of the product
is the join of the two direction spaces, which is Schinzel, Corollary 5, p. 90 (rank of the
juxtaposed matrices).

Fix: write "the direction space of `New(fg)` is the sum of those of `New(f)` and `New(g)`" in all
four places, and replace the Check by one where the dimensions do not add.

### F04 (P2) 3.3: the cited supplier does not give the Newton-polygon step

`README.md:327, 344, 759, 789` rest the step "`p^k` divides the degree of every factor of
`expTrunc n`" on `Polynomial.den_dvd_natDegree_of_dvd` and on NewtonPolygons 6.1. At the pin,

    Polynomial.den_dvd_natDegree_of_dvd … (hf : f.coeff 0 ≠ 0) {q : ℚ}
      (hq : ∀ m ∈ f.newtonSlopes v, m = q) (hgf : g ∣ f) : q.den ∣ g.natDegree

requires all slopes of `f` to equal one `q` (so does `den_dvd_card_newtonSlopes`), and
NewtonPolygons 6.1 "Slope by slope" is stated over a complete field. `expTrunc n` over `ℚ` has
several slopes: `n = 12`, `p = 2` gives slopes `7/8` (length 8) and `3/4` (length 4). The route
also uses an `AddValuation ℚ (WithTop ℝ)` "built from `padicValRat`"; no such valuation exists at
the pin (`TauCeti/RingTheory/Valuation/ToAdditive.lean` has only the general `addVal`), and the
README does not own it.

Fix: own two steps in 3.3, as named targets or as prose steps with their inputs: (i) the `p`-adic
additive valuation on `ℚ` with values in `WithTop ℝ`; (ii) for `g ∣ f`, the slopes of `g` are a
sub-multiset of those of `f` (`Polynomial.newtonSlopes_mul`), and the denominator of each slope
divides its multiplicity in `newtonSlopes g` (from `count_newtonSlopes_of_isFiniteFace`, pinned
`TauCeti/NumberTheory/NewtonPolygon/Slopes.lean`), so `p^k` divides every multiplicity and hence
`natDegree g`. Drop the citation of 6.1 or say that only its statement over `ℚ_p` is meant and
how `ℚ` embeds.

### F05 (P2) Wrong locator for Schur's products; none for the truncated exponential

`README.md:297` and `Suggested.lean:273` cite "Prasolov, Example 2.1.6, p. 51" for
`(x − a₁)⋯(x − aₙ) + 1`. Example 2.1.6 on p. 51 is the truncated exponential
`1 + x + x²/2! + ⋯ + xⁿ/n!`. Schur's products are Prasolov, Problem 2.6, p. 74 (and
Pólya–Szegő VIII 121–123, p. 133, which the draft also cites). `irreducible_expTrunc` in 3.3 has
no statement locator at all, and `README.md:842` lists Example 2.1.6 among the pages used.

Fix: cite Problem 2.6, p. 74 in 3.2; cite Example 2.1.6, p. 51 in 3.3 for the statement, with the
remark that its Eisenstein argument does not apply for composite `n` (`n = 4`:
`4! expTrunc 4 = x⁴ + 4x³ + 12x² + 24x + 24`, no Eisenstein prime), which is why the route is
Coleman's.

### F06 (P2) 2.2: the source has no argument excluding roots on the unit circle

`README.md` 2.2 route: "Prasolov's equality argument excludes roots of `f` on `|z| = 1`".
Prasolov's proof of Theorem 2.2.6 (p. 57, stated for `n ≥ 2`) shows only that `n − 1` roots lie in
the closed unit disc and one outside; it has no such argument. `card_outer_roots_brauer` therefore
states more than the cited source proves, and the route's only justification is a citation that
does not hold.

Fix: write the step. With `h(z) = (z − 1) f(z)` and `b` the coefficients after the leading two,
a root of `f` with `|z| = 1` forces equality in the triangle inequality, so `z^(i−1) = 1` whenever
`bᵢ > 0`; `cₙ > 0` gives `zⁿ = 1`, then `z^(n+1) = 1`, so `z = 1`; and `f(1) = 1 − ∑ cᵢ < 0` for
`n ≥ 2`. Treat `n = 1` separately (`f = x − c₁`). Change the locator to "proof of Theorem 2.2.6".

### F07 (P2) 7.2: IG.2.5 is cited for a statement it does not make

`README.md:616–618` and `:783`: "the parameters with reducible specialization lie in a thin set
together with a guard divisor (IG.2.5)". IG.2.5 on main states this for specializations of a
Galois cover whose Galois group is not the full group. The passage from an irreducible
`G ∈ ℚ[t][y]` to that statement (Galois closure; full group implies transitive on the roots,
hence irreducible specialization, outside the guard) is missing. IG.2.5's count carries `r ≥ 1`
and `N ≥ 2`; the route does not treat `r = 0`, where 7.2 is 6.4 alone. Step (2) asserts that the
primitive-element argument of IG.2.4 "keeps the parameter integral"; IG.2.4 states permanence for
rational parameters and says nothing about integrality. `README.md:781` also lists "Hilbert
irreducibility over number fields" as consumed from IG.2.4, which no route uses, and consumes an
"argument" rather than a statement.

Fix: add the Galois-closure step and the `r = 0` case to the route; state the integral descent as
this roadmap's own step (the owner decision assigns it here) with its proof sketched, not as
something IG.2.4 supplies; in the supplier list keep only the two IG.2.5 statements and, for
IG.2.4, the definition of Hilbert subsets if it is used.

### F08 (P2) 7.3 and 7.4: Kronecker's substitution is misstated and unowned

`README.md:648–649`: Kronecker's substitution "preserves irreducibility for large `e` outside
finitely many factorizations". It does not: `x₂ − x₁²` is irreducible and maps to `x^e − x²`,
reducible for every `e ≥ 3`. Schinzel, §1.9, Lemma 1 (statement p. 75, proof p. 76) says that the
substituted polynomial factors as `∏ G_ν`, and that `F(t*, x)` is irreducible when `G₀(t*) ≠ 0`
and every `G_ν(x, t*)` is irreducible. The step appears only as prose in the module docstring of
`Suggested.lean`; 7.4's route (`README.md:674`) depends on it. The pinned
`TauCeti/RingTheory/MvPolynomial/Kronecker.lean` (`MvPolynomial.injOn_aeval_X_pow`,
`Finsupp.exists_injOn_weight`, `MvPolynomial.coeff_aeval_X_pow_weight`) supplies injectivity of
the substitution on bounded degrees and is not cited. The resolvent construction of 7.3 is
Schinzel, §1.8, Theorem 15, p. 71, also not cited.

Fix: state Lemma 1 as Schinzel does, as a prose step of 7.4 with its inputs named (the pinned
Kronecker file; unique factorization in `K(t)[x]`), and correct the sentence in 7.3.

### F09 (P2) Five Lean-named targets are one-step corollaries

- `irreducible_of_brauer` (`Suggested.lean:230`): one `exact` from `card_outer_roots_brauer` and
  the pinned `Polynomial.Monic.irreducible_of_card_outer_roots_eq_one` (checked in
  `scratch_poly/work/prereview/IrreducibilityCriteriaAndPrimeDivisors/probe.lean`).
- `irreducible_X_pow_add_C_mul_X_pow_add_C_iff` (`:343`): the conjunction of 4.1 and 4.2.
- `infinite_primeDivisors` (`:405`): the singleton case of
  `infinite_setOf_forall_mem_primeDivisors`, closed by `simpa` in the probe.
- `exists_map_eq_factorial_smul` (`:359`) and `dvd_values_iff_dvd_coeffs` (`:366`): short
  consequences of ClassicalArithmeticCompletion 3.43 with the pinned
  `TauCeti.factorial_smul_ringChoose_X_eq_descPochhammer`; 3.43 already has the Check "the
  leading coefficient of a degree-`n` element lies in `(1/n!)ℤ`".

Fix: state them as prose corollaries, or prove them in `Suggested.lean` as API.

### F10 (P2) A nearby owner with the same declaration name is not named in Scope

MixedHodgeModulesAndIrregularHodgeTheory (main, `README.md:989`) owns `newtonPolytope` of a
Laurent polynomial as `conv({0} ∪ supp φ)` on `LaurentRing`; Tau Ceti main has it as
`TauCeti.LaurentRing.newtonPolytope` (`TauCeti/Algebra/MvPolynomial/Laurent/NewtonPolytope.lean`),
and KloostermanMomentsAndPotentialAutomorphy uses it. Layer 1.4 of the draft defines
`AddMonoidAlgebra.newtonPolytope` on the same ring without the origin. The two sets differ, and
Ostrowski's equality fails for the other convention (`x · x⁻¹ = 1`: `[0,1] + [−1,0] ≠ {0}`).
NonnegativePolynomialsAndSumsOfSquares names this border in its Scope; the draft does not.
`body.md`'s post-pin list also omits the Laurent file.

Fix: one sentence in *Scope and ownership* naming that roadmap and the difference, and one line in
`body.md`.

## Small corrections

- C01. 4.1: Prasolov, p. 63, prints the exceptional factor with exponents `m`, `n`; the correct
  exponents are `m₁ = m/gcd`, `n₁ = n/gcd` as the draft has
  (`x¹⁰ + x² − 1 = (x⁴ − x² + 1)(x⁶ + x⁴ − 1)`; the printed form fails in 8 cases with `n ≤ 26`).
  Prasolov also assumes `n ≥ 2m`. Say that the statement deviates from the print in both respects.
- C02. 4.2 route, exceptional case: it omits that the roots on the unit circle are simple
  (Prasolov, Theorem 2.3.4, p. 63) and the mirror-product lemma. The cofactor is not a unit
  trinomial, so `Polynomial.IsUnitTrinomial.irreducible_of_coprime'` does not apply to it.
- C03. 3.2 route says "Follows Pólya–Szegő". For the plus sign they evaluate at a half-integer
  (solution 122, p. 326), and the squares step is `1 = (g − P)(g + P)` (p. 327); the route's
  wording of both differs.
- C04. `infinite_setOf_forall_mem_primeDivisors` (`Suggested.lean:412`): the set is not
  restricted to primes. For the empty family it is all of `ℕ`, while `README.md:528` says "every
  prime is a common prime divisor". Add `p.Prime ∧` (lean-POLY at `ee86ee8` has it).
- C05. `newtonPolytope_add_subset` (`Suggested.lean:102`) carries an unused `[DecidableEq σ]`.
- C06. `exists_monic_resolvent` (`:485`): say in the route where `[IsIntegrallyClosed A]` is
  used. The coefficients of `R` are integer polynomials in those of the monic `F` by symmetric
  functions, which needs no integral closure; if it is needed only for "no root in the fraction
  field implies no root in `A`", say so, otherwise drop it.
- C07. 2.1 *Needs* lists `Polynomial.Monic.exists_mem_roots_one_le_norm`, which the route does not
  use; it uses the product of the roots (`Polynomial.Splits.coeff_zero_eq_prod_roots_of_monic`).
  The root-location locator should be "proof of Theorem 2.2.7, p. 58".
- C08. 2.2 "*Needs:* 2.1" has no use in the route; 3.2 "*Needs:* 3.1 (for orientation only)" is
  not a dependency. Remove both.
- C09. Summary: Theorem 46 needs "each `F_j` involves some `x`" (Schinzel's Theorem 46 as printed
  on p. 298 omits it; Definition 21 has it); "primes without roots" needs monic and integral.
- C10. `README.md:824–825` "a valuation that is not at the pin" points at post-pin material.
  Write "a `p`-adic valuation on `ℚ` defined there".
- C11. Schur Checks: "501 subsets of size at most 7" are the nonempty ones (502 with `∅`); the
  counts `126` and `119` are sizes 1–6 and 1–5 and should say so.
- C12. 6.1: Pólya–Szegő define prime divisors with `n ≥ 0`; the draft uses `n ∈ ℤ`. Say so.
- C13. 5.2 Check "`(x² + 1)/(x + 1)` is an integer only at `−3, −2, 0, 1`": `RatFunc.eval` returns
  `0` at the pole `−1`, so in Lean the hypothesis also holds there. Say that the junk value is
  harmless for the theorem, or exclude the pole in the Check.
- C14. `body.md`: "instead of Lang–Weil" is misleading; IG.2.5's count itself needs Lang–Weil
  (from SieveMethods 5.4). Say that the estimate is consumed through IG.2.5.
- C15. `Suggested.lean` docstring of Schur's example adds "no rational root", which the statement
  does not assert.
- C16. 2.3 lists the ClassicalArithmeticCompletion sections without 3.1, which *Scope* names.
- C17. The remark on Pólya–Szegő solution 100 (p. 323) is over `ℚ`; the README attaches it to
  number fields.

## Format notes

- N01. `Suggested.lean` opens with `module` and `public import` (lines 1–30) and ends with a
  `#check` catalogue (lines 530–544 and following) that includes core types and is the only use
  of the six Tau Ceti imports. `ROADMAP-LESSONS.md` (2026-12-07) asks for `import Mathlib` first,
  no module header, no closing `#check` catalogue; `brief-draft.md` prescribes the module header.
  See Questions.
- N02. Coleman's paper is cited by title only and was not available; the route of 3.3 must then
  be self-contained (see F04). References should give edition and printing (Prasolov's page
  numbers are those of the 2004 English edition; ClassicalArithmeticCompletion cites the Russian
  numbering).
- N03. Lines are within 100 characters in `README.md` and `Suggested.lean`; `metadata.toml` has
  only `topic = "math.NT"`; no PR number occurs in the README; no code span is broken across
  lines; every Lean name in a README code span occurs in `Suggested.lean` (the qualified
  `MvPolynomial.` and `AddMonoidAlgebra.` forms through their namespaces).
- N04. `body.md` counts are right: 51 theorems, 43 `sorry`, 8 proved, 7 definitions.

## Questions

- Q1. Should InverseGaloisAndArithmeticFundamentalGroups own the integral form of Hilbert's
  theorem over a number field, with this roadmap consuming it, or does the descent stay here as
  decided? F07 assumes the decision stands.
- Q2. With `MvPolynomial.newtonPolytope` on main under NonnegativePolynomialsAndSumsOfSquares 1.2,
  does this roadmap still "own the Newton polytope over a commutative semiring", or only the
  product theorems on it? F02 assumes the latter.
- Q3. Which house form of `Suggested.lean` applies (N01)?

## Source issues

- Prasolov, Theorem 5.1.6, pp. 190–191: the statement prints a union where the proof gives the
  intersection (confirmed on the page image). The draft states the intersection and says so.
- Prasolov, p. 63: exponents of the exceptional trinomial factor (C01).
- Prasolov, Example 2.1.6, p. 51: the Eisenstein argument fails for composite `n` (F05).
- Schinzel, Theorem 46, p. 298: omits `F_j ∉ K[t]` (C09).
- Verified locators: Prasolov 2.2.6 p. 57, 2.2.7 p. 58, 2.2.8 and its Lemma p. 58, Lemma 2.3.2
  p. 62, 2.3.5 pp. 63–64, the remark on Perron's trinomials p. 64, 2.4.1 p. 65, 3.2.1 p. 85,
  3.2.2 p. 86; Pólya–Szegő VIII 85, 86 p. 129; 93, 98 p. 130; 100–102, 108 p. 131; 118 p. 132;
  121–126 p. 133; solutions 100 p. 323, 121–123 pp. 326–327; Schinzel Definition 9 p. 88,
  Theorem 18 and Corollary 3 p. 89, Corollary 5 p. 90, §1.9 Lemma 1 p. 75, Lemma 2 p. 77, §4.4
  Lemma 1 p. 298, Lemma 2 p. 299, proof of Theorem 46 pp. 300–301.
- Not verified: Mignotte–Ştefănescu, Propositions 1.8.6 (p. 62) and 1.8.7 (p. 63); Coleman.

## What was checked

- Compilation of `Suggested.lean` at the pins (43 `sorry` warnings only), and a copy with
  `pp.numericTypes`: every statement elaborates as intended, including the placement of `+ 1`
  after `∏` and the casts in Osada's bound.
- Probes at the pin: Brauer and `infinite_primeDivisors` as one-step corollaries; the empty
  family in C04.
- Numerical tests of every headline (ranges in F01), of the README's printed numbers, and of the
  negative controls.
- Pinned signatures of every cited Tau Ceti and Mathlib declaration; all exist at the pin.
- Tau Ceti main `92cc747` searched by declaration name and by file for every headline (F02).
- The five supplier roadmaps on main: every cited section exists; content compared for
  ClassicalArithmeticCompletion 3.43, IG.2.4, IG.2.5, NewtonPolygons 6.1,
  NonnegativePolynomialsAndSumsOfSquares 1.2.
- Ownership: roadmaps on main by keyword; the titles of the 383 open PRs, and the diffs of #986,
  #717 and #3453 by keyword. No overlap found; #986 leaves Hilbert irreducibility outside.
- Sources in `References/` at the pages listed above.
- lean-POLY at `ee86ee8`: the cited modules exist and the statements compared (C04).
- Form: line lengths, code spans, counts in `body.md`, status words.

## Response to pre-review

Every item was checked again before it was acted on. `Suggested.lean` now has 48 theorems, 39
`sorry`, 9 proved statements, 6 owned definitions and 2 local copies; it compiles at the pins
with only `sorry` warnings.

- F01: fixed. No reference to the notes remains. Every sampled Check is replaced by an exhaustive
  range that the Check names, recomputed with exact arithmetic (`python3 -I`); the 1.2 Check now
  reports the direction space and the count of pairs whose dimensions do not add.
- F02: fixed as follows. The four lemmas (emptiness, monomial, convexity, compactness) carry no
  Lean name and are named in *Scope* as not targets. `exponentVector` and
  `MvPolynomial.newtonPolytope` stay in `Suggested.lean` as local definitions with the bodies of
  Tau Ceti main, described in the README as the definitions of
  NonnegativePolynomialsAndSumsOfSquares 1.2 that the statements use; `body.md` names the
  declarations of main and says the local definitions are replaced when the pin advances. For
  the owner to confirm (Q2).
- F03: fixed in the Summary, the 1.2 bullet, its Check, the docstring and `body.md`: the
  direction space of `C(fg)` is the sum of the direction spaces; a Check `f = g = 1 + x` shows
  that the dimension is not additive.
- F04: fixed. 3.3 no longer cites NewtonPolygons 6.1 or `den_dvd_natDegree_of_dvd`. It owns
  Coleman's lemma (`exists_eq_of_mem_newtonSlopes_expTrunc`) and proves
  `Polynomial.den_dvd_count_newtonSlopes` from two pinned face lemmas; the route gives the
  valuation (pinned `PseudoUniformizer.addValuation` on `ℚ_p`), the polygon, the denominators and
  the count of slopes. The claim "no real `p`-adic valuation at the pin" is refined: the pin has
  no `padicRealValuation`, but it has the valuation of a uniformizer and its `p`-adic
  identification.
- F05: fixed. Schur's products cite Prasolov, Problem 2.6, p. 74; Example 2.1.6, p. 51, is cited
  for the statement of the truncated exponential, with the remark that its Eisenstein argument
  covers prime `n` only. Mignotte–Ştefănescu 1.8.6 (p. 62, `n ≥ 2`) and 1.8.7 (p. 63, `n ≥ 6`)
  were read and are cited with their ranges.
- F06: fixed. The route of 2.2 contains the unit-circle argument (equality in the triangle
  inequality forces `w = 1`, and `f(1) < 0`), and the counting estimate on `|z| = R`,
  `1 < R ≤ 3/2`; the locator reads "proof of Theorem 2.2.6, completed on the unit circle".
- F07: fixed. 7.2 owns `MvPolynomial.exists_irreducible_map_eval` (irreducible specialization at
  an integer point over a number field). The route credits IG.2.5 only with its two statements,
  with their hypotheses (`r ≥ 1`, `N ≥ 2`), derives irreducibility over `ℚ` from the full group,
  and gives the descent to `K` by a norm polynomial and a degree count. IG.2.4 is no longer a
  supplier of a route.
- F08: fixed. 7.3 cites Schinzel, §1.8, Theorem 15, p. 71. 7.4 states the reduction of several
  variables to one as Schinzel's §1.9 Lemma 1 does, as a prose step with its inputs (the pinned
  Kronecker file), with the counterexample `x₂ − x₁²`; the nonvanishing on a class is a second
  prose step with its route.
- F09: fixed, after a one-tactic probe of every `sorry` (none closes). `irreducible_of_osada`,
  `irreducible_of_brauer` and `infinite_primeDivisors` are proved from targets; the equivalence
  form of Ljunggren's theorem and the two statements of 5.1 that are one step from
  ClassicalArithmeticCompletion 3.43 are prose corollaries without Lean names.
- F10: fixed. *Scope* names MixedHodgeModulesAndIrregularHodgeTheory 10.4 and the difference
  (origin adjoined there, not here), with a Check `x · x⁻¹ = 1` in 1.4.
- C01–C03, C07–C13, C15–C17: fixed as proposed. C01: the README states both deviations from the
  print; the printed factor fails in 11 of the 98 exceptional cases with `n ≤ 30` (recomputed).
- C04: fixed, `p.Prime ∧` added. C05: fixed, `[DecidableEq σ]` removed.
- C06: fixed by dropping `[IsIntegrallyClosed A]`; the route does not use it and says so.
- C14: fixed in `body.md`: the Lang–Weil estimate is consumed through IG.2.5.
- N01: fixed in the house form of the addendum: `import Mathlib` first, three Tau Ceti modules
  that a statement or a proof uses, no module header, no closing `#check` catalogue. Mathlib
  route tools are `#check`ed once after the statements that use them; Tau Ceti tools of modules
  that are not imported are named with their file in the docstring and were checked in a
  separate compilation.
- N02: fixed: editions in *References*; Coleman by title, with the argument written out.
- N03, N04: counts and form rechecked after the changes.
- Added beyond the review: ArithmeticDynamics 6.17 on main is Schur's theorem for one integer
  polynomial; 6.2 consumes it. `expTrunc` is the truncation of Mathlib's exponential series
  (`expTrunc_eq_trunc_exp`, proved). `exponentVector` is also absent at the pin and is a second
  local definition.
- Q1–Q3: not decided here; left to the owner.

## Third revision

- Owner decision: the owned definition `expTrunc` is retired in favour of Mathlib. The definition
  and the lemmas `expTrunc_zero` and `expTrunc_eq_trunc_exp` are removed; the statements of 3.3
  use `PowerSeries.trunc (n + 1) (PowerSeries.exp ℚ)` directly, under the names
  `PowerSeries.exists_eq_of_mem_newtonSlopes_trunc_exp`,
  `PowerSeries.pow_dvd_natDegree_of_dvd_trunc_exp` and `PowerSeries.irreducible_trunc_exp`.
  Index convention checked in Lean at the pin (`PowerSeries.trunc m` keeps degrees `< m`; the
  indices `0`, `1`, `2`, `3` give `0`, `1`, `1 + x`, `1 + x + x²/2` over `ℚ`). Counts: 46
  Lean-named theorems, 39 admitted, 7 proved, 5 owned definitions, 2 local copies.
