Second pre-review (independent, bot format) of the draft `CyclotomicPolynomialsAndMahlerMeasure`,
2026-12-08.

Verdict: CHANGES NEEDED

Reviewed: `~/lean-POLY/Roadmaps/CyclotomicPolynomialsAndMahlerMeasure/` (README.md 865 lines,
Suggested.lean 505 lines, metadata.toml, body.md) against Mathlib `1b1ccf4`, Tau Ceti `2fd255d`
(pin), Tau Ceti `origin/main` `f98bd9c` (2026-12-07, newest local main ref), roadmap
`upstream/main` `77d86a9` (2026-12-08, 952 entries) and the 405 open PRs of
`scratch_poly/open-prs.tsv`. `prereview.md` was read after the findings below were formed.

**Summary.** No Lean-named statement was found false, and none of the 25 `sorry` closes by a
one-tactic probe. No target or owned definition has a counterpart in Mathlib at the pin, on Tau
Ceti main, in a roadmap on main or in an open PR, beyond the neighbour already named in Scope
(CurvesOverFiniteFields 1.1, see Questions). Two changes are needed before filing, both about
ownership wording: "Beyond this roadmap" offers as future work two results that
ClassicalArithmeticCompletion owns on main, and the module docstring of `Suggested.lean` still
lists the radical rule among the README's targets, which the fix of the first pre-review took
out everywhere else. The rest is `*Needs:*` lines, the word "proved" for four statements that
depend on `sorryAx`, and small form. There are 2 findings, 7 small corrections, 4 format notes.

## Findings

1. **F01** (P2) "Beyond this roadmap" lists results that ClassicalArithmeticCompletion owns

   README lines 817–818: "**The Schinzel–Zassenhaus problem** (Prasolov, Theorem 4.5.6, p. 176)
   and the lower bounds for the house of an algebraic integer." On `upstream/main`,
   ClassicalArithmeticCompletion 6.75 is "Dimitrov's theorem: the Schinzel–Zassenhaus conjecture"
   (acceptance statement `SmallHeight.schinzel_zassenhaus`: a monic irreducible non-cyclotomic
   `P ∈ ℤ[X]` of degree `n > 1` has a root of modulus `≥ 2^{1/(4n)}`), and its 6.49 is
   "Dobrowolski's house bound `⌈α⌉ > 1 + 1/(4ed²)`". Both are lower bounds for the house of an
   algebraic integer that is not a root of unity, and 6.75 is stronger than Prasolov's
   Theorem 4.5.6(a) (`max |αᵢ| > 1 + 4^{−s−2}`). *Not owned here* (lines 722–725) lists eight
   sections of that roadmap and omits these two. A reader of the README is told that the subject
   has no owner.

   Smallest fix: move the item to *Not owned here* ("the Schinzel–Zassenhaus conjecture and
   Dobrowolski's bound for the house are [ClassicalArithmeticCompletion] 6.75 and 6.49"), add 6.49
   and 6.75 to the contract line 801 and to body.md line 23. What stays beyond, if wanted, is the
   part of Theorem 4.5.6 that has no owner: (b), the quantitative form of 5.3
   (`max |βᵢ| > 2 + 4^{−2n−3}` for a totally real algebraic integer `β ≠ 2 cos(rπ)`), read on
   p. 176.

2. **F02** (P2) `Suggested.lean` still calls the radical rule a target

   Module docstring, lines 45–46: "The README's other targets are stated there in prose, each
   because it is a short step from a Lean-named statement or from a supplier: the radical rule (a
   step of the route of 3.2); …". README line 715 says the opposite: "The radical rule
   `Φₙ(x) = Φ_r(x^{n/r})` is a step of the route of 3.2 and not a target", and body.md line 44
   lists five prose targets without it. The rule was demoted in the first round (F01 there)
   because Tau Ceti main proves a more general statement
   (`TauCeti.cyclotomic_expand_eq_cyclotomic_of_primeFactors_subset`, verified on `f98bd9c`,
   `TauCeti/RingTheory/Polynomial/Cyclotomic/Expand.lean:37`). The response says the demotion is
   complete; in the docstring it is not, so a filed file claims as a target something main has.

   Smallest fix: delete "the radical rule (a step of the route of 3.2);" from the list, leaving
   the five prose targets of body.md.

## Small corrections (non-blocking)

1. **C01** Four statements are called "proved" but depend on `sorryAx`

   `#print axioms` at the pins: `Polynomial.discr_cyclotomic`,
   `Polynomial.discr_cyclotomic_mul_prod_primeFactors`, `Polynomial.coeff_cyclotomic_mem_of_lt_105`
   and `MvPolynomial.mahlerMeasure_mul` depend on `[propext, sorryAx, Classical.choice,
   Quot.sound]`; the other seven proved statements do not. The README Convention (lines 74–75)
   says a statement marked "proved in `Suggested.lean`" "carries its proof there"; lines 116, 121,
   244, 588 use "proved … from", the module docstring (lines 34, 39) says "Eleven statements are
   proved here" and "Corollaries proved from admitted headlines", body.md lines 28 and 49 count
   "11 proved". Call these four "derived" (derived in `Suggested.lean` from 2.1, 3.2, 6.3), count
   "7 proved, 4 derived", and adjust the Convention.

2. **C02** `*Needs:*` and `### Dependencies` lines miss sections that displayed consequences use

   - 3.4 (line 257) needs no section, but line 268 displays "With 3.3, `105` is the least `n` …".
     Add 3.3; line 278 says "3.4 needs only the suppliers".
   - 4.3 (line 332) needs 4.2, but lines 344–345 display "With 4.1 this makes the coefficients …
     unbounded below". Add 4.1; line 379.
   - 5.4 (line 464) needs only Mathlib, but lines 480–481 display "With 5.3 this characterizes …".
     Add 5.3; line 492.
   - 6.5 (line 635) lists 6.3, which only the closing remark of the route uses ("In one variable
     both inequalities are Mathlib's …, by 6.3"), and omits 6.4: the induction "on the variables"
     is stated for `Option τ` (6.2), and passing from a finite type `σ` to `Option τ` is the
     invariance of `m` under a bijective renaming (`MvPolynomial.logMahlerMeasure_rename`).
   - 6.6 (line 676) lists 6.2 only; the same induction needs 6.4, and the base case uses the
     value `m(c) = log |c|` with no variables (6.1). Line 695 repeats both.

3. **C03** The splitting used by 6.2 has a Mathlib tool that is not named

   The route of 6.2 (lines 567–568) applies Fubini on `[0, 1]^{Option τ} ≃ [0, 1] × [0, 1]^τ`.
   The tools named for splitting a coordinate are `MeasureTheory.measurePreserving_piFinSuccAbove`
   (6.1, for `Fin (n + 1)`) and `MeasureTheory.integral_prod`. For `Option τ` the pinned Mathlib
   has `MeasurableEquiv.piOptionEquivProd` and `MeasureTheory.Measure.pi_map_piOptionEquivProd`
   (`Mathlib/MeasureTheory/Constructions/Pi.lean:449`). Name it in the `*Needs:*` of 6.2 with a
   `#check`, or say that the step is owned.

4. **C04** The list of ClassicalArithmeticCompletion sections does not match its topics

   Lines 722–725 pair seven topics with "6.5, 6.48, 6.59, 6.60, 6.63, 6.70 and 6.73". On main:
   6.5 Lehmer's number; 6.48 the smallest Pisot number; 6.59 "Lehmer's number is a Salem number";
   6.60 Dobrowolski; 6.63 integrality; 6.70 Smyth; 6.73 Siegel. "Salem numbers" is 6.2, which is
   not listed, and "Lehmer's problem" has no section there (it is an open problem). The Summary
   (line 33) also says "Lehmer's problem … by [ClassicalArithmeticCompletion]". Write "Lehmer's
   number (6.5, 6.59), Salem numbers (6.2), …" and drop "Lehmer's problem" or say "Lehmer's
   number"; carry the change to lines 801 and body.md line 23.

5. **C05** The Summary's unboundedness has no Lean statement

   Line 9: "Schur's theorem makes the coefficients unbounded". It is statable at the pins
   (`∀ B : ℕ, ∃ n i, B < |(cyclotomic n ℤ).coeff i|`) and follows from
   `Polynomial.exists_coeff_cyclotomic_eq` at `z = B + 1` in two lines; lean-POLY has it as
   `exists_lt_abs_coeff_cyclotomic`. The lesson of 2026-12-07 is that a headline named in the
   Summary is in `Suggested.lean` when statable. Add it as a derived corollary of 4.4, or reword
   the Summary so that it names only 4.3.

6. **C06** The route of 4.2 does not say how the Mathlib product formula is used

   `Polynomial.cyclotomic_eq_prod_X_pow_sub_one_pow_moebius` at the pin is an identity in
   `RatFunc R` over a domain, with factors `X ^ d − 1` over `n.divisorsAntidiagonal`. The route
   (lines 312–316) starts from `Φₙ = ∏ (1 − x^d)^{μ(n/d)}` "as power series". The passage (the
   sign change, legitimate because `∑ μ = 0` for `n > 1`, and the transfer from rational functions
   to power series, where `1 − x^d` is a unit) is the owned step; one sentence saying so is
   enough.

7. **C07** body.md, "No roadmap on main consumes this one" (line 14)

   True for citations, but HypergeometricMotives on main uses the numbers this roadmap computes:
   its Conventions (line 105) and §5.8 define the determinant discriminant with
   `Π_B := ∏_{v ∈ B} Polynomial.discr (Φ_v)`. It is a neighbour with a common boundary; name it in
   body.md (and see Questions).

## Format notes (non-blocking)

1. **N01** Check bullets with more than one fact remain: line 134 (six discriminants), line 251
   (`n = 0` and `n = 1`), line 300 (`t = 0` and `t = 1`), line 455 (`β = 2` and `β = 0`).

2. **N02** Layer 2 is "discriminants and resultants" in the README (line 104) and "discriminants
   and the sign of resultants" in `Suggested.lean` (line 95).

3. **N03** `Suggested.lean` line 243 cites "Exercise 19(b)", README lines 309–310 "Exercise 19"
   for the same statement (4.2). (b) is right for 4.2; 4.3 uses (b) as well.

4. **N04** Contract entries with no `*Needs:*` line: `MvPolynomial.degreeOf` (statement of 6.5),
   `torusMap` (lemma of 6.1), `Polynomial.discr`, `Polynomial.resultant`, `Real.circleAverage`.
   They are definitions the statements use; add them to the `*Needs:*` lines or leave as is.

## Questions

- **5.1 beside CurvesOverFiniteFields 1.1** (left to the owner in the first round, still the one
  ownership risk). The neighbour's API line states the unit-circle equivalence with Kronecker's
  name, and README lines 719–721 say that the two hypotheses "are equivalent for a monic integer
  polynomial by the first step of the route of 5.1". An upstream reviewer who reads that sentence
  with the lesson "restating a sibling's result in another form counts as owning it" may call
  5.1 a duplicate. What 5.1 has that the neighbour lacks is a Lean statement at the pin (the
  predicate `TauCeti.IsWeilPolynomial` is post-pin), the multiset of indices, and its two
  consumers 5.2 and 5.3. If 5.1 stays, say that in *Not owned here* in place of the equivalence
  sentence, or keep both.
- **HypergeometricMotives** (C07): should Scope name it as a consumer of 2.1?
- **ChowFormsAndHeightsOfSubvarieties 6.1 / SlopesOfHermitianVectorBundles 6.6** (first round):
  both define spherical Mahler measures and mention the torus average only in Checks ("the
  sphere, not the torus"); neither defines the torus measure. Not an owner; naming them is
  optional.

## Source issues

- **Gap** in Stewart, Exercise 21.9, p. 264: "If `m` is odd, prove that `Φ₂ₘ(t) = Φₘ(−t)`" is
  false for `m = 1`. The draft has `1 < n`, as Prasolov, Theorem 3.3.1, p. 90.
- **Restriction** in Prasolov, §3.3.5, p. 94: the sign `(−1)^{φ(n)/2}` is derived from "`Φₙ` has
  no real roots", so for `n ≥ 3`. The draft's `n = 0, 1, 2` are its own, with truncated `φ(n)/2`
  (Conventions; checked: value `1` in all three).
- **Gap** in Brunault–Zudilin, p. 8: "`M(P) = 1` only if `P` is monic … (hence is a product of a
  monomial `xⁿ` and a cyclotomic polynomial)" omits the sign and says "a cyclotomic polynomial"
  for a product of them. The draft has `ε = ±1` and a multiset.
- Prasolov, Theorem 4.5.4(a), p. 175, is the statement for an algebraic integer; the polynomial
  form of 5.1 is Borwein, p. 43 ("exactly the monic polynomials in `ℤ[z]` that have all their
  roots of modulus at most 1", with powers of `z`). Both are cited; the first is an adaptation.
- Bourbaki, Exercise 19(a), p. A.V.165, obtains the primes from the prime number theorem;
  Prasolov, p. 96, and the draft use Chebyshev's bound.

<details><summary>What was checked</summary>

**Compilation.** `scratch_poly/compile.sh` on Suggested.lean: 25 `sorry` warnings and the `#check`
output, nothing else. 36 theorems, 25 `sorry`, 3 definitions, as body.md says; by layer 1, 2, 2,
4, 4, 12.

**One-tactic probes.** Every `sorry` replaced by a tactic that tries `rfl`, `simp`, `decide`,
`omega`, `ring`, `norm_num`, `positivity`, `simp_all`, `aesop`, `exact?`, `simp` with the three
definitions unfolded, and `grind`: 19 statements, none closes. For the six where a timeout stopped
the loop (`cyclotomic_two_mul_of_odd`, `mahlerMeasure_eq_one_iff`,
`volume_setOf_eval_torusPoint_eq_zero`, `logMahlerMeasure_eq_integral_logMahlerMeasure`,
`logMahlerMeasure_mul`, `logMahlerMeasure_rename`) each tactic was run separately: none closes;
`exact?` fails once and times out five times at 400000 heartbeats.

**Elaboration** (`pp.numericTypes`): `(1 : ℤ) - ↑s.card`, `(2 : ℤ) - ↑s.card`, `M - (2 : ℕ)` (safe,
`M ≥ 2`), `p - (1 : ℕ)` (safe, `p` prime), `↑(n ^ φ / ∏ …)` a cast of a natural quotient,
`(2 : ℝ) ^ ∑ i, degreeOf i P`, `∏ i, ↑(choose …)`, `((1 : ℤ[X]) - ∑ p ∈ s, X ^ p).coeff k`; no
big operator absorbs a trailing term. Definitions have bodies. `#print axioms` as in C01.

**Statements, degenerate cases** (by hand and `python3 -I`, scratch `chk.py`): 1.1 at `n = 1, 2`
(fail, as the Checks say) and all odd `n` to `399`; 2.1 at `n = 0, 1, 2` (`discr_C`,
`discr_of_degree_eq_one` give `1`) and the six listed values; 2.2 at `g = 0` and constants;
3.2 by the six shapes of the radical (`1, 2, p, 2p, pq, 2pq`) and all `2586` values `n < 3000`;
4.1 at `t = 0, 1, 2`; 4.2 and 4.3 at `s = {2}`, `s = {p}` with arbitrary `M`, the sign of the
Möbius product for odd `t`, the five named sets, and the two controls (`{7, 11, 13, 17}`,
`{3, 5, 11}`); no admissible set with `t ≥ 3` contains `2`, so `M − 2` and the parity argument of
4.4 are safe, and `M ≤ φ(∏ s)`; 5.1 and 5.2 at `f = 1`, `f = 0`, `±1`; 5.3 without integrality
(vacuous hypothesis, so the control at `β = 1/2` fails as claimed); Layer 6 at `P = 0`, no
variables, a slice of lower degree, `ν` outside the support, `aᵢ = 0`, a non-injective renaming.
The route of 3.1 was verified symbolically (`rp + sq + p + q = pq + 1`, disjoint supports) and
at `p = 3`, `q = 5`.

**Numbers recomputed.** `Φ₁₅`, `Φ₁₀₅` (degree `48`, `−2` at `7` and `41` only, `−1` at `5`),
`Φ₁₆₅` (`−1` at `11`, `2` at `16`), `Φ₂₁₀` (`2` at `7`), `Φ₃₈₅` (range `−3 … 2`), range `−4 … 5`
for `n < 2000`, first exceptions `105, 165, 195`, `10·12·16·18·22 = 760320`, `1184 = 37·32`,
the 13 primes of `(64, 128]`, `−1.01395…`, `4π² log 2 = 27.364…`, `0.3230659 + log 2 = 1.01621`,
`(2/π) G = 0.58312`, `e^{0.58312} = 1.7916`, `e^{0.32307} = 1.3813`, the four values `log 2`,
`log 3`, `log(1/2)` of 6.2–6.6 by Jensen's formula, the minimal polynomials of `2 cos(2π/9)`,
`2 cos(3π/10)`, `2 cos(π/6)`, `2 cos(2π/7)`. All agree with the README.

**Sources read in the PDF.** Prasolov pp. 90, 93–97, 174–176; Stewart p. 264; Lang p. 281;
Bourbaki p. A.V.165; Brunault–Zudilin pp. 8, 30–33, 35–37, 101; Borwein pp. 15, 43. Every locator
of the README matches in number, printed page and content, with the notes under Source issues.

**Owners, by content.** Mathlib `1b1ccf4` (and, for duplicates only, the local `fc4f59e`):
`cyclotomic (2 * `, `comp (-X)`, `discr` with `cyclotomic`, `mahlerMeasure` (both files),
`two_mul_cos`, `MvPolynomial` with Mahler. Tau Ceti at the pin and on `origin/main` `f98bd9c`: all
651 declarations of `TauCeti/RingTheory/Polynomial/Cyclotomic/` on main, every line with
`cyclotomic` (6780) or `mahler` (1611) filtered for the doubling rule, discriminants, resultants,
coefficients, products of cyclotomic polynomials, Weil polynomials, torus points and `MvPolynomial`;
result: nothing beyond the six post-pin declarations of body.md, whose names, namespaces and paths
were verified. Roadmaps on main: the 12 READMEs that mention the Mahler measure were read at the
hits, and the READMEs were searched for `Φ₁₀₅`, `Φ_{pq}`, `Φ₂ₙ`, `Disc(Φ`, `Res(Φ`, `[−2, 2]` with
conjugates, logarithmic or multivariate Mahler measures, Smyth, Boyd–Lawton; result: F01, C04,
C07 and the Questions. The cited supplier sections exist with the cited content
(HabiroCyclotomicCompletions 4.1, CurvesOverFiniteFields 1.1, ClassicalArithmeticCompletion 6.5,
6.16, 6.48, 6.59, 6.60, 6.63, 6.70, 6.73, DiophantineApproximationAndTranscendence 0.2,
HeightsAndUnits 1.3) and the five links resolve. Open PRs: 405 titles; the READMEs of #986, #4688,
#3502, #3488 and #4359 were read through the API and searched; nothing on this ground. Sibling
drafts of the family: no overlap.

**Tau Ceti suppliers at the pin.** `Algebra.discr_powerBasis_eq_minpoly_discr`
(`Discriminant.lean:838`, a power basis of a field extension), `TauCeti.cyclotomicCoeffs` and
`TauCeti.ofCoeffList_reverse_cyclotomicCoeffs`, `MvPolynomial.measure_pi_setOfPred_eval_eq_zero`
(`MvPolynomialZeroLocus.lean:109`, domain with measurable singletons, σ-finite measures without
atoms), `TauCeti.mahlerMeasure_eq_one_iff` (`MahlerMeasure.lean:158`): all exist with the content
the contracts give. Mathlib tools: the signatures of `Chebyshev.pi_ge`,
`cyclotomic_dvd_of_mahlerMeasure_eq_one` (gives `0 < n`), `resultant_eq_prod_eval` (needs
`f.Splits`), `IsCyclotomicExtension.Rat.discr` were read against the routes.

**Fixes of the first pre-review.** Each claimed fix was looked up in the head: all are applied
except the docstring clause of F02; N03 partly (N01 here).

**Form.** Lines ≤ 100 in README and Suggested.lean; no odd backtick count on any line; every
Lean-like code span of the README occurs in Suggested.lean; every `#check` name occurs in the
README; every `*Needs:*` name is in the contracts; no status word, PR number, "(script)" or
reference to `notes` in README, Suggested.lean or body.md; `metadata.toml` has only `topic`;
house form of Suggested.lean (first line `import Mathlib`, one Tau Ceti import used by a proof,
`#check` lines under `--` comments, none twice); References name the editions.

**Prior formalization.** At lean-POLY `ee86ee8` the five files have no `sorry` and the fourteen
declarations sampled exist in the files named.

**Not verified.** Contents of open PRs other than the five named. The proof routes were read for
soundness, not formalized.

</details>

## Response to pre-review 2

Head after this round: 37 theorems, 24 `sorry` (by layer 1, 2, 2, 4, 3, 12), 8 proved without
`sorry`, 5 derived from admitted targets, 3 owned definitions; `final-check.sh` reports
`sorry=24 errors=0 otherwarn=0`, no long line, no status word, no reference to notes.

**F01.** Corrected. The Schinzel–Zassenhaus item left *Beyond this roadmap*; *Not owned here*
names ClassicalArithmeticCompletion 6.49 and 6.75 (titles checked on `upstream/main`), and the
contract line and body.md list them. *Beyond* keeps Prasolov's Theorem 4.5.6(b), read on p. 176.

**F02.** Corrected. The clause on the radical rule is deleted from the module docstring.

**C01.** Corrected. The four statements (five with C05) are "derived in `Suggested.lean`"; the
Convention defines "proved" (no `sorry`) and "derived" (rests on the admitted target named);
docstrings, module docstring and body.md count 8 proved and 5 derived. `#print axioms` confirms
that the lemma added in 5.1 is free of `sorryAx`.

**C02.** Corrected. 3.4 names 3.3 and 5.4 names 5.3 for their closing remarks; 6.5 needs 6.1–6.4
and 6.6 needs 6.1, 6.2, 6.4, with the renaming step said in both routes; the Dependencies lines
follow. For 4.3 the displayed consequence was removed instead (see C05).

**C03.** Corrected. `MeasureTheory.Measure.pi_map_piOptionEquivProd` is in the `*Needs:*` and
route of 6.2, in the contracts and under a `#check`.

**C04.** Corrected. Lehmer's number (6.5, 6.59), Salem numbers (6.2), `θ₀` (6.48), Dobrowolski
(6.60), integrality (6.63), Smyth (6.70), Siegel (6.73), Weil height (6.16); "Lehmer's problem"
is gone from the Summary and Scope; contract and body.md follow.

**C05.** Corrected. `Polynomial.exists_lt_abs_coeff_cyclotomic` (for every integer `B`) is a
derived corollary of 4.4; the prose remark after 4.3 is removed and the prose-target lists no
longer carry the unboundedness.

**C06.** Corrected. The route of 4.2 says that Mathlib's formula lives in the rational functions
over a domain with factors `x^d − 1`, and that the sign change and the passage to power series
are the owned step.

**C07.** Corrected in body.md: HypergeometricMotives is named as a neighbour (its determinant
discriminant uses `Polynomial.discr (Φ_v)`). Whether the README's Scope names it too is left to
the owner (see below).

**N01.** Corrected: the four bullets are split, one fact each.
**N02.** Corrected: "Layer 2: discriminants and resultants" in both files.
**N03.** Corrected: "Exercise 19(b)" in 4.2, 4.3, References and body.md (read on p. A.V.165).
**N04.** Corrected: `Polynomial.discr` (2.1), `Polynomial.resultant` (2.2), `torusMap` (6.1),
`Real.circleAverage` (6.3) and `MvPolynomial.degreeOf` (6.5) are in the `*Needs:*` lines.

**Question, 5.1 beside CurvesOverFiniteFields 1.1.** Decided by the rule of the family plan (the
family keeps as targets only material no other roadmap owns). CurvesOverFiniteFields 1.1 on main
states, as API: "`IsWeilPolynomial 1 P ⟺ P` is monic with all roots on the unit circle `⟺ P` is a
product of cyclotomic polynomials (Kronecker)". The former target of 5.1 differed only in the
hypothesis (closed disc with `f(0) ≠ 0`), and that difference is one step (the product of the
roots is `± f(0)`), so it was the same result in another form. It is now consumed:
`Polynomial.exists_eq_prod_cyclotomic_of_norm_le_one` is removed; 5.1 states the consumed theorem
in prose with its hypotheses, keeps `Polynomial.mahlerMeasure_map_prod_cyclotomic`, adds the
proved lemma `Polynomial.norm_eq_one_of_mem_aroots_of_norm_le_one` (disc to circle), and gives the
closed-disc form as a prose corollary. 5.2 uses that corollary, 5.3 uses 1.1 directly; the section
numbers did not move. `Polynomial.cyclotomic_dvd_of_mahlerMeasure_eq_one`, which only the old
route of 5.1 used, left the `*Needs:*`, contracts and `#check` lines. The neighbour has no Lean
statement of the equivalence, and Tau Ceti main (`f98bd9c`) does not prove it.

**Open for the owner.**
- HypergeometricMotives in the README's Scope: recommended not needed; it uses the values of
  `Polynomial.discr (Φ_v)` and states no formula for them, and body.md names it.
- ChowFormsAndHeightsOfSubvarieties 6.1 / SlopesOfHermitianVectorBundles 6.6: spherical, not
  toric, Mahler measures; recommended to leave unnamed.
- The automatic span check reports `d_K` (mathematical notation of 2.1, unchanged since the first
  round); it is not a Lean name.
