Pre-review (independent, bot format) of the draft `CyclotomicPolynomialsAndMahlerMeasure`,
2026-12-07. Tag PR-F.

Verdict: CHANGES NEEDED

Reviewed: `~/lean-POLY/Roadmaps/CyclotomicPolynomialsAndMahlerMeasure/` (README.md 713 lines,
Suggested.lean 398 lines, metadata.toml, body.md), against Mathlib `1b1ccf4`, Tau Ceti `2fd255d`
(pin), Tau Ceti `origin/main` `92cc747` (2026-12-07, newest local main ref), roadmap main
`upstream/main` `2e1ba61`, and 383 open PRs (titles).

**Summary.** No Lean-named statement was found false: all 32 admitted statements were tried at
degenerate cases and recomputed, and none closes by `rfl`, `simp` or `omega`. Changes are needed
for ownership and form. One target (the radical rule) is an instance of a theorem on Tau Ceti
main; the prose corollary on signed resultants names the wrong index and omits its one exception;
Kronecker's polynomial form has an owner on main that Scope does not name; five Lean-named
targets are short corollaries that compile as proofs from the other targets and Mathlib; the
README names post-pin material and unfiled computations; and the owned definitions have no Checks
of their own. There are 6 findings, 13 small corrections, 6 format notes.

## Findings

1. **F01** (P2) The radical rule 1.2 is an instance of a theorem on Tau Ceti main

   `TauCeti.cyclotomic_expand_eq_cyclotomic_of_primeFactors_subset`
   (`TauCeti/RingTheory/Polynomial/Cyclotomic/Expand.lean`, on `origin/main` `92cc747`, file added
   2026-12-07, absent at the pin `2fd255d`) states, over every commutative ring, for `m ≠ 0` with
   `m.primeFactors ⊆ n.primeFactors`, `expand R m (cyclotomic n R) = cyclotomic (n * m) R`.
   `Polynomial.cyclotomic_eq_expand_prod_primeFactors` (README line 92, Suggested.lean line 69) is
   this with `n := r` and `m := n / r`, plus `r * (n / r) = n` and
   `(n / r).primeFactors ⊆ n.primeFactors = r.primeFactors`. It is not verbatim, but it is one
   application of the main theorem, which is the more general statement. This is the only
   duplicate found; the other 31 admitted statements and the 3 definitions have no counterpart in
   Mathlib at the pin or on Tau Ceti main (searches listed under "What was checked").

   Smallest fix: take the Lean name off 1.2, keep the rule as a prose step with its route (it is
   used by 3.2), remove the theorem from Suggested.lean, change the counts in body.md, and name
   the declaration with its path in body.md under "Related Tau Ceti work after the pin". The
   README names nothing.

2. **F02** (P2) The signed-resultant corollary of 2.2 names the wrong index and omits its exception

   README lines 152–155 say that 2.2 with HabiroCyclotomicCompletions 4.1 "gives the signed value
   for `n ≥ 3`: the resultant equals its absolute value", where 4.1 is quoted for
   `|Res(Φₘ, Φₙ)|` with value `p^{φ(n)}`, so `n` is the smaller index and the second argument.
   2.2 controls the first argument: `Res(Φₘ, Φₙ) ≥ 0` needs `m ≥ 3`, not `n ≥ 3`. Stated with
   `n ≥ 3` the corollary is true but loses `n = 1, 2`, and the Check on line 160 ("for
   `1 ≤ n < m < 80`, as the corollary says") claims cases the corollary does not state, in the
   other argument order `Res(Φₙ, Φₘ)`. Computed (scratch `dr.py`): `Res(Φₙ, Φₘ)` equals
   `p^{φ(n)}` or `1` for all `1 ≤ n < m < 40`; `Res(Φ₁, Φ₂) = 2` but `Res(Φ₂, Φ₁) = −2`. Prasolov
   p. 95 proves positivity only for `n > m > 1`. The supplier contract (line 647) has the same
   gap.

   Smallest fix: "for `m > n ≥ 1` with `m ≥ 3`, `Res(Φₘ, Φₙ) = |Res(Φₘ, Φₙ)|` by 2.2 applied to
   `Φₘ`, and `Res(Φₙ, Φₘ) = (−1)^{φ(m)φ(n)} Res(Φₘ, Φₙ)` is the same number since `φ(m)` is
   even; the one remaining pair is `Res(Φ₂, Φ₁) = −2`, `Res(Φ₁, Φ₂) = 2`." Add `Res(Φ₂, Φ₁) = −2`
   as the negative control and correct the Check and the contract line.

3. **F03** (P2) Kronecker's polynomial form (5.1) has an owner on main that Scope does not name

   `CurvesOverFiniteFields` 1.1 (README on main, line 174) lists as API of its predicate:
   "`IsWeilPolynomial 1 P ⟺ P` is monic with all roots on the unit circle `⟺ P` is a product of
   cyclotomic polynomials (Kronecker; `NumberField.Embeddings.pow_eq_one_of_norm_eq_one`)". That
   is `Polynomial.exists_eq_prod_cyclotomic_of_norm_le_one` (README line 340) for roots on the
   circle, with the converse. The draft's Scope names four neighbours but not this one, and
   body.md says no roadmap on main states the targets.

   Smallest fix: name CurvesOverFiniteFields 1.1 in *Not owned here* and say what 5.1 adds (the
   closed disc with `f(0) ≠ 0`, the multiset of indices `n ≥ 1`, no predicate), and correct the
   Ownership paragraph of body.md. Whether 5.1 stays a target is a question for the owner (below).

4. **F04** (P2) Five Lean-named targets are short corollaries; they compile as proofs

   The bot runs a probe on every `sorry` and flags a target that is one or two lemmas composed or
   a one-step corollary of another target. In the scratch copy `probe.lean` these compile at the
   pins, using the draft's other statements:
   - `Polynomial.cyclotomic_mul_mul_X_pow_sub_one` (3.1): 8 lines from Mathlib's
     `cyclotomic_expand_eq_cyclotomic_mul` and `cyclotomic_prime_mul_X_sub_one`, over every
     commutative ring. No `sorry` is needed.
   - `Polynomial.discr_cyclotomic` (2.1): 12 lines from `discr_cyclotomic_eq_numberField_discr`
     at `K = CyclotomicField n ℚ` and Mathlib's `IsCyclotomicExtension.Rat.discr`, plus `n = 0`.
   - `Polynomial.discr_cyclotomic_mul_prod_primeFactors` (2.1): 10 lines from `discr_cyclotomic`
     and the divisibility `∏ p^{φ(n)/(p−1)} ∣ n^{φ(n)}`.
   - `MvPolynomial.mahlerMeasure_mul` (6.3): 7 lines from `logMahlerMeasure_mul` and
     `Real.exp_add`.
   - `Polynomial.coeff_cyclotomic_mem_of_lt_105` (3.3): 3.2 applied to the finite fact that every
     `n < 105` has at most two odd prime factors (maximum `2`, computed).

   Smallest fix: put the proofs in Suggested.lean and call these proved lemmas or corollaries in
   the README (as is done for `mahlerMeasure_map_prod_cyclotomic`), or take the Lean names off.
   Then 2.1 has one admitted target, the equality with the field discriminant. Update the counts
   in body.md.

5. **F05** (P2) The README names post-pin Tau Ceti and unfiled computations

   - Line 681: "exists_primes_schur (through post-pin prime-counting asymptotics)". Owner's rule:
     the README says nothing of results that exist only after the pin. body.md already carries
     this.
   - Lines 673–674: "against later Mathlib and Tau Ceti revisions" is a status phrase of the same
     kind.
   - Line 223 "in the computation" and line 323 "(from the computation)" refer to the scripts of
     `notes/`, which are not filed. Owner's rule (a): no filed file refers to them. Suggested.lean
     and body.md do not refer to `notes/` or `notes.md`.

   Smallest fix: line 681 "exists_primes_schur (by a different route)"; lines 673–674 "against its
   own pins"; line 223 "The bound holds for all `n < 105`"; line 323 "`Φ₁₆₅` at `x¹⁶`".

6. **F06** (P2) The owned definitions have no Checks of their own and no negative control

   `torusPoint`, `logMahlerMeasure` and `mahlerMeasure` are owned in 6.1. Its four Checks (lines
   452–457) test the convergence theorem; none is a negative control and none tests `torusPoint`
   or the convention `M(0) = 0`. The house rule asks for three Checks per owned definition with a
   negative control, and the upstream guide asks for one where a plausible wrong variant exists.
   There are two: dropping `2π`, and `M(P) = exp m(P)` for every `P`.

   Smallest fix, all recomputed: `torusPoint`: `t = 0 ↦ 1`, `tᵢ = 1/2 ↦ −1`, `tᵢ = 1/4 ↦ i`;
   negative control: with `e^{i t}` in place of `e^{2πi t}` the cube covers an arc of length `1`
   and `x − 1` gets `−1.01395…` instead of `m = 0`. `logMahlerMeasure`: `m(2) = log 2`,
   `m(x) = 0`, `m(0) = 0` by the junk value. `mahlerMeasure`: `M(1) = 1`, `M(2) = 2`, and the
   negative control `M(0) = 0` although `exp m(0) = 1`.

## Small corrections (non-blocking)

1. **C01** The title of Brunault–Zudilin is wrong

   README line 695 and body.md line 4 have "Many Variants of Mahler Measures". The title page
   reads "Many Variations of Mahler Measures: A Lasting Symphony".

2. **C02** Two locators in 6.2 do not match page 31

   Brunault–Zudilin p. 31 states the iterated formula only for a quasi-monic polynomial
   (`m(P) = log |c| + ∫ A` with constant `c`). The general formula of line 464 is the draft's own;
   say "p. 31, in the quasi-monic case". The leading-coefficient bound of line 468 is not on p. 31
   or p. 30; drop the locator and keep the route. body.md says every locator was checked.

3. **C03** "Natural-number division is exact wherever it appears" (line 49) is false for `φ(n)/2`

   At `n = 1, 2`, `φ(n) = 1` and `1 / 2 = 0` in `ℕ`. The statements are right with the truncated
   value. Say that `φ(n)/2` is exact for `n ≥ 3` and `0` for `n ≤ 2`.

4. **C04** The count on line 205 is off by the case `n = 0`

   There are `2587` integers `0 ≤ n < 3000` with at most two odd prime factors and `2586` with
   `1 ≤ n`; all pass (scratch `cyc.py`). Write "`1 ≤ n < 3000`".

5. **C05** The negative control of 4.2 (line 283) is about 4.3

   For `s = {7, 11, 13, 17}` the coefficient of `x¹⁷` in `Φ` is `1` and `1 − 4` is the value of
   4.3. For the identity of 4.2 the control is: the coefficient of `x¹⁷` in `Φ · (1 − x)` is `1`,
   not `−1`.

6. **C06** Three "negative controls" do not fail

   Line 240 (3.4, the index `49`) is a case the statement covers. Line 422 (5.4, irrational `r`)
   is outside the statement, and for a non-integral `β` the Lean statement holds vacuously,
   since `minpoly ℤ β = 0` has no roots. Line 326 is a control of the bound `i ≤ natDegree` and is
   fine. Relabel the first two as remarks, or replace them by cases that fail (for 5.4 the
   bound `2`: `2 cos(π) = −2` attains it, so `|z.re| < 2` would be false).

7. **C07** Sampled Checks do not name their cases

   Line 159: "740 random `g`". Lines 280 and 305: "the dyadic sets of `7` and `9` primes in
   `(64, 128]`"; that interval has `13` primes. Recomputed for the first seven and nine
   (`67, …, 97` and `67, …, 103`): `−6, −5` and `−8, −7`; the last nine give the same. All `372`
   odd sets of primes below `60` that meet the hypotheses pass 4.2 and 4.3 (scratch `c2.py`).
   Name the sets, and replace the random sample by a stated family.

8. **C08** Lam and Leung are cited in the route of 3.1 but are not in the References

   Line 178 follows "Lam and Leung's argument". The paper (Amer. Math. Monthly 103 (1996),
   562–564) is in POLY-bib.md but has no PDF in `References/` and no entry in the README. Add the
   entry if it was read, or drop the attribution; the formula is right (`p = 3`, `q = 5`,
   `r = s = 1` gives `Φ₁₅`).

9. **C09** The "Used" lists and the docstrings disagree with the body

   References (lines 696–697) list Proposition 1.1, p. 2 and Exercise 3.1, p. 31, which no
   bullet cites. Suggested.lean line 291 cites Proposition 1.4, p. 6, which the README does not.

10. **C10** `*Needs:*` lines, routes and contracts are out of step

    - In contracts but in no `*Needs:*` line: `NumberField.RingOfIntegers.rank`,
      `Polynomial.leadingCoeff_le_mahlerMeasure`, `Polynomial.mahlerMeasure_mul`,
      `Polynomial.one_le_mahlerMeasure_of_ne_zero`, `Polynomial.pow_eq_one_of_mahlerMeasure_eq_one`,
      `Real.circleAverage`, `MvPolynomial.degreeOf`. The route of 5.2 uses the second and third.
    - In a `*Needs:*` line but not in contracts or `#check`: `MvPolynomial.rename`,
      `MvPolynomial.bind₁` (6.4).
    - 4.2 needs 3.1 (line 266) but its route does not use it. 5.3 needs
      `NumberField.Embeddings.pow_eq_one_of_norm_le_one` (line 383) but its route goes through 5.1.
    - 6.1 uses Jensen's formula (`logMahlerMeasure_eq_log_leadingCoeff_add_sum_log_roots`) and
      Tonelli without naming them.

11. **C11** Four routes have a step without an owner

    - 6.5, Landau: Jensen's inequality `exp ∫ log |P| ≤ (∫ |P|²)^{1/2}` and Parseval on the torus.
    - 6.5, coefficient bound: "the bound of `M` of a coefficient by Jensen's inequality for the
      exponential" is unclear and not needed. The step is `|Pⱼ(t)| ≤ C(d, j) M(slice)` pointwise,
      then `log` and integration: `m(Pⱼ) ≤ log C(d, j) + m(P)` for `Pⱼ ≠ 0`; and the degrees of
      `Pⱼ` are at most those of `P`, with `C(d′, ν) ≤ C(d, ν)`.
    - 6.4, powers: that `t ↦ a t mod 1` preserves Lebesgue measure on `[0, 1]`.
    - 5.4: that the complex roots of the minimal polynomial are the images under embeddings.

    Name the Mathlib tool with a `#check`, or own the step.

12. **C12** "Kronecker's theorem for an algebraic integer of `ℂ`" is Mathlib's, not a target

    Lines 370–373 and the module docstring (Suggested.lean lines 32–34) list it among the README's
    "other targets of the same standing". It is `Polynomial.pow_eq_one_of_mahlerMeasure_eq_one`
    with `Polynomial.mahlerMeasure_eq_leadingCoeff_mul_prod_roots`, and
    `NumberField.Embeddings.pow_eq_one_of_norm_le_one`; 5.2 is not used. Call it a remark.

13. **C13** body.md is out of step in four places

    - "Related Tau Ceti work after the pin" lacks the declaration of F01. Other post-pin files on
      the same ground: `TauCeti/RingTheory/Polynomial/Cyclotomic/Reflect.lean`
      (`TauCeti.coeff_cyclotomic_totient_sub`, the palindromy used in a Check of 3.4),
      `TauCeti/RingTheory/Polynomial/Cyclotomic/L1Norm.lean`
      (`TauCeti.l1Norm_cyclotomic_le_two_pow_totient`), `TauCeti/NumberTheory/MahlerMeasure.lean`
      (`TauCeti.finite_monic_norm_aroots_le`).
    - "Every locator was checked against the printed page": see C02.
    - Ownership: see F03.
    - Counts and the list of layers change with F01 and F04; the body calls all 33 theorems
      "headline theorems".

## Format notes (non-blocking)

1. **N01** Three code spans are broken across lines: README lines 179–180, 523–524, 552–553.

2. **N02** Suggested.lean does not follow the house form of the 2026-12-07 lessons

   It opens with `module` / `public import` / `@[expose] public section` (lines 1–49); the three
   `TauCeti.*` imports (lines 17–19) serve only `#check` lines; it closes with a catalogue of 46
   `#check` lines under a header with no declaration (lines 343–396). brief-draft.md asks for the
   module header and ROADMAP-LESSONS.md forbids it; main has both forms (see Questions).

3. **N03** Several Check bullets carry more than one fact: lines 161–162, 352, 355–356, 376,
   379, 398–399, 503, 570.

4. **N04** The layers have no `### Dependencies` line; the model on main and the lean-COMB
   drafts have one per layer.

5. **N05** Code spans that are neither a declaration nor a `#check` in Suggested.lean:
   `Polynomial.resultant`, `MvPolynomial.rename`, `MvPolynomial.bind₁` (they occur in statements
   or the docstring only). The owned names are written `Polynomial.…` and `MvPolynomial.…`, the
   prefixes of Mathlib's: `Polynomial.mahlerMeasure_eq_one_iff` (owned) stands beside
   `TauCeti.mahlerMeasure_eq_one_iff` (pin), and
   `MvPolynomial.mahlerMeasure_le_sqrt_sum_sq_norm_coeff` (owned) beside Mathlib's
   `Polynomial.mahlerMeasure_le_sqrt_sum_sq_norm_coeff`. A sentence in Conventions would settle it.

6. **N06** The Summary carries section-number lists (lines 31–34); the upstream guide says the
   overview needs none.

## Questions

- F01: the main theorem is more general, not verbatim. Demote 1.2, as proposed, or keep it as a
  named corollary?
- F03: does 5.1 stay a target here with CurvesOverFiniteFields 1.1 named in Scope, or is the
  unit-circle case consumed from there?
- N02: which form of Suggested.lean is to be filed, the module header of brief-draft.md or
  `import Mathlib` of the lessons? On main, HabiroCyclotomicCompletions has `import Mathlib`,
  SpecialFunctionsMathieu and ClassicalArithmeticCompletion have `module`.
- `TauCeti/MeasureTheory/Measure/MvPolynomialZeroLocus.lean` (`volume_setOfPred_eval_eq_zero`,
  at the pin) is the affine form of the null set of 6.1. It does not give the torus form. Should
  Scope name it?
- ChowFormsAndHeightsOfSubvarieties 6.1 (under RiemannHypothesisForDirichletLFunctions, on main)
  owns a spherical Mahler measure and mentions "the torus Mahler measure of `u₀ + u₁`" in a Check
  without defining it. Should Scope name it as a neighbour?

## Source issues

- **Gap** in Brunault–Zudilin, Exercise 3.3, p. 35: `m(P) ≥ 0` is stated for every integer
  polynomial; it needs `P ≠ 0`. The draft has the hypothesis.
- **Gap** in Brunault–Zudilin, p. 31: Jensen's reduction is written only for quasi-monic `P`;
  the general case needs the leading coefficient to be nonzero almost everywhere (C02).
- **Restriction** in Prasolov, §3.3.7, Lemma, p. 96: stated for `t ≥ 3`; the draft states every
  `t` (`t ≤ 2` checked: `∅`, `{2}`, `{2, 3}`).
- **Restriction** in Stewart, Exercise 21.10, p. 264: distinct odd primes; the draft allows
  `p = 2`, which holds (`Φ_{2q} = Φ_q(−x)`; computed for all `p < q < 200`).
- **Restriction** in Prasolov, §3.3.6, p. 95: positivity of `R(Φₘ, Φₙ)` for `n > m > 1` only;
  the pair `(2, 1)` is the exception of F02.
- Bourbaki, Exercise 19, p. A.V.165, gives only the coefficient `1 − m` of `x^{p_m}`; the
  coefficient `2 − t` of `x^{M−2}` is Prasolov's, p. 97. Both are cited at 4.3.
- The local Bourbaki is the 2003 softcover printing; the README cites 1990. The page number is
  the same in the copy read.

<details><summary>What was checked</summary>

**Compilation.** `scratch_poly/compile.sh` on a copy of Suggested.lean: 32 `sorry` warnings,
nothing else; every `#check` resolves. A second copy (`probe.lean`) with each `sorry` replaced by
`first | rfl | (simp; done) | omega | sorry`: all 32 remain `sorry`. With
`set_option pp.numericTypes true`: `1 - s.card` and `2 - s.card` are in `ℤ` with a cast, `M - 2`
and `p - 1` are in `ℕ` (safe: `M` is a prime; `p ≥ 2`), `2 ^ ∑ …` is `(2 : ℝ)`, no stray `ℕ`
binder, no big operator absorbing a trailing term. Definitions have real bodies; no `Prop` fields.

**Statements at degenerate cases.** `n = 0, 1, 2` in 1.1, 1.2, 2.1, 2.2, 3.2, 3.3; `t = 0, 1, 2`
in 4.1; `s = {2}`, `s = {p}`, sets containing `2` in 4.2 and 4.3 (no set of three primes with the
hypothesis contains `2`); `f = 1`, `f = 0` in 5.1, 5.2; non-integral `β` in 5.3, 5.4; `P = 0`,
no variables, `ν` above the degree in Layer 6; `g = 0` and constant `g` in 2.2. Mathlib's
`discr` is `1` on constants and in degree `1` (`discr_C`, `discr_of_degree_eq_one`).

**Recomputed** (`python3 -I`, scripts and outputs in the scratch directory): `cyc.py` (two
constructions of `Φₙ` agree for `n ≤ 120`; 1.1 for odd `n` to `399`; `Φ₁₂`, `Φ₁₅`, `Φ₁₀₅` with
`−2` at `7` and `41` only; `n < 3000`; `Φ₃₈₅` range `−3 … 2`; `Φ₁₆₅` has `2` at `x¹⁶` and `−1`
at `x¹¹`; `n < 2000` range `−4 … 5`; Migotti for `p < q < 200`; product formula below `40`, and
its failure for `p = q = 3`), `c2.py` (4.2, 4.3), `dr.py` (discriminants for `n ≤ 60`; values
`−3, −4, 125, −3, 256, 144`; 218 resultants, none negative; signed `Res(Φₙ, Φₘ)` for
`n < m < 40`), `mm.py` (`m(1 + x + y) = 0.32306595`, `m(1 + x + y − xy) = 0.58312181`,
`1.01621313`, `log 2`, `log 3`, `M((1 + x)²(1 + y)) = 1`, and for 60 random integer polynomials
the coefficient bound, `L ≤ 2^{d₁+d₂} M`, Landau and `M ≥ 1`). All agree with the README except
C04.

**Sources read in the PDF.** Prasolov pp. 90, 93–97, 174–176; Stewart p. 264; Lang p. 281;
Bourbaki p. A.V.165; Brunault–Zudilin pp. 2, 6, 8, 30–33, 35–38; Borwein pp. 15, 43. All
locators match except those of C01, C02.

**Owners.** On main: HabiroCyclotomicCompletions 4.1 (states `|Res(Φₘ, Φₙ)|` for `m > n`),
ClassicalArithmeticCompletion 6.5, 6.16, 6.48, 6.59, 6.60, 6.63, 6.70, 6.73,
DiophantineApproximationAndTranscendence 0.2, HeightsAndUnits 1.3: all exist with the cited
content, and the four links resolve. Keyword search of all READMEs on main found F03 and the
neighbour in Questions. Open PRs: 383 titles searched by keyword; none on this ground. Sibling
drafts of the family: no overlap.

**Duplicate search** (Mathlib at the pin; Tau Ceti `origin/main`): by name and by content for
every Lean-named target: `comp (-X)`, `cyclotomic (2 * n)`, `discr` with `cyclotomic`,
`resultant` with `cyclotomic`, `coeff` with `cyclotomic`, `{-1, 0, 1}`, `cyclotomic 105`, products
of cyclotomic polynomials, `mahlerMeasure` (all 60 declarations on main read), `two_mul_cos`,
`aroots ℂ`, torus and `MvPolynomial` with Mahler, zero loci of `MvPolynomial`, `expand` with
`cyclotomic`. Result: F01 only.

**Prior formalization.** The five lean-POLY files at `ee86ee8` have no `sorry`, and the
declarations named on lines 675–691 exist with the stated content.

**Not verified.** Lam–Leung (no local copy). The contents of open PRs beyond their titles. The
740 resultants and the dyadic sets of the draft's own scripts were not rerun; equivalent
families were computed instead.

</details>

## Response to pre-review (2026-12-07, tag FIX-F)

Every item was verified before it was acted on; the numbers touched were recomputed
(`python3 -I`, exact integer arithmetic and `mpmath`), and the file was recompiled at the pins.

Findings.
- **F01** fixed. Verified on Tau Ceti `origin/main` `92cc747`: the theorem there is more general
  and the radical rule is one application of it. Under the owner's no-duplication rule 1.2 is
  demoted: no Lean name, removed from `Suggested.lean` and from the Summary; the rule is a step
  of the route of 3.2 with its own short route and Checks; Scope says it is not a target; body.md
  names the declaration and path under "Related Tau Ceti work after the pin".
- **F02** fixed. Recomputed for `1 ≤ n < m < 80` in both argument orders: the only signed value
  that differs from the formula is `Res(Φ₂, Φ₁) = −2` (`Res(Φ₁, Φ₂) = 2`). The corollary now has
  the condition `m ≥ 3` on the larger index, the exception as a negative control, and the
  contract line is corrected. The decision of ROADMAP_PLANS.md §7 stands.
- **F03** fixed as a Scope matter; the target is kept. CurvesOverFiniteFields 1.1 on
  `upstream/main` states the unit-circle case with its converse, as API of a predicate and
  without a Lean name. That is a special case and a different form of 5.1 (closed disc with
  `f(0) ≠ 0`, multiset of indices, no predicate), so 5.1 stays; the neighbour is named in
  *Not owned here*, in the contracts and in body.md, with the difference of the forms. Point for
  the owner (below).
- **F04** fixed. The five short corollaries are proved in `Suggested.lean` and described as
  proved API or corollaries: `cyclotomic_mul_mul_X_pow_sub_one`, `discr_cyclotomic`,
  `discr_cyclotomic_mul_prod_primeFactors`, `coeff_cyclotomic_mem_of_lt_105` (with
  `decide +kernel`; plain `decide` does not reduce `Nat.primeFactors`), `mahlerMeasure_mul`. In
  addition `coeff_cyclotomic_105` is proved by a kernel computation of the Tau Ceti coefficient
  list (the route the README gave), so it is no target either. The one-tactic probe (`rfl`,
  `simp`, `decide`, `omega`, `ring`, `exact?`) was run on the remaining 25 `sorry`: none closes
  (`exact?` finds nothing for 18 and times out for 7).
- **F05** fixed: no post-pin material, no status phrase and no reference to unfiled computations
  in the README.
- **F06** fixed: each of `torusPoint`, `logMahlerMeasure`, `mahlerMeasure` has three Checks and a
  negative control of its own, one fact per bullet, with recomputed values (`−1.01395…`,
  `4π² log 2 = 27.36…`).

Small corrections.
- **C01** fixed (title read on the title page).
- **C02** fixed: "p. 31, in the quasi-monic case"; the leading-coefficient bound cites, as a
  comparison, (8.5), p. 101, read in the PDF (stated there for irreducible `P`).
- **C03** fixed in Conventions (`φ(n)/2` exact for `n = 0` and `n ≥ 3`, `0` for `n = 1, 2`).
- **C04** fixed: `2586` integers `1 ≤ n < 3000` (recounted).
- **C05** fixed: the control is the coefficient `1` of `x¹⁷` in `Φ_{17017} · (1 − x)`, computed
  from the exact polynomial.
- **C06** fixed: 3.4 relabelled as a plain Check; 5.4 has the control that fails (`r = 1`, the
  bound `2` is attained).
- **C07** fixed: the sets are named; the random sample is replaced by a stated family of `32`
  polynomials (`1184` resultants); `Φ_{1062347}` was computed exactly.
- **C08** fixed: the attribution is dropped; the decomposition is stated with its verification
  and checked for `p < q < 30`.
- **C09** fixed: the "Used" lists and docstrings agree with the body.
- **C10** fixed: `*Needs:*` lines, routes and contracts were brought in step; the Kronecker lemma
  for number fields and the second route of 3.3 are no longer named.
- **C11** fixed: 6.5 has the pointwise step and names Jensen's inequality, with Parseval on the
  torus as an owned step with its route; 6.4 owns the step on periodic integrands with two
  Mathlib tools; 5.4 names the two Mathlib tools.
- **C12** fixed: a remark, "neither is a target here".
- **C13** fixed: body.md lists the post-pin declarations (with their actual namespaces:
  `Polynomial.coeff_cyclotomic_totient_sub`, `Polynomial.finite_monic_norm_aroots_le`), the
  counts and layers, and Ownership.

Format notes.
- **N01** fixed. **N03** fixed for the bullets listed. **N04** fixed (`### Dependencies` per
  layer). **N05** fixed (a *Names* convention; every Lean-like code span of the README occurs in
  `Suggested.lean`). **N06** fixed.
- **N02** fixed, by the 2026-12-07 lessons: `import Mathlib` and the one Tau Ceti module that a
  proof uses; no `module` header; no closing catalogue. Route tools of Mathlib are `#check`ed
  once, next to the statements that use them; Tau Ceti suppliers that occur in no proof are named
  with their files in docstrings.

Questions of the pre-review.
- `TauCeti/MeasureTheory/Measure/MvPolynomialZeroLocus.lean` is at the pin, so it is consumed:
  `MvPolynomial.measure_pi_setOfPred_eval_eq_zero` is now the route tool of the null set of 6.1,
  with a contract.
- By a content search of pinned Mathlib, `torusMap` is the neighbour of `torusPoint`; the
  proved lemma `torusPoint_eq_torusMap` states the relation.
- Left for the owner: whether Scope names ChowFormsAndHeightsOfSubvarieties 6.1 (spherical Mahler
  measure) as a neighbour; whether 5.1 stays a target beside CurvesOverFiniteFields 1.1; whether
  the roadmap, with 25 admitted Lean-named targets, is merged into the irreducibility roadmap.

Result: 36 theorems, 25 `sorry`, 11 proved; 3 owned definitions; compiles at the pins with only
`sorry` warnings.
