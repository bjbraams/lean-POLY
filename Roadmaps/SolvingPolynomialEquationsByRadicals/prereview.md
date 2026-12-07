# Pre-review: SolvingPolynomialEquationsByRadicals

:robot: Independent pre-review (Claude Opus 5.5), 2026-12-07, against Mathlib `1b1ccf4`, Tau Ceti
`2fd255d` and `upstream/main` at `0a366a04c`.

## Verdict

CHANGES NEEDED

## Summary

`Suggested.lean` compiles at the pins and gives only the 40 `sorry` warnings. All 39 Lean-named
README headlines check out: the hypotheses match in both directions, and the small and degenerate
cases (`n = 0, 1`, `f = 0`, `w = 0`, `η = 0`, `genericPolynomial F 0 = 1`, characteristic 2 and 3)
behave as stated. Every algebraic identity in Layer 4 was verified symbolically, and every number
in the Checks was recomputed and agrees, apart from the count noted in C03. I found no false
Lean statement. The problems are elsewhere:
- one false Check, and one Check that holds only in characteristic 0;
- a supplier attributed to the wrong roadmap;
- Kummer-theory material at the Tau Ceti pin that the draft neither consumes nor fences off;
- a sorried theorem with no README headline;
- a headline that is just two Mathlib lemmas composed;
- post-pin wording in the README;
- a Gauss–Wantzel locator that does not contain what it is cited for.

## Findings

**F01 (P2). False Check in 1.1.** README:111–113 says that for `K = ℚ(√2)` and `f = X² − √2` "the
two splitting fields are `ℚ(2^{1/4}, i)`". In fact:
- The splitting field of `X² − √2` over `ℚ(√2)` is `ℚ(2^{1/4})`, with roots `±2^{1/4}`.
- The splitting field of `X² + √2` is `ℚ(i·2^{1/4})`.
- Each has degree 2 over `ℚ(√2)`. They are distinct subfields of `ℂ` and isomorphic by `τ`;
  neither contains `i`.

*Fix:* "the splitting fields are `ℚ(2^{1/4})` and `ℚ(i·2^{1/4})`, distinct subfields of `ℂ`, and
`τ` is an isomorphism between them that is not the identity on `ℚ(√2)`".

**F02 (P2). The Check "n ≤ 4" in 5.3 holds only in characteristic 0.** README:476–477 claims the
roots of the general polynomial of degree at most 4 are expressible by radicals, so `n ≥ 5`
"cannot be weakened". This roadmap states Abel–Ruffini over every field, but the Check's
evidence does not cover every field:
- Layer 4 needs `3 ≠ 0` (Cardano) and `2 ≠ 0` (Ferrari).
- `TauCeti.isSolvable_gal_of_natDegree_le_four` gives a solvable group, not membership in
  `solvableByRad`.
- The step from a solvable group to radicals is [Galois groups of polynomials, part III] 3.2,
  which assumes characteristic 0.

In characteristic 2 the general quadratic is solved by an Artin–Schreier root, and the README
gives no argument that this root lies in `solvableByRad`.

*Fix:* restrict the Check to characteristic 0 and route it through part III 3.2, or drop it.

**F03 (P2). Dedekind's theorem is credited to the wrong roadmap.**
- README:36–37, 725–726 and 818–820, and body.md, credit [Galois groups of polynomials]
  Layer 5 with "Dedekind's reduction theorem". That roadmap's Layer 5 (its README line 1056)
  says it does **not** prove Dedekind's factorization theorem. The theorem belongs to Completed
  [NumberFieldArithmetic] Layer 3 (3.10), as `exists_gal_fullCycleType_eq_factorizationType`.
- 7.2 consumes the Tau Ceti form of that theorem
  (`TauCeti.NumberField.fullCycleType_galActionHom_restrict_eq_factorDegrees`), but the README
  never names NumberFieldArithmetic.
- The cubic classification is also cited loosely. Layer 3 of [Galois groups of polynomials] has
  the discriminant test; the cubic labels are its Layer 6 (its README lines 771–774 and 1306).

*Fix:*
- Add a `### From [Number field arithmetic]` contract naming 3.10, and name that roadmap in
  *Scope* and in the overview's paragraph on Tau Ceti suppliers.
- Change "Layer 5 (Dedekind's reduction theorem)" to "Layer 5 (`factorDegrees`)".
- Change "Layer 3 (the cubic classification)" to "Layers 3 and 6".
- Update body.md to match.

**F04 (P2). Kummer correspondence material at the pin is not consumed.** At `2fd255d`,
`TauCeti/FieldTheory/Kummer/IntermediateField.lean` proves:
- `TauCeti.kummerField_inf_comap_eq`: every intermediate field `L` of `K(Δ^{1/n})/K` (with `Δ`
  finite modulo `n`-th powers) is the Kummer field of `Δ ∩ (Lˣ)ⁿ`.
- `TauCeti.finrank_eq_relIndex_inf_comap`: `[L : K] = [Δ ∩ (Lˣ)ⁿ : Δ ∩ (Kˣ)ⁿ]`.

Together these are the Kummer correspondence inside a finite Kummer field. The draft's 3.2 never
mentions them, and its route reproves the injectivity from `TauCeti.finrank_kummerField`. Also,
3.3 *Needs:* "Mathlib characters of finite abelian groups" without naming a declaration. The
count it needs is Mathlib's `CommGroup.card_monoidHom_of_hasEnoughRootsOfUnity`
(`Mathlib/GroupTheory/FiniteAbelian/Duality.lean:95`).

*Fix:*
- Add both Tau Ceti theorems to 3.2's *Needs:*, its route, the supplier contracts and *Scope*.
- State that 3.2's new content is the passage to arbitrary abelian extensions of exponent
  dividing `n` (through 3.1) and to infinite `B`.
- Name the Mathlib counting lemma in 3.3, with a `#check`.

**F05 (P2). A sorried theorem with no README headline, and a module docstring that disagrees with
the README.**
- `vieta_of_X_pow_four_add` (Suggested.lean:258) is `sorry`'d, but no README bullet names it.
  Both the "40 Lean-named headline theorems" of body.md and the 40 `sorry`s count it; the README
  has 39.
- The module docstring (Suggested.lean:38–43) lists prose targets the README does not have:
  - "the roots of the depressed cubic and quartic as multisets";
  - "the Abel–Ruffini theorem for the three quintics". This one is in any case
    [Galois groups of polynomials, part III] 3.2 ("Prime degree"), which would make two owners.
- The same docstring calls Ferrari's shifted cubic a prose target, while the README makes it a
  Check.

*Fix:*
- Either add `vieta_of_X_pow_four_add` to 4.2 as API, or prove it (it is coefficient comparison)
  and describe it as proved API.
- Make the docstring's prose-target list match the README exactly, and drop the quintic
  Abel–Ruffini target.
- Recount in body.md.

**F06 (P2). 5.1 is a composition of two Mathlib lemmas.** Two Mathlib lemmas give
`MvPolynomial.algebraicIndependent_esymm` directly:
- `algebraicIndependent_iff_injective_aeval`;
- `MvPolynomial.esymmAlgHom_injective` (FundamentalTheorem.lean:289, with
  `n ≤ Fintype.card σ`, here an equality), composed with the subalgebra inclusion.

The README's own route (README:401–403) says exactly this. By the lessons, such a headline should
be a proved lemma in `Suggested.lean`, not a target.

*Fix:* prove it in `Suggested.lean` (a few lines) and describe it as proved API.

**F07 (P2). Post-pin wording in the README.** README:857 says "against later Mathlib and Tau Ceti
revisions", and README:874 says "the algebraic independence of 5.1 is taken from a later Tau Ceti
revision". The owner's rule forbids "later revisions" in the README.

*Fix:* delete both clauses; body.md's "Related Tau Ceti work after the pin" already carries the
information.

**F08 (P2). The Gauss–Wantzel locators do not contain the totient criterion.** Stewart's
Theorem 20.13 (p. 234) states the Fermat-prime form, and its proof contains no totient argument:
- necessity goes through Lemmas 20.9 and 20.11 and Lemma 3.22, then the fact that `2^s + 1`
  prime forces `s` to be a power of `2`;
- sufficiency goes through Theorem 20.12 and Proposition 20.4.

Yet README:597–602 cites "Stewart, Theorem 20.13" for `exp_mem_constructibleField_iff_totient` and
"Stewart, proof of Theorem 20.13" for `Nat.totient_eq_two_pow_iff`. Stewart also writes "positive
integers `r_j`" (and "`r_j > 0`" in the proof), which wrongly excludes `p = 3`.

*Fix:*
- Mark both headlines "route differs from Stewart: totient form", or find a source that states
  the totient form.
- Note that the draft's Fermat condition (`m ≥ 0`, `fermatNumber 0 = 3`) is the correct one.

## Small corrections

- **C01.** The Summary (README:23–24) says "`X⁵ − aX + b` has Galois group `S₅` over `ℚ`
  whenever it is Eisenstein at a prime and `b < a`". 5.4 and the Lean statement take
  `a, b ∈ ℕ`. With integer coefficients the route fails: `X⁵ − 3X − 3` is Eisenstein at 3 with
  `b < a` and has one real root. Say "for natural numbers `a`, `b`".
- **C02.** The Summary (README:9–10) says "a nonzero resolvent generates the cyclic extension".
  Only a nonzero `(ζ, y)` with `ζ` a primitive `n`-th root of unity does: `(1, y) ∈ F`. Add
  "at a primitive `n`-th root of unity".
- **C03.** 5.4's checks need two corrections:
  - "All `430` triples" should read "all `430` pairs `(a, b)`". There are 466 triples
    `(a, b, p)`.
  - The negative control `X⁵ − 2X + 2` only shows that the route fails. Its Galois group is
    probably still `S₅`, so it does not show that the statement needs `b < a`. A better control
    is `X⁵ + 15X + 12`: it is Eisenstein at 3 and has a solvable group of order 20. Its
    factorization patterns modulo the primes `7 ≤ p < 3000` are only `(1,4)`, `(1,2,2)`, `(5)`
    and `(1⁵)`, at about `1/2`, `1/4`, `1/5` and `1/20`. So Eisenstein plus prime degree does not
    give `S₅`.
- **C04.** 3.3's negative control (README:301–303) speaks of `ℚ(2^{1/3})`. Under the README's
  convention, `F(B^{1/3})` is generated by *all* cube roots of `2` in `Ω`, so it is
  `ℚ(2^{1/3}, ω)`. That field has degree 6 and the nonabelian group `S₃`, against
  `|Hom(B/ℚ^{×3}, μ₃(ℚ))| = 1`. Restate the control with that field.
- **C05.** `Rat.HeightOneSpectrum.primesEquiv` is a Mathlib declaration
  (`Mathlib/NumberTheory/Padics/HeightOneSpectrum.lean:109`), but it is listed under
  "From Tau Ceti". `TauCeti.primeCount` lives in
  `TauCeti/NumberTheory/ArithmeticDirichletSeries/Counting.lean`; give that path.
- **C06.** Page and notation fixes, from the Stewart and Escofier PDFs:
  - Cardano's three roots are on Stewart p. 27, not pp. 25–26.
  - Stewart's `u`, `v` in (1.4)–(1.7) are the cubes (`uv = −p³/27`); say that the draft's `u`,
    `v` are the cube roots.
  - Stewart prints (1.12) as `8u³ + 8pu² + (2p − 8r)u − q² = 0`. That is a misprint for `2p²`;
    the draft's form is the correct one, and it may be worth saying so.
  - Escofier's resolvent cubic `y³ − 2py² + (p² − 4r)y + q²` is on p. 188, so cite
    pp. 186–188.
  - Stewart's Proposition 20.4 says "normal", not "Galois" (equivalent in characteristic 0).
- **C07.** Prasolov p. 218 attributes the theorem to Frobenius, for irreducible `f`, and does not
  state the value of the density. Cite it as "Frobenius's theorem, stated without the density
  value", or drop it.
- **C08.** Lang's Theorem 8.1 (pp. 294–295) gives `B/k^{×m} ≅ Ĝ`, the dual of `G`. The draft
  states the dual direction, `G ≅ Hom(B/F^{×n}, μₙ)`. Say that the two are equivalent by duality
  of finite abelian groups, in 3.3's route.

## Format notes

- **N01.** "the completed [Galois groups of polynomials]", "the completed [Chebotarev]" (README:35,
  38, 737): these are status words. Drop "completed".
- **N02.** Mathlib names in prose drop the `Polynomial.` prefix (`IsSplittingField.lift`,
  `IsSplittingField.algEquiv`). They compile only because of `open Polynomial`. Use the full
  names `Polynomial.IsSplittingField.lift` and so on in the README and the supplier list.
- **N03.** body.md has to change with F03–F06: the counts, the suppliers (add
  NumberFieldArithmetic 3.10, and the Kummer intermediate-field theorems at the pin), and the
  correction that PGG Layer 5 owns `factorDegrees`, not Dedekind's theorem.

## Questions

- **Q1 (ownership).** [ClassicalArithmeticCompletion] 7.71 owns resolvents
  `⟨a | χ⟩ = Σ χ(σ⁻¹)σ(a)`, their equivariance `⟨τ(a)|χ⟩ = χ(τ)⟨a|χ⟩`, and "equals the trace at
  the trivial character". For `σ` a generator and `χ(σᵏ) = η⁻ᵏ`, two of 2.1's targets are these
  in another form:
  - 2.1's eigenvector identity;
  - property 2, `(1, y) ∈ F`.

  The draft's extension (any `σ` with `σⁿ = 1`, no Galois hypothesis) is real. Should the
  Galois-case statements be demoted to remarks naming 7.71?
- **Q2 (ownership).** 5.4 states `S₅` for a family. The "no root is a radical" conclusion for the
  family is [Galois groups of polynomials, part III] 3.2 ("Prime degree"). Keeping 5.4 as an
  `S₅` statement seems right, but please confirm.

## Source issues

- Stewart (1.12), p. 29, misprints `2p` for `2p²`. The same page also misprints the square on
  the right-hand side.
- In Stewart's Theorem 20.13 (p. 234), "positive integers `r_j`" excludes the Fermat prime 3.
- Stewart's Theorem 7.14 (p. 99): the proof uses the angle `2π/3` (via `2cos(2π/9)`), but the
  following paragraph says `π/3`. The draft's `2π/3` agrees with the proof.
- Stewart works in subfields of `ℂ` in Chapters 7, 9, 15 and 20, and Escofier works there
  throughout, including §12.5.4, which is over `ℚ` only. The draft's generalizations to
  arbitrary fields:
  - 1.1 and 1.2, where Lang covers arbitrary fields;
  - 5.2 and 5.3 over every field, where Stewart's Lemma 18.13 and Theorem 18.15 hold for any
    field, and the route uses Mathlib's characteristic-free direction of Galois's theorem;
  - 2.1 without a Galois hypothesis.

  Each was checked against the route and against small cases. They hold.

## What was checked

- **Compilation.** `scratch_poly/compile.sh` on a copy of `Suggested.lean` gives exactly 40
  `sorry` warnings and nothing else. A second compilation with `pp.numericTypes` checked the
  binder types of `exists_cardano`, `ferrari_factorization`,
  `exp_mem_constructibleField_iff_totient`, `sum_inv_pow_mul_lagrangeResolvent` and
  `tendsto_card_filter_div_of_hasNaturalDensity`, and confirmed
  `genericPolynomial ℚ 0 = 1` by `simp`.
- **Statements.** All 39 Lean-named headlines were read against the README, and the degenerate
  cases were checked:
  - `n = 0` in every Layer-2 theorem;
  - `f = 0` in `of_map_eq_mul`, where the hypothesis `f ≠ 0` is needed;
  - `η = 0` in `exists_lagrangeResolvent_ne_zero`;
  - infinite `L` and `Monoid.exponent = 0` in `exists_eq_kummerField_iff`;
  - `n = 0, 1` in `Nat.totient_eq_two_pow_iff`;
  - `f = 1` in 7.2;
  - `w = 0` in Ferrari's factorization, where the hypothesis `w ≠ 0` is needed;
  - characteristic 2 and 3 in Layers 4 and 5.
- **Library hypotheses.** Mathlib's `isSolvable_gal_of_irreducible` has no characteristic
  hypothesis. I also checked the hypotheses of `esymmAlgHom_injective`,
  `galActionHom_bijective_of_prime_degree'`, Tau Ceti's `HasFullSymmetricGaloisGroup`,
  `kummerField`, `HasNaturalDensity` and Dedekind's theorem in `Frobenius/CycleType.lean`.
- **Computations** (`python3 -I`; scripts in `scratch_poly/work/prereview/<Name>/py/`):
  - the Cardano identity, its resolvent form and its negative control;
  - Ferrari's cubic, product and sum for each `i`;
  - Ferrari's cubic equals the resolvent cubic composed with `X + b`;
  - Ferrari's factorization;
  - `X⁴ − 10X² + 1`;
  - the discriminants of the three quintics and their real-root counts;
  - the 430/466 count in C03;
  - the 147 integers `n ≤ 10⁵` with `φ(n)` a power of 2, and the list in `[3, 40]`;
  - the four factorization-pattern tables over the 2262 primes below 20000;
  - the resolvent `(ω, α)` for `X³ − 3X + 1`;
  - the patterns of `X⁵ + 15X + 12`.
- **Sources.**
  - Lang V Theorem 3.1 (p. 236), V Exercise 8 (p. 253), VI §2 Examples 4 and 6 (pp. 272–273),
    VI Theorem 6.2 (p. 289), VI Theorems 8.1–8.2 (pp. 294–295): verified.
  - Pohst–Zassenhaus p. 130 with (9.43): verified.
  - Prasolov p. 218: see C07.
  - Stewart and Escofier: every cited locator, checked by a sub-agent against the PDFs and page
    images. All exist with the cited content; see C06, F08 and *Source issues*.
- **Owners.**
  - Roadmaps on main, searched by keyword: Kummer, Lagrange resolvent, Cardano, Ferrari,
    ruler/compass, Wantzel, general polynomial, elementary symmetric, factorization pattern,
    Frobenius density.
  - All 383 open PRs, filtered by keyword. #986 and #3453 were read; neither overlaps.
  - Tau Ceti at the pin: the Kummer directory, and the `GaloisGroups` modules `Reduction`,
    `FactorDegrees` and `Degree`.
  - Mathlib at the pin: constructibility, the totient criterion, `algebraicIndependent_esymm`.
  - Section numbers of the suppliers: PolynomialGaloisGroups Layers 3, 5, 6 and 9;
    PolynomialGaloisGroupsPartIII 3.1–3.3; ClassicalArithmeticCompletion 7.71.
- **Form.** README lines are at most 100 characters; no code span is broken across lines; every
  Lean-like README code span occurs in `Suggested.lean` (the namespaced declarations included);
  `metadata.toml` contains only `topic`; no PR numbers appear in the README.

## Response to pre-review

FIX-I, 2026-12-07. Every item was checked again before it was applied: the supplier roadmaps on
`upstream/main`, Tau Ceti and Mathlib at the pins, the page images of Stewart pp. 28–29 and 234,
and the text of Stewart pp. 25–27 and 231, Escofier pp. 186–188 and Prasolov p. 218. The numbers
are in `notes/prereview_fixes.py` and its output. `Suggested.lean` compiles at the pins with 38
`sorry` warnings and nothing else.

**F01.** Fixed. The Check of 1.1 names the splitting fields `ℚ(2^{1/4})` and `ℚ(i 2^{1/4})`,
distinct, of degree 2 over `ℚ(√2)`, neither containing `i`.

**F02.** Fixed. The Check of 5.3 is restricted to characteristic 0 and goes through
`TauCeti.isSolvable_gal_of_natDegree_le_four` and part III 3.2; the same restriction is in
*Scope*, and the *Needs:* line of 5.3 names both.

**F03.** Fixed, and it is also the owner's decision (ROADMAP_PLANS.md §7). Dedekind's reduction
theorem is consumed from Number field arithmetic 3.10: a supplier contract, a *Scope* bullet, the
*Needs:* line and route of 7.2, the overview and the link. Galois groups of polynomials is
credited with Layer 5 for `Polynomial.factorDegrees` and with Layers 3 and 6 for cubics. body.md
and notes.md follow.

**F04.** Fixed. `TauCeti.kummerField_inf_comap_eq` and `TauCeti.finrank_eq_relIndex_inf_comap` are
in the *Needs:* line of 3.2, the supplier contracts (with their path), *Scope* and the `#check`
list. A paragraph in 3.2 says that they are the image statement for subfields of a finite Kummer
field and states what 3.2 adds. The route for inclusions uses the degree formula of the second
one. The route for the image does not use the first: with 3.1 the direct argument is shorter, and
a route that cited it would be decoration. 3.3 names
`CommGroup.card_monoidHom_of_hasEnoughRootsOfUnity`, with a `#check` and a contract.

**F05.** Fixed. `vieta_of_X_pow_four_add` is proved in `Suggested.lean` and described in 4.2 as
proved API. The module docstring lists the two prose corollaries of the README (uniqueness of
splitting fields, the geometric Gauss–Wantzel theorem) and the five proved lemmas; the quintic
Abel–Ruffini target and the multiset statements are gone. Counts: 38 Lean-named headlines, 38
`sorry`, 5 proved lemmas, 6 owned definitions.

**F06.** Fixed. `MvPolynomial.algebraicIndependent_esymm` is proved in `Suggested.lean`; 5.1
describes it as proved API and *Scope* no longer lists it as owned.

**F07.** Fixed. Both clauses are deleted from *Prior formalization*.

**F08.** Fixed. The two Lean-named headlines of 6.4 carry no Stewart locator; Theorem 20.13 is
cited only for the composed prose corollary. The text says that Stewart states the Fermat-prime
form, that the route differs from his proof, and that the exponent `m = 0` is allowed, which the
printed statement excludes.

**C01.** Fixed ("for natural numbers `a`, `b`"), also in the docstring.

**C02.** Fixed ("at a primitive `n`-th root of unity").

**C03.** Fixed. "430 pairs `(a, b)`". `X⁵ − 2X + 2` is kept as a plain Check that the route does
not apply (its group is `S₅`, of order 120 by sympy), and the negative control is
`X⁵ + 15X + 12`: Eisenstein at 3, one real root, group of order 20, patterns modulo the 427
primes `7 ≤ p < 3000` at 0.515, 0.237, 0.204 and 0.044.

**C04.** Fixed. The control of 3.3 uses `ℚ(2^{1/3}, ω)`, of degree 6 with group `S₃`.

**C05.** Fixed. `Rat.HeightOneSpectrum.primesEquiv` is under Mathlib; `TauCeti.primeCount` has its
path.

**C06.** Fixed: Cardano's roots on p. 27 and the remark that Stewart's `u`, `v` are the cubes;
the misprint `2p` for `2p²` in (1.12), confirmed on the page image; Escofier pp. 186–188;
"normal" in Proposition 20.4.

**C07.** Fixed. Prasolov p. 218 is cited as reporting Frobenius's theorem for irreducible `f`
without the value of the density.

**C08.** Fixed. The route of 3.3 says that Lang states the dual form and that the two are
equivalent by duality of finite abelian groups.

**N01.** Fixed. "completed" is dropped before the roadmap names.

**N02.** Fixed. `Polynomial.IsSplittingField.lift` and `Polynomial.IsSplittingField.algEquiv` in
the README, the contracts and the `#check` list.

**N03.** Fixed. body.md has the new counts, Number field arithmetic 3.10, the Kummer
intermediate-field theorems, the Mathlib counting lemma and the corrected credit for Layer 5.

**Q1.** Not decided; the draft is unchanged. Owner's question: should the eigenvector identity
and `(1, y) ∈ F` of 2.1 in the Galois case become remarks naming ClassicalArithmeticCompletion
7.71?

**Q2.** Not decided; 5.4 stays an `S₅` statement, with the remark on radicals consumed from part
III 3.2, in line with the owner's decision that Galois's theorem is consumed. Owner's question:
confirm.

Beyond the items: the *Needs:* lines of 4.1, 5.3 and 5.4 name the roadmap sections that their
text cites.

Owner's decision on `notes/`: the `notes/` directory and `notes.md` are not filed with the
roadmap. README.md no longer refers to the scripts in `notes/`; each Check keeps its computed
value. Suggested.lean and body.md had no such reference.

## Second revision

:robot: Conformance pass (Claude Opus 5.5), 2026-12-07, against the extended rules
(`ROADMAP-LESSONS.md`, section "lean-COMB wave 1 upstream reviews (2026-12-07)", and the addenda
of the drafting and fixing briefs). Pins: Mathlib `1b1ccf4`, Tau Ceti `2fd255d`; Tau Ceti main
read at `origin/main` `92cc747`; roadmaps read at `upstream/main` `aad422f`.

**House form.** `Suggested.lean` opens with `import Mathlib` and the five Tau Ceti modules that
declarations use (Kummer/Degree, GaloisGroups/Symmetric/Basic, ArithmeticDirichletSeries/
NaturalDensity, Polynomial/FactorDegrees, Perm/Partition). The `module` header, `public import`,
`@[expose] public section`, the eight Tau Ceti imports that served only `#check` lines and the
closing catalogue of 60 `#check` lines under a section header are gone. 26 `#check` pins remain,
in blocks of one to seven at the end of the layer that uses them, each under a `--` comment:
Mathlib route tools and names from the five imported modules, no core type, no duplicate. The
22 Tau Ceti names from other modules are in the docstrings of the statements whose routes or
remarks use them, with their files; all 22 were checked once more to exist at the pin (scratch
files in the work directory).

**README code spans.** The namespace blocks `IsSplittingField` and `MvPolynomial` are replaced by
dotted declaration names, so `IsSplittingField.exists_ringHom_extend`,
`MvPolynomial.permAlgEquivHom` and the like are the names that elaborate inside the roadmap
namespace; the two bare spans in *Scope* are qualified. A script splits every README code span
into identifiers and looks for each as a full name in `Suggested.lean`: all 150-odd Lean names
are found; the misses are file names and mathematical symbols.

**One-tactic probe.** `rfl`, `simp`, `decide`, `omega`, `ring`, `tauto` and `exact?` were tried
on every `sorry`. None closes. On ten statements `exact?` runs out of heartbeats or fails, and
the other six tactics fail; `tauto` runs out of heartbeats on the density theorem. The three
statements about `genericPolynomial` were probed again after its definition changed. Three
statements that are short compositions were then proved and are API, not targets:
`IsSplittingField.exists_ringHom_extend` (Mathlib's `Polynomial.IsSplittingField.lift` with `M`
a `K`-algebra through `σ`), `ferrari_prod` and `ferrari_sum` (from `vieta_of_X_pow_four_add`).
The module docstring names 18 headline theorems, 17 further admitted statements and 8 proved
ones; the README and body.md no longer call every theorem a headline.

**Summary and `Suggested.lean`.** The Summary names the theorem of Gauss and Wantzel in its
geometric form. It is now `isRulerCompassConstructible_exp_iff`, proved from the three admitted
statements it composes.

**No duplication.**
- Demoted: `MvPolynomial.algebraicIndependent_esymm`. Tau Ceti main proves it after the pin, for
  `n ≤ |σ|` variables (`TauCeti/RingTheory/MvPolynomial/Symmetric/FundamentalTheorem.lean`). The
  proved lemma is removed; 5.1 states the fact in prose as a step of the route of 5.3, from two
  Mathlib lemmas, which are pinned. body.md names the declaration.
- Consumed at the pin: Mathlib's `Polynomial.freeMonic` is the free monic polynomial with
  indeterminate coefficients. `genericPolynomial` is now its image over the field of fractions,
  so the variable `k` is the coefficient of `Xᵏ`; Conventions, 5.3 and the contracts say so.
  The three statements about it are unchanged otherwise.
- Consumed at the pin: Tau Ceti's
  `TauCeti.IntermediateField.exists_sq_mem_range_adjoin_simple_eq_of_finrank_eq_two` is the
  step "a quadratic extension is generated by a square root" of 6.3; it is in the *Needs:* line,
  the route and the contracts.
- No other Lean-named target is in Mathlib at the pin or on Tau Ceti main, verbatim or in a more
  general form. `TauCeti.IsAlgClosed.exists_ringEquiv_extend` on main is Steinitz's theorem for
  algebraically closed fields, a different statement with the same final name. The files
  `TauCeti/FieldTheory/AbelRuffini.lean`, `AbelRuffini/PrimeDegree.lean` and
  `Kummer/Solvable.lean` on main are Galois's theorem and its prime-degree corollary, already
  under "Related Tau Ceti work after the pin"; none states the general polynomial, Abel–Ruffini
  for it, or the group `S₅` of `X⁵ − aX + b`. `Kummer/Cyclic.lean` on main adds two lemmas next
  to 2.2, now listed in body.md.

**Content search of the owned definitions** (pinned Tau Ceti, Tau Ceti main, Mathlib, and all
933 roadmaps on main).
- `lagrangeResolvent`: no definition in the libraries; ClassicalArithmeticCompletion 7.71 on
  main (already in *Scope*; the owner question Q1 stands).
- `MvPolynomial.permAlgEquivHom`, `MvPolynomial.symmetricSubfield`: no action on the field of
  rational functions and no fixed-field statement. Tau Ceti has the renaming action on integer
  polynomials with `MvPolynomial.renameStabilizer`, now named in *Scope*.
- `genericPolynomial`: `Polynomial.freeMonic` (above). ArithmeticDynamics 5.59 on main (Odoni's
  theorem) contains, as its first level, the group `S_d` of the general polynomial for `d ≥ 2`
  and `(d, char k) ≠ (2, 2)`; it is now named in *Scope*, in the contracts and in body.md.
- `IsRulerCompassConstructible`, `constructibleField`: nothing in the libraries or on main.
  The nearest objects are Tau Ceti's `TauCeti.Multiquadratic.sqrtTower` and the Multiquadratic
  roadmap (radicands in the base field), now named in *Scope*.

**Other rules.** README.md, Suggested.lean and body.md do not mention `notes/` or `notes.md`.
All nine reference links resolve to roadmaps on `upstream/main`. Lines are at most 100
characters. body.md has the new counts, the five imported modules, the new suppliers and the
demotion.

**Counts.** 35 admitted statements (35 `sorry`): 18 headline theorems and 17 supporting
statements; 8 proved statements; 6 owned definitions; no local copies. `Suggested.lean` compiles
at the pins with only the 35 `sorry` warnings.

**Owner questions.** Q1 (Galois-case statements of 2.1 against ClassicalArithmeticCompletion
7.71) and Q2 (5.4 as a statement about `S₅`) are not decided; the draft is unchanged on both.
New, Q3: ArithmeticDynamics 5.59 implies the Galois-group statement of 5.3 for `d ≥ 2` and
`(d, char k) ≠ (2, 2)`. The draft keeps `hasFullSymmetricGaloisGroup_genericPolynomial` as a
target (every degree and field, classical route, needed for Abel–Ruffini) and names 5.59 in
*Scope*. Should it instead be demoted to a remark, or 5.59 be consumed?

## Third revision

:robot: Owner's decisions on Q1–Q3 applied (Claude Opus 5.5), 2026-12-07. Roadmaps read at
`upstream/main`; pins as in the second revision.

**Q3: the Galois group `Sₙ` of the general polynomial (5.3).**
- What ArithmeticDynamics 5.59 states: for `d ≥ 2` and a field `k` with `(d, char k) ≠ (2, 2)`,
  `G(x) = x^d + s_{d−1}x^{d−1} + ⋯ + s₀` over `k(s₀, …, s_{d−1})` has `G_n(G, 0) = Aut(T^d_n)`
  for every `n`, with every iterate separable (first line of its proof). Its 5.42 identifies the
  level group, for a separable iterate, with `Polynomial.Gal` acting through `galActionHom` on
  the roots. At `n = 1` the tree has the `d` roots as its only level, so the statement is:
  `G` is separable and every permutation of its roots comes from the Galois group. That is
  Tau Ceti's `Polynomial.HasFullSymmetricGaloisGroup` verbatim.
- Comparison of forms: `genericPolynomial F n` is `Polynomial.freeMonic F n` over the field of
  fractions, `Xⁿ + ∑_{k<n} t_k Xᵏ`; with `s_k` the variable `k` it is 5.59's `G` literally. No
  transport is needed.
- Done: the Galois group is a prose corollary of 5.59 in 5.3, with this route. 5.59 and 5.42
  are in the *Needs:* line, the contracts, Scope, the Summary and body.md. The route of
  Abel–Ruffini (`n ≥ 5`, where the exception `(2, 2)` cannot occur) takes the group from 5.59
  through `Polynomial.HasFullSymmetricGaloisGroup.nonempty_mulEquiv`, and irreducibility from
  the target below; every step has an owner.
- The cases 5.59 does not cover, computed: `n = 0`: the polynomial is `1`, separable, no roots,
  true. `n = 1`: `X + t₀`, separable, one root, true. `(n, char) = (2, 2)`: `X² + t₁X + t₀` has
  derivative `t₁ ≠ 0` and is irreducible, so it is separable with group `S₂`; true (the
  discriminant `t₁²` is a square, which is why the discriminant test does not see it). The
  remainder is true but is not a target worth a name: two trivial cases and one quadratic. It is
  a remark of 5.3 with a one-line reason per case; the quadratic uses
  `irreducible_genericPolynomial`, `Polynomial.separable_iff_derivative_ne_zero` and
  `TauCeti.isPretransitive_iff_irreducible`. No route uses these cases.
- Removed from `Suggested.lean`: `hasFullSymmetricGaloisGroup_genericPolynomial`;
  `MvPolynomial.exists_irreducible_hasFullSymmetricGaloisGroup` (group `Sₙ` of `∏(X − tᵢ)` over
  `F(s)`: the same statement in another form, by the isomorphism of 5.1); and
  `hasFullSymmetricGaloisGroup_map_iff`, the transport step of the old route, which no route
  uses any more.
- `irreducible_genericPolynomial` stays a target, for `n ≥ 1` and every field. 5.59 does not
  state it. Its old route went through the Galois group; the new one does not: Gauss's lemma for
  the monic polynomial over `F[a₁, …, aₙ]`, the specialization to `Xⁿ + t`, and Eisenstein at
  `(t)`. The three Mathlib lemmas are pinned. No source states irreducibility (Lang's Example 4,
  p. 272, and Stewart's Theorem 18.15, p. 210, were reread: both state the group only), so the
  bullet has a route and no locator.
- 5.2 (fixed field of `Sₙ`, degree `n!`) is unchanged; 5.59 does not state it. 5.1 is no longer
  a step of a route; it and 5.2 enter 5.3 through a Check (the degree `n!` agrees with `Sₙ` in
  every case). For the owner: 5.2 with 5.1 and Tau Ceti's criterion would prove the group `Sₙ`
  for every degree and field without 5.59; the README says so only through that Check.
- Found while editing the Checks of 5.3: "`n = 3`: the discriminant is not a square" was stated
  for every field, but in characteristic `2` the discriminant of the general polynomial is a
  square for every `n`. The Check now carries `2 ≠ 0`, and a Check for `(2, 2)` is added.

**Q1: 2.1 against ClassicalArithmeticCompletion 7.71.**
- What 7.71 states: for `L/K` finite Galois with group `G`, a field `E ⊇ L` and a character
  `χ : G → E^×`, the resolvent `⟨a | χ⟩ = ∑_σ χ(σ⁻¹)σ(a)`; `⟨τ(a) | χ⟩ = χ(τ)⟨a | χ⟩`; the
  resolvent at the trivial character is the trace; additivity; the resolvend; the normal-basis
  criterion. It does not state that `(η, y)ⁿ` or `(η, y)(η⁻¹, y)` lies in the base field, and
  it has no inversion formula.
- Demoted to remarks of 2.1 naming 7.71: the eigenvector identity in the Galois case
  (`χ(σᵏ) = η⁻ᵏ`, `τ = σ`, with `σ((η, y)) = (η, σ(y))`), and Escofier's property 2,
  `(1, y) ∈ F` (the trace). The first conjunct of `lagrangeResolvent_mem_range` is removed.
- Stays: `lagrangeResolvent_mem_range` with `(η, y)ⁿ ∈ F` and `(η, y)(η⁻¹, y) ∈ F`;
  `sum_inv_pow_mul_lagrangeResolvent`; `exists_lagrangeResolvent_ne_zero`;
  `adjoin_lagrangeResolvent_eq_top`.
- `lagrangeResolvent_apply_mul` (every automorphism with `σⁿ = 1` of an arbitrary extension,
  which 7.71 does not give) is no longer admitted: it is proved in `Suggested.lean` by shifting
  the sum (ten lines) and is API. So no target of 2.1 overlaps 7.71.
- New Check in 2.1: `(1, y) = 12` for the `y` of the Checks, which is its trace.

**Q2.** 5.4 is unchanged.

**Counts.** 31 admitted statements (31 `sorry`): 17 headline theorems and 14 supporting
statements; 9 proved statements; 6 owned definitions; no local copies. The one-tactic probe was
rerun on the two statements whose text or surroundings changed (`lagrangeResolvent_mem_range`,
`irreducible_genericPolynomial`): nothing closes them. `Suggested.lean` compiles at the pins
with only the 31 `sorry` warnings. Lines are at most 100 characters; every Lean name in a README
code span occurs in `Suggested.lean`; README.md, Suggested.lean and body.md do not mention
`notes/`.

