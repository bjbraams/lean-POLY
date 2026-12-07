<!-- 2026-12-07 independent pre-review of the draft ~/lean-POLY/Roadmaps/PolynomialsOverFiniteFields (tag PR-G) -->
Pre-review of the draft `PolynomialsOverFiniteFields` (README.md, Suggested.lean, metadata.toml,
body.md), against Mathlib `1b1ccf4`, Tau Ceti `2fd255d` (pin) and Tau Ceti `origin/main` `92cc747`
(2026-12-07, newest local ref, not fetched), roadmap main `2e1ba61`, 383 open PRs (titles; #3453
read).

Verdict: CHANGES NEEDED

**Summary.** No Lean statement was found false: every statement of Layers 2–4 was recomputed
exhaustively or on samples (scripts in the scratch directory), and the others were checked at the
degenerate cases by hand. Changes are needed for ownership and bookkeeping. Current Tau Ceti main
proves four Lean-named items verbatim or in a stronger form (the upper bound, the real lower bound,
the definition of primitive polynomials and their count), and the same bounds are stated on main in
FiniteReductiveGroups 5.1. `depends on: #3453` is listed although no route consumes that PR. Two
route steps have an owner the README does not name (CurvesOverFiniteFields 1.4) or no owner at the
pin (additive polynomials have `p`-power exponents). One Check has wrong numbers, one bullet
attaches conclusions that are not in its theorem, four locators are wrong, and `Suggested.lean` is
not in the house form. `notes/` and `notes.md` are not referred to by README.md, Suggested.lean or
body.md.

## Findings

1. **F01** (P1) Four Lean-named items duplicate current Tau Ceti main; three more are one step
   from it

   Searched: Mathlib at the pin (no duplicate of any headline) and Tau Ceti `origin/main`.

   Demote (main's statement is the same or stronger):
   - `Polynomial.mul_ncard_monicIrreduciblesOfDegree_le` (README 141, Suggested 113): main
     `Polynomial.mul_ncard_monicIrreduciblesOfDegree_le`,
     `TauCeti/FieldTheory/Finite/Irreducible/Count.lean:146`. Same name, same statement.
   - `Polynomial.le_mul_ncard_monicIrreduciblesOfDegree` (README 145, Suggested 123): main
     `Polynomial.pow_sub_two_mul_pow_le_mul_ncard_monicIrreduciblesOfDegree`, same file `:163`,
     `q^n − 2 q^(n / 2) ≤ n N` in `ℤ` with the natural-number exponent. Main is stronger: ours
     follows by `q^⌊n/2⌋ ≤ q^(n/2)`.
   - `Polynomial.IsPrimitivePolynomial` and its unfolding lemma (README 304, Suggested 236, 240):
     main `Polynomial.IsPrimitivePolynomial`, `Polynomial.isPrimitivePolynomial_iff`,
     `TauCeti/FieldTheory/Finite/PrimitivePolynomial.lean:91, 96`. Same body, same name.
   - `Polynomial.natDegree_mul_ncard_isPrimitivePolynomial` (README 312, Suggested 265): main
     `Polynomial.totient_eq_mul_ncard_isPrimitivePolynomial`, same file `:226`. Same statement
     with the two sides exchanged, for every `r`.

   Not verbatim; main has a weaker form, a special case or the ingredients (no demotion by the
   owner's rule, but each is now a short corollary):
   - `Polynomial.pow_lt_mul_ncard_monicIrreduciblesOfDegree_add` (strict, in `ℕ`): main's `:163`
     is the non-strict form in `ℤ`. Main is weaker by the strictness only.
   - `Polynomial.isPrimitivePolynomial_iff_exists_minpoly_eq`: main
     `Polynomial.isPrimitivePolynomial_minpoly` (`PrimitivePolynomial.lean:150`) is the direction
     from the element to the polynomial; the converse composes
     `Irreducible.exists_aeval_eq_zero_of_natDegree_dvd_finrank`
     (`TauCeti/FieldTheory/Finite/Irreducible.lean:67`) and
     `Polynomial.isPrimitivePolynomial_iff_orderOf_eq` (`PrimitivePolynomial.lean:104`). Main has
     one direction only.
   - `Polynomial.order_eq_orderOf_of_aeval_eq_zero`: main `Irreducible.orderOf_eq_orderOf_root`
     (`TauCeti/RingTheory/AdjoinRoot/Basic.lean:741`), for a root in any nontrivial commutative
     `K`-algebra (more general than our field `L`), composed with our own `order_eq_orderOf_root`.
   - `Polynomial.X_pow_card_pow_sub_X_eq_prod`: main
     `mem_normalizedFactors_X_pow_card_pow_sub_X_iff` (`Finite/Irreducible.lean:54`) and
     `Polynomial.separable_X_pow_card_pow_sub_X` (`Finite/Polynomial.lean:50`) give the same
     content in membership form; the product form is not on main.
   - `Polynomial.order_dvd_card_pow_sub_one`: main
     `Irreducible.pow_card_pow_natDegree_sub_one_eq_one` (`Finite/MinpolyOrbit.lean:186`) is the
     root form.
   - `Polynomial.natCard_gal_eq_lcm`: main `TauCeti.finrank_splittingField_X_pow_card_pow_sub_X`
     (`Finite/Polynomial.lean:156`) is the special case `f = X^(qⁿ) − X`.

   Smallest fix: take the four demoted items out of the Lean-named targets and out of the counts.
   The README may name nothing post-pin, so 3.4 needs a decision (Question 1). If
   `order_eq_orderOf_of_aeval_eq_zero` stays, state it for `[CommRing L] [Nontrivial L]`.

2. **F02** (P2) The bounds of 2.1 are also stated on main, in FiniteReductiveGroups 5.1

   `git show upstream/main:…/FiniteReductiveGroups/README.md`, lines 1512–1513 and 1521–1522:
   `N*_q(n) = n⁻¹ Σ_{d∣n} μ(n/d)(q^d − 1)` and `(q^n − 2q^{n/2})/n ≤ N*_q(n) ≤ q^n/n` for
   `n ≥ 2`, with a route. For `n ≥ 2`, `N*_q(n) = N_q(n)`. README 696–699 names this neighbour and
   still owns the same two bounds (141, 145). body.md line 37 says no roadmap on main states the
   bounds for `N_q(n)`. Fix: with F01, 2.1 keeps only what neither has (the density bound for every
   `n ≥ 1`, the strict integer form if the owner wants it, 2.2); the two bounds become consumed
   facts; correct the sentence in body.md.

3. **F03** (P2) `depends on: #3453` although no route consumes it; "open roadmap" in the README

   body.md 25–27: the PR is "named in *Scope* … The routes of this roadmap do not rest on it",
   then `- depends on: #3453`. The owner's rule lists a depends-on entry only for an open pull
   request that a route consumes. README 39 and 683 say "the open roadmap
   RiffleShufflesAndFiniteFieldPolynomials 2.1": "open" is a status word. Fix: delete the
   depends-on line; in the README name the PR by title without "open". (Checked: #3453 §2.1 exists
   and proves `ncard_monicIrreduciblesOfDegree_eq_card_isLyndon` with Gauss's identity on its
   route.)

4. **F04** (P2) The Dickson evaluation identity in the route of 4.3 is owned on main

   README 442–443: "`D_k(y + a/y, a) = y^k + (a/y)^k`, Mathlib's evaluation identity generalized
   from `a = 1` to `a ≠ 0`". CurvesOverFiniteFields 1.4 on main (lines 225–227) has the target
   "for every commutative ring and `x y = a`, prove `(dickson 1 a n).eval (x + y) = x^n + y^n`".
   README 693–695 mentions 1.4 only for Weil polynomials. Fix: `*Needs:*` of 4.3 and a
   `### From CurvesOverFiniteFields` contract cite 1.4 for this identity; body.md lists it under
   suppliers on main. (Post-pin main proves it: `Polynomial.dickson_one_eval_add`,
   `TauCeti/RingTheory/Polynomial/Dickson.lean:69`; the pinned file has only the second-kind
   `dickson_two_eval_add`. That belongs in body.md.)

5. **F05** (P2) The route of 5.3 uses a step with no owner at the pin, and attributes itself to
   the wrong proof

   README 536: "An additive polynomial over a field of characteristic `p` has only exponents that
   are powers of `p`". Neither Mathlib nor Tau Ceti at the pin has this
   (`TauCeti/Algebra/Polynomial/AdditivePolynomial.lean` at `2fd255d` has no such lemma); main has
   it post-pin as `Polynomial.aeval_C_X_add_Y_eq_iff_mem_span` (same file `:138`). By the owner's
   rule the step must be owned here: a prose target with its route (`(a+b).choose a · f_{a+b} = 0`
   for `a, b ≥ 1`, and `p ∣ C(n, k)` for all `0 < k < n` forces `n = p^j`). Also README 538 says
   the route is "Theorem 3.52 and its proof through Lemma 3.51, pp. 109–110", but that proof
   (p. 110) is by the determinant of Lemma 3.51, which README 753 puts in *Beyond this roadmap*.
   Fix: say "route differs from Lidl–Niederreiter".

6. **F06** (P2) The numbers of the Check of 2.2 are not the maxima over the stated range

   README 187–189: "Over prime powers `q ≤ 128` and `n ≤ 40`, the largest error … is `0.25`,
   `0.091`, `0.0093` and `6.8 · 10⁻⁵` for `M = 10, 10², 10⁴, 10⁸`". Recomputed over all 44 prime
   powers `q ≤ 128`, `1 ≤ n ≤ 40` (`chkA.py`): `0.25` at `(2, 4)`, `0.0909` at `(11, 2)`,
   `0.00990` at `(101, 2)`, `9.80 · 10⁻⁵` at `(101, 4)`. `notes/irreducibles.out` line 22 says 18
   prime powers were used. Fix: `0.0099` and `9.8 · 10⁻⁵`, or name the 18 values of `q`.

7. **F07** (P2) The bullet of `rootMultiplicity_eq_natTrailingDegree` attaches two conclusions
   that are not in the theorem

   README 500–504 and the docstring (Suggested 457–459): the multiplicity is
   `natTrailingDegree L`, "which is a power of `q`, and `1` exactly when the coefficient of `X` is
   nonzero". The Lean conclusion (Suggested 463) is only the equality. Fix: move the two clauses to
   a prose bullet (both are immediate from the support condition), or add them as conjuncts.

8. **F08** (P2) Four locators do not carry the cited content

   Read in the PDF (printed page = PDF index − 14):
   - README 251–253, `natDegree_eq_orderOf_card`, "Theorem 3.3, p. 84": Theorem 3.3 is the order
     of a root. The degree statement is the last sentence of Theorem 3.5, p. 85.
   - README 218–220, the general order formula, "Theorem 3.9, p. 86": Theorem 3.9 is the coprime
     product. The formula `ord(f) = e p^t` is Theorem 3.11, p. 87 (not in *References*).
   - README 312–314, the number of primitive polynomials, "the remark after Theorem 3.16, p. 89":
     that remark is about `f(0) ≠ 0` ruling out `x` for `q = 2`. The count is posed as
     Exercise 3.20, p. 141; here it is the corollary of 3.3 that the route gives.
   - README 177–180, uniform asymptotics, "the remark after Example 3.26, p. 93": the remark is
     the crude estimate showing `N_q(n) > 0`; it has no limit statement. Give the route only.

   body.md line 5 says every locator was checked. All other Lidl–Niederreiter, von zur
   Gathen–Gerhard, Lang, Prasolov and Pohst–Zassenhaus locators were found with the cited content.

9. **F09** (P2) `Suggested.lean` is not in the house form, and its docstring disagrees with the
   README

   - Lines 1–29, 62: `module`, `public import`, `@[expose] public section`. House form
     (ROADMAP-LESSONS, 2026-12-07): first line `import Mathlib`, then the `TauCeti.*` modules used.
   - Five of the six Tau Ceti imports serve only `#check` lines (`AdditivePolynomial`,
     `Finite.Irreducible`, `Finite.MinpolyOrbit`, `Finite.PowerSums`,
     `GaloisGroups.FrobeniusOrbits`); only `Monic.Irreducible` occurs in a statement.
   - Lines 559–618: a closing catalogue of 58 `#check` lines under a header with no declaration,
     including core types (`Finset`, `Fintype`, `Nat.card`, `ZMod`, `MvPolynomial`, `orderOf`,
     `minpoly`, `Set.ncard`, `Module.finrank`).
   - Docstring 42–47 lists prose targets that the README does not have: "the product form of the
     order in 3.2 (induction from `order_lcm`)", "the corollary on reduced degrees in 4.2 (the case
     `t = 1`)", and the count `q!` "in 4.2" (a Check of 4.1 in the README, line 375). It omits the
     README's prose bullet on Hermite's criterion over all `t` (400). Make the list equal to the
     README's.
   - Docstring 38 and body.md 46 call the prose items "targets of the same standing"; three of
     them are library facts by the README's own words (README 88–90 `galois_poly_separable`,
     361–363 `Finite.injective_iff_bijective`, 643–645 Mathlib and Tau Ceti). Call those remarks.

10. **F10** (P2) Scope names the wrong owner for Dedekind's theorem, and 7.1 restates a target of
    the completed roadmap

    README 700–701: "Dedekind's reduction theorem … is Layer 5 of the completed [Galois groups of
    polynomials] roadmap". That README, Layer 5 (lines 1056–1058): "This layer does **not** prove
    Dedekind's factorization theorem. Number Field Arithmetic Layer 3.10 owns it, as
    `exists_gal_fullCycleType_eq_factorizationType`". Layer 5 does own "Factor degrees are
    Frobenius orbit sizes" (lines 1108–1112), which is Tau Ceti's
    `fullCycleType_eq_map_natDegree_normalizedFactors` and the content of README 643–645. Fix:
    cite Number Field Arithmetic 3.10 for Dedekind, and PolynomialGaloisGroups Layer 5 for the
    cycle type; drop "completed" (a status word).

## Small corrections (non-blocking)

1. **C01** `exists_isHomogeneous_eval_eq_zero_iff` does not need `hn`. At `n = 0` take `f = 0`
   (homogeneous of every degree; the only `x : Fin 0 → K` is `0`). Drop `hn` or say why it is kept.

2. **C02** `*Needs:*` and *Dependencies* lines do not match the routes. 2.1 lists
   `TauCeti.exists_monic_irreducible_natDegree_eq` and Möbius inversion, which its route does not
   use (the latter serves a consumed remark). 3.2 lists `Polynomial.cyclotomic` (first used in
   3.3). 6.2 uses the Tau Ceti existence lemma in its route (614) but does not list it, while the
   Layer 6 *Dependencies* (627) says "Layer 1 for the existence of `𝔽_{q^n}`", which Layer 1 does
   not prove. Layer 3 and Layer 4 *Dependencies* name Layers 1 and 3, which no `*Needs:*` line of
   those layers cites. Mathlib at the pin has `FiniteField.Extension` with
   `FiniteField.finrank_extension` (`Mathlib/FieldTheory/Finite/Extension.lean:81`), the direct
   supplier for 6.2.

3. **C03** Route of 4.2 (README 405–407): with the hypothesis `∑ a(c)^(q−1) ≠ 0` (the Lean form;
   Lidl–Niederreiter have `= −1`) every fibre count is congruent to the same nonzero residue
   `−S_{q−1}`, not to `1`. The conclusion stands (each fibre is nonempty and the counts sum to
   `q`); reword, and say that the statement weakens the source's condition.

4. **C04** body.md. Line 44 lists `Polynomial.monicIrreduciblesOfDegree_one` as post-pin; it is at
   the pin (`TauCeti/RingTheory/Polynomial/Monic/Irreducible.lean:80` at `2fd255d`). The post-pin
   list lacks `Irreducible.orderOf_eq_orderOf_root`, `Polynomial.dickson_one_eval_add`,
   `Polynomial.aeval_C_X_add_Y_eq_iff_mem_span`, `mem_normalizedFactors_X_pow_card_pow_sub_X_iff`,
   `Irreducible.pow_card_pow_natDegree_sub_one_eq_one` and `rabin_iff_irreducible`
   (`Finite/Irreducible/Rabin.lean:63`). Counts: `Suggested.lean` has 57 theorems (48 admitted, 5
   proved API, 4 unfolding lemmas) and 5 definitions; the "53" omits the unfolding lemmas without
   saying so. Recount after F01.

5. **C05** README 415–416: "`qᵠ`" should be `q^q`; "the five criteria" counts Corollary 7.5,
   which is a necessary condition, not a criterion equivalent to bijectivity.

6. **C06** README 295–296: "since `p` has multiplicative order `0` in `ZMod p`": the theorem uses
   `q`, and for `q = 4`, `e = 2` it is `q` that is `0` in `ZMod e`.

7. **C07** README 763–764: "against later Mathlib and Tau Ceti revisions" speaks of later
   revisions; give the lean-POLY pins or drop the clause. The "not there" lists omit Lemma 7.3,
   Theorem 7.6 and `order_lcm`.

8. **C08** `injective_iff_sum_pow`, `isPermutationPolynomial_iff_sum_addChar` and
   `isPermutationPolynomial_X_pow_add_C_mul_X_iff` carry both `[Finite K]` (from the section
   variable) and `[Fintype K]` (PP.lean output). State them under `[Fintype K]` alone.

9. **C09** README 88–89: the squarefreeness of `X^(qⁿ) − X` is in the proof of Theorem 3.20,
   p. 91 (`g′ = −1`), not Theorem 2.14, p. 52 (simple roots of one irreducible polynomial).

## Format notes (non-blocking)

1. **N01** README 236: `2^7 − 1` stands outside a code span.
2. **N02** README 36–40: the Summary carries ownership bookkeeping (who owns Gauss's identity),
   which belongs in *Scope and ownership* only.
3. **N03** Suggested 313: `show` restates the goal in the proof of `isPermutationPolynomial_X`.
4. **N04** `IsPrimitivePolynomial` is defined for every field (Suggested 232–237); for infinite
   `K` it holds of every monic irreducible polynomial with a root of infinite order. The
   Conventions bullet (README 64–66) should say it is meant for finite `K`.

## Questions for the author

1. After F01, 3.4 keeps `isPrimitivePolynomial_iff_order_eq`, Theorem 3.18 and perhaps the
   minimal-polynomial form, all stated with a definition that exists only post-pin. Keep a
   definition in `Suggested.lean` as a non-owned carrier (the README then describes it in
   Conventions without a target), or move these three to a later revision that imports main's?
2. Keep the product formula 1.1 as a Lean-named target? It is a route step of
   CharacterSumsOverFiniteFields 3.2, ComputationalNumberTheory 0.15 and #3453 2.1, and main has
   its membership form.
3. Keep the strict integer bound, whose only content beyond main is strictness?
4. README 701–702 assigns "the density of factorization patterns modulo primes" to "a roadmap on
   solving equations by radicals". Is that the intended home?
5. Carried from the draft: the border for Dickson polynomials with the sibling draft on polynomial
   decomposition.

## Source issues

- The four locators of F08 and the one of C09.
- The route of 5.3 is not the source's proof (F05).
- Lidl–Niederreiter, Theorem 3.5, counts `2` at `m = e = 1` (it includes `x`); README 291–292 says
  so. Lemma 3.6 and Lemma 6.10 are stated in the source for `c ≥ 1` and `d < n`; the wider forms
  here were checked (`c = 0`; `d = n` forces `W₁ = W₂`).

## What was checked

- Compilation: `scratch_poly/compile.sh` on a copy: 48 `sorry` warnings, no error, no other
  warning. One-tactic probe (`first | rfl | simp | omega`) on every `sorry`: none closes.
  `pp.numericTypes` listing of all 62 declarations: no `ℕ`-typed bound binders, no absorbed
  trailing terms, casts as intended.
- Pins: all six Tau Ceti paths and every supplier name exist at `2fd255d` / `1b1ccf4`; every
  Lean-like code span of the README occurs in `Suggested.lean`; no post-pin name in the README.
- Statements recomputed (`chkA.py`, `chkB.py`, `chkD.py` in the scratch directory): bounds and
  density for all 44 prime powers `q ≤ 128`, `n ≤ 40`; `order` API, `order_lcm`, `order_reverse`,
  `order_pow`, the count by order for `e < 80` (also `e` not prime to `q`, `e = 0`), the order
  form of primitivity without irreducibility, the count and Theorem 3.18 on all polynomials of
  degree `≤ 6, 4, 3, 3` over `𝔽₂, 𝔽₃, 𝔽₄, 𝔽₅`; Lemma 7.3 in the `≠ 0` form, Theorems 7.4, 7.6,
  Corollary 7.5, monomials, 7.10, 7.11 and Dickson (`k < 40`, all `a ≠ 0`, `k = 0`) for
  `q ∈ {2, 3, 4, 5, 7, 8, 9, 11}`. All negative controls named in Layers 2–4 fail as claimed.
- Degenerate cases by hand: `n = 0`, `f = 0`, units, `f = X`, `e = 0, 1`, `q = 2`, `m = 0`,
  `d ≥ n`, empty families, `W = ∅`, `L = 0`.
- Sources: 43 Lidl–Niederreiter locators, von zur Gathen–Gerhard 14.2 and 14.38, Lang V 5.5,
  Prasolov 5.4.5, Pohst–Zassenhaus (9.40), each read in the PDF.
- Owners: the eight linked roadmaps exist on main with the cited sections; keyword search of all
  READMEs on main; titles of the 383 open PRs; lean-POLY at `ee86ee8` (six modules, no `sorry`).
- `notes/`, `notes.md`: not referred to in README.md, Suggested.lean or body.md.

**Not verified.** The Checks of Layer 5 and 6.1 that report random experiments (README 490–491,
516–517, 545–546, 591–593, including "580 of the 807 systems"), the list of norm forms (620–621)
and the count `q!` (375–376) were not recomputed. Open PRs other than #3453 were searched by title
only.

## Response to pre-review

Each item was verified before it was acted on: Tau Ceti main at `92cc747`, the roadmap repository
at `2e1ba61`, the PDFs, and a recomputation (`notes/fix_checks.py`).

- **F01** fixed. Confirmed on Tau Ceti main. No longer Lean-named: the upper bound
  `n N_q(n) ≤ qⁿ`, the real-exponent lower bound, the unfolding lemma of `IsPrimitivePolynomial`
  and the count of primitive polynomials. Gauss's identity and `d N_q(d) ≤ q^d` are steps of the
  route of 2.1; the primitive count is "not a target" in Scope. `IsPrimitivePolynomial` stays as
  a non-owned local definition with the body of main; body.md names the main declarations and
  says it is to be replaced when the pin advances. `order_eq_orderOf_of_aeval_eq_zero` is kept
  and generalized to a nontrivial commutative algebra (main has only the `AdjoinRoot` form).
  Kept because main has a weaker or different form: the strict integer bound, the density, the
  uniform asymptotics, the product formula, the minimal-polynomial form of primitivity (main has
  one direction), `order_dvd_card_pow_sub_one`, `natCard_gal_eq_lcm`, `IsLinearized.aeval_add`.
- **F02** fixed. FiniteReductiveGroups 5.1 is credited in Scope and body.md; the two classical
  bounds are not targets.
- **F03** fixed. No depends-on entry; no status words in the README.
- **F04** fixed, with a correction of the premise: the identity is at the pin in Tau Ceti as
  `Polynomial.dickson_one_eval₂_add` (`TauCeti/Algebra/Polynomial/Dickson.lean`). 4.3 consumes
  it; Scope credits CurvesOverFiniteFields 1.4 and ArithmeticDynamics 6.25; Mathlib's
  `dickson_one_one_eval_add_inv` is no longer used.
- **F05** fixed. 5.3 has the route by induction on the dimension
  (`∏_c (P − cδ) = P^q − δ^(q−1) P`), from Mathlib's roots of `X^q − X`, and says that it differs
  from the proof of Lidl–Niederreiter. The route step was checked on every subspace of five
  small fields.
- **F06** fixed. The maxima are `1/4`, `1/11`, `1/101`, `1/10201` at
  `(4, 2), (11, 2), (101, 2), (101, 4)`. The Checks of Layer 5, 6.1, 6.2 and the count `q!` are
  now exhaustive computations that name their instances and values.
- **F07** fixed. The statement and its bullet carry the equality only; the power of `q` and the
  number of distinct roots are prose corollaries.
- **F08** fixed. Theorem 3.5 (last sentence), the remark after Theorem 3.9, Theorem 3.11 and
  Exercise 3.20 replace the wrong locators; the limit statement has no locator; Theorem 2.14 and
  "the remark after Example 3.26" are gone.
- **F09** fixed. `import Mathlib` and one Tau Ceti module; no closing catalogue; 20 supplier
  pins under `--` comments after the statements that use them, none twice, none of a core type;
  Tau Ceti names of modules not imported are named in docstrings; the module docstring names
  the headline theorems and the eight proved statements.
- **F10** fixed. Dedekind's theorem is credited to NumberFieldArithmetic 3.10; the cycle type
  statement is a remark that cites Layer 5 of PolynomialGaloisGroups.
- **C01** fixed: `hn` dropped, `n = 0` is a Check. **C02** fixed: every Needs and Dependencies
  line was rewritten from the routes. **C03** fixed: the route of 4.2 shows that every fibre
  count has the same nonzero residue. **C04** fixed in body.md (counts, post-pin list, no
  "consumes Layers 1–3": the sibling draft on factorization uses only Mathlib's divisibility
  criterion). **C05**, **C06** fixed. **C07** fixed; the "not there" lists of *Prior
  formalization* were also corrected against `ee86ee8`. **C08** fixed: the three statements
  assume `[Fintype K]` only. **C09** fixed.
- **N01**–**N04** fixed.
- **Questions 1–5** are not decided; the draft is as it was on each. Question 1: the draft keeps
  the carrier definition. A further question: main's `Polynomial.aeval_C_X_add_Y_eq_iff_mem_span`
  characterizes additive polynomials; `IsLinearized.aeval_add` is a consequence in another form
  and was kept.
- Compilation after the fix: 45 `sorry` warnings, no error, no other warning; 53 theorems (45
  admitted, 8 proved), 4 owned definitions and 1 that is not owned. The one-tactic probe closes
  none of the 45.

## Third revision

Owner decisions on questions 2 and 3 and on `IsLinearized.aeval_add`, with the test: a statement
that is a one-step consequence of something Tau Ceti main (`origin/main` at `92cc747`) or the pin
already proves is not a target.

- **Question 3, the strict integer bound**: demoted, no Lean name.
  `pow_lt_mul_ncard_monicIrreduciblesOfDegree_add` is removed from `Suggested.lean`. No route needs
  strictness: the density and the uniform asymptotics need only
  `qⁿ − 2 q^(n/2) ≤ n N_q(n) ≤ qⁿ`. With the strict form gone, the route of Layer 2 would have
  re-derived a bound that FiniteReductiveGroups 5.1 states on main, so 2.1 and 2.2 now consume
  5.1 (`n ≥ 2`, where `N*_q(n) = N_q(n)`; `n = 1` from the pinned Tau Ceti; the three cases
  `(q, n) = (2, 2), (3, 2), (2, 3)` of the density from the formula of 5.1, `n N_q(n) = 2, 6, 6`).
  The strict form is named once, in *Scope*, as not a target. A contract
  `### From [FiniteReductiveGroups]` is added.
- **Question 2, the product formula**: demoted, no Lean name. Main has
  `Polynomial.mem_normalizedFactors_X_pow_card_pow_sub_X_iff` (for `n ≠ 0`, `g` is a normalized
  factor of `X^(qⁿ) − X` exactly when `g` is monic, irreducible and `deg g ∣ n`) and
  `Polynomial.separable_X_pow_card_pow_sub_X`. The step: `X^(qⁿ) − X` is monic and squarefree, so
  it equals the product of its normalized factors and these are distinct
  (`prod_normalizedFactors_eq`, `squarefree_iff_nodup_normalizedFactors`); the membership form
  identifies their set with the union over `d ∣ n` of the sets of monic irreducible polynomials of
  degree `d`, which are disjoint (`Finset.prod_biUnion`). This has no content beyond main's two
  statements. A proof along these lines, from copies of the two statements with main's proofs,
  compiles at the pin in about twenty lines (`step.lean` in the work directory `demote/`). With
  Layer 2 consuming FiniteReductiveGroups 5.1, no route uses the formula, so it is not a prose
  step either: *Scope* names it as not a target, with the step from Mathlib. Subsection 1.1 is
  removed; the factorization over an extension is 1.1, and Layer 1 is "irreducible polynomials
  over extensions".
- **`IsLinearized.aeval_add`**: demoted, no Lean name. Main has
  `Polynomial.aeval_C_X_add_Y_eq_iff_mem_span` (over a ring killed by a prime `p`,
  `f(X + Y) = f(X) + f(Y)` exactly when `f` is in the span of the `X^(pⁱ)`) and
  `Polynomial.aeval_add_of_aeval_C_X_add_Y_eq` (such an `f` is additive on every commutative
  algebra). The step: `q = p^k`, so a polynomial with support in the powers of `q` is a sum of
  multiples of `X^(p^(k i))` and lies in the span; apply the two lemmas. Main's statement is the
  more general one (commutative algebras, not only extension fields). The step compiles in about
  ten lines from the two statements of main, and in about as many from the pinned Mathlib alone
  (`add_pow_char_pow` term by term; both in `step.lean`). The routes of 5.2 and 5.3 use the
  additivity, so it stays in 5.1 as a prose bullet and the first step of the route, from
  `add_pow_char_pow`; *Scope* says it is not a target.
- Kept in step: Summary, layer overview, `*Needs:*` and Dependencies of Layers 1, 2 and 5, the
  Checks of 2.1 (the two that tested the strict form are gone; `n = 0` is the negative control of
  the density), *Scope and ownership*, the supplier contracts, *Prior formalization*, References
  (Theorem 3.20 without "its proof"), the module docstring and the `#check` pins of
  `Suggested.lean` (the two pins that served only the product formula are gone; the divisibility
  criterion is pinned at 7.1, the finiteness of the counted sets in Layer 2), body.md (summary,
  layers, suppliers, counts, ownership, the three items under "Related Tau Ceti work after the
  pin") and notes.md.
- Compilation: 42 `sorry` warnings, no error, no other warning. 50 theorems (42 admitted, 8
  proved), 4 owned definitions and 1 that is not owned, 18 supplier pins. The admitted statements
  are a subset of the 45 that the one-tactic probe did not close. Lines are at most 100
  characters; every Lean-like code span of the README occurs in `Suggested.lean`; the three
  removed names occur nowhere in README.md, Suggested.lean or body.md.

