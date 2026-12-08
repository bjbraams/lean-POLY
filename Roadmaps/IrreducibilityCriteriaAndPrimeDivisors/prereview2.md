# Second pre-review: IrreducibilityCriteriaAndPrimeDivisors

Reviewed against Mathlib `1b1ccf4` and Tau Ceti `2fd255d` (pins), the newest local Tau Ceti ref
`bc52adc` (not fetched), roadmap `upstream/main` at `77d86a9`, and the 405 open pull requests
listed on 2026-12-08. Own findings were formed before `prereview.md` was read; items settled
there are not repeated.

## Verdict

APPROVE, with the small corrections below. No P1 or P2 finding.

## Summary

`Suggested.lean` compiles at the pins with 39 `sorry` warnings and nothing else. Every Lean
statement was read in elaborated form (`pp.numericTypes`) and tried at its degenerate cases; none
was found false, vacuous or resting on a junk value. No roadmap on main, no open pull request and
no declaration of the pinned or the newest local Tau Ceti owns a target or an owned definition.
Every locator except Coleman's paper was verified on the printed page. Every fix that
`prereview.md` claims is in the head. What remains: one wrong number in a Check, two pinned
neighbours and one neighbouring supplier section that are not named, a wording point on the three
corollaries that rest on targets, one sentence of the route of 7.2 that credits IG.2.5 with a step
of this roadmap, an incomplete reference, and one admitted statement that has a ten-line proof.

## Findings

None.

## Small corrections

- C01. `README.md:569`: "All `2239` primitive `f` of degree at most `3` with coefficients in
  `{−3, …, 3}`". The count is `2240`: `7⁴ − 1 = 2400` nonzero coefficient vectors, minus `80` with
  all coefficients in `{0, ±2}` and `80` with all in `{0, ±3}`. The number must be even, since
  `f ↦ −f` preserves the set and has no fixed point. Recounted by enumeration; the stated
  divisibility holds for all `2240`.
- C02. 3.3 and *Scope*: the pinned `Polynomial.den_dvd_card_newtonSlopes`
  (`TauCeti/NumberTheory/NewtonPolygon/Slopes.lean:274`) and `Polynomial.den_dvd_natDegree_of_dvd`
  (`TauCeti/NumberTheory/NewtonPolygon/Irreducible.lean:70`) are the case "all slopes equal one
  `q`" of the proved `Polynomial.den_dvd_count_newtonSlopes` and of the divisibility of 3.3. The
  README names neither (they were removed as suppliers after the first review, correctly, but a
  reader who searches the pin by content finds them next to the proved lemma). Add one sentence in
  3.3 or in the Tau Ceti contract: the pin has the pure-slope case; `eₙ` has several slopes
  (`n = 12`, `p = 2`: `7/8` of width `8` and `3/4` of width `4`), which is why the multiplicity
  form is proved here. If the names are put in code spans, add them to the `#check` lines after
  `Polynomial.den_dvd_count_newtonSlopes` (the module `Slopes` is imported; `Irreducible` of the
  Newton polygon is not, so that name goes in prose or a docstring).
- C03. `README.md:77–80`, `:222`, `:256`, `:636` and `body.md` (*Counts*): `irreducible_of_osada`,
  `irreducible_of_brauer` and `infinite_primeDivisors` are called "proved" and "not targets",
  while their proofs use theorems that are `sorry`, and the Summary lists all three among the
  principal theorems. Call them "derived" (proof complete from the targets named), keep "proved"
  for the four statements whose proofs use no `sorry`, and write the count as "4 proved, 3 derived
  from targets".
- C04. 7.2, step (1), `README.md:748–754`: IG.2.5 speaks of "a Galois cover of an open subset of
  affine space with group `G`" and of the parameters "at which the specialization does not have
  the full group". The route applies it to a polynomial and adds "acting on the roots of
  `G(t₀, y)` as on those of `G`", which IG.2.5 does not say. State the two steps as this
  roadmap's: (i) the cover is the spectrum of the integral closure of `ℚ[t][1/D]` in the
  splitting field of `G`, finite étale over `D ≠ 0` for `D` a multiple of the discriminant;
  (ii) where the discriminant does not vanish the roots of `G` reduce injectively to the roots of
  `G(t₀, y)`, so a full decomposition group is transitive on them.
- C05. *Scope*, `README.md:919–923`: IG.2.4 and IG.2.5 are named, but not IG.2.7 *Hilbert
  specialization with local conditions* (`H(K)` is dense in `∏_{v ∈ S} K_v^r`), the nearest
  statement on main to Theorem 46: a residue class modulo `a` is an open condition at the primes
  dividing `a`. The two differ (IG.2.7 gives some `K`-rational point of the Hilbert set in a given
  open set; Theorem 46 gives a class all of whose integer points are in it), and neither implies
  the other. Say so in one sentence, and add IG.2.7 to the "named, not used" list of `body.md`.
- C06. *References*, `README.md:1062`: Coleman's paper has no journal, year or pages. From
  memory, not checked against a copy: *L'Enseignement Mathématique* (2) 33 (1987), 183–189. Add
  the data after checking it, and keep "cited by title; not read".

- C07. `IsSchurExceptional.exists_prod_X_sub_C_add_one_eq_sq` (`Suggested.lean:316`) is a short
  composition of Mathlib lemmas and should be proved, not admitted (it is the explicit half of
  the classification, and the README's two factorizations are its witnesses). This proof compiles
  at the pin (inside `open Polynomial`):

  ```lean
    rcases hs with ⟨c, rfl⟩ | ⟨c, rfl⟩
    · refine ⟨X - C (c + 1), ?_⟩
      rw [Finset.prod_pair (by omega)]
      simp only [C_add, C_1, C_ofNat]; ring
    · refine ⟨(X - C c) ^ 2 - 3 * (X - C c) + 1, ?_⟩
      have h : Finset.Icc c (c + 3) = {c, c + 1, c + 2, c + 3} := by
        ext x; simp only [Finset.mem_Icc, Finset.mem_insert, Finset.mem_singleton]; omega
      rw [h, Finset.prod_insert (by simp), Finset.prod_insert (by simp),
        Finset.prod_pair (by omega)]
      simp only [C_add, C_1, C_ofNat]; ring
  ```

  The counts then read 46 Lean-named theorems, 38 `sorry`, 8 without; update the README
  (*Proved statements*, the bullet of 3.2), the module docstring and `body.md`.

## Format notes

- N01. Form is in order: lines within 100 characters in `README.md` and `Suggested.lean`;
  `metadata.toml` has only `topic`; every Lean-like code span of the README occurs in
  `Suggested.lean`; no code span is broken across lines; no "(notes)", "(script)", status word or
  pull-request number in the filed files; the links go to seven roadmaps that are all on main.
  `Suggested.lean` has the house form: `import Mathlib` and three Tau Ceti modules, each used by
  a statement or a proof; 18 `#check` lines, each once, each after a declaration, announced in
  the module docstring, none of a core type.
- N02. The two local definitions generalize NonnegativePolynomialsAndSumsOfSquares 1.2 as it
  stands on main (coefficients `ℝ`, `exponentVector` a plain function) to a commutative semiring
  and an additive map. The README, the module docstring and `body.md` say so, and the forms agree
  with the newest local Tau Ceti (`TauCeti/Data/Finsupp/ExponentVector.lean:35`). Nothing to
  change; a reviewer who expects verbatim copies will find the sentence.
- N03. *References*: only Prasolov's entry says that its pages are those used. The other three
  entries name one edition each, which is enough; the local Pólya–Szegő is the 1998 Classics in
  Mathematics reprint of the 1976 edition, with the same pagination.
- N04. `body.md` is in step with the head: 46 Lean-named theorems, 39 `sorry`, 7 without, 5 owned
  definitions, 2 local copies; suppliers by section as the routes use them. It lists
  Pólya–Szegő Problems "121–123" where the README also cites 124–126 (in *Scope* only).

## Questions

- Q1. Does the route to Schinzel's Lemma 2, and so to Theorem 46, need an integral `t₀`? Steps
  (3) and (4) of 7.2 work for `t₀ ∈ ℚ^r` once `p` is also prime to the denominators of `t₀`
  (take `b ≡ t₀ (mod p)`). A rational `t₀` with `G(t₀, y)` irreducible over `ℚ` is IG.2.4
  (*Hilbert irreducibility over number fields* for `K = ℚ`, Lean name there
  `hilbert_irreducibility`), and the descent of step (2) then gives `H(t₀, y)` irreducible over
  `K`. That route would rest Theorem 46 on IG.2.4 over `ℚ` in place of IG.2.5 (thin sets, the
  large sieve and, through it, the Lang–Weil estimate), and would leave
  `MvPolynomial.exists_irreducible_map_eval` as an independent target, the only one that needs
  the integral count. The route as written is correct; this is a question of the weight of the
  dependency, for the owner.
- Q2. Q1 and Q2 of `prereview.md` (who owns the integral form of Hilbert's theorem; whether the
  Newton polytope over a semiring is owned here or only the product theorems) are still for the
  owner; the head assumes the answers that `prereview.md` assumed.

## Source issues

- Not verified: Coleman's paper (cited by title; the argument of 3.3 was checked as written:
  the digit-sum inequality, convexity of the polygon, the denominators `p^t`, and the sign
  convention of the pinned `Polynomial.newtonSlopes`, for which `X − C α` has slope `−v(α)`).
- Verified on the printed page, in addition to the list in `prereview.md`: Prasolov,
  Example 2.1.6, p. 51; Theorems 2.3.3 and 2.3.4, pp. 62–63; Problem 2.6, p. 74; Theorem 5.1.6,
  pp. 190–191; Schinzel, §1.8, Theorem 15, p. 71; §4.4, Definition 21 and Theorem 46, p. 298;
  Mignotte–Ştefănescu, Propositions 1.8.6, p. 62 (`n ≥ 2`), and 1.8.7, p. 63 (`n ≥ 6`).
- Prasolov's proof of Theorem 2.2.7(b), p. 58, does not hold as printed; the README says "route
  differs" and gives its own argument through Kronecker's theorem, which is correct.
- The three deviations from the print that `body.md` lists (Prasolov, p. 63; Theorem 5.1.6;
  Schinzel's Theorem 46) are as the pages show.

## What was checked

- Compilation at the pins: 39 `sorry` warnings, no other message. A copy with
  `pp.numericTypes` and `#check @` of all 53 declarations: the placement of `± 1` after `∏`, the
  casts in Osada's bound and in Pólya's bound, `(1 : ℕ) ≤ a` in Theorem 46 and the binder types
  are as the README states.
- One-tactic probe (`rfl`, `simp`, `decide`, `omega`, `ring`, `norm_num`, `aesop`, `exact?`) on
  each of the 39 `sorry`: none closes. In two of them
  (`IsSchurExceptional.exists_prod_X_sub_C_add_one_eq_sq`, `irreducible_prod_X_sub_C_sq_add_one`)
  the probe stopped on a heartbeat limit (at `whnf`), so the later tactics did not run. The
  first, probed again without `decide`, stopped the same way and was then proved by hand (C07);
  the second is Schur's theorem on squares and was not probed further.
- Degenerate cases of every statement, by hand: the zero polynomial and constants in Layer 1
  (empty polytope, `f ≠ 0` in the direction-space and power statements, the trivial ring);
  `natDegree` `0` and `1` in Osada, Brauer (`n = 1`), Pólya (`k!/2^k` is not monotone from `k = 0`
  to `1`; the bound is used for `k ≥ m ≥ 1`) and the resolvent (`R = 1`); `s = ∅` in the three
  Schur statements (`∏ + 1 = 2` is irreducible in `ℤ[X]` and `∅` is not exceptional); `n = 0` in
  the truncated exponential; `d = 0` and constants in the fixed divisor; the pole in
  `RatFunc.eval` (value `0`, checked in Lean); the nonzero-value clause of `primeDivisors`; the
  empty family in 6.2; `r = 0`, `s = 0` and `h = 0` in Theorem 46; a non-monic `F` with a
  vanishing leading coefficient in the one-parameter form.
- Every number of the README recomputed (`python3 -I`, exact arithmetic); all agree except C01.
- The 14 Tau Ceti declarations that the README names: full names and signatures by `#check` at
  the pin; the Mathlib names of the `#check` lines and of the *Needs* lines.
- *Needs* lines against the routes, section by section.
- Ownership by content: the 7 supplier and neighbour roadmaps on main at the cited sections
  (ClassicalArithmeticCompletion 3.1, 3.2, 3.6, 3.9, 3.10, 3.21, 3.28, 3.30, 3.31, 3.35, 3.38,
  3.39, 3.43, 3.45, 3.57; ArithmeticDynamics 6.17; IG.2.4, IG.2.5, IG.2.7;
  NonnegativePolynomialsAndSumsOfSquares 1.2; MixedHodgeModulesAndIrregularHodgeTheory 10.4;
  NewtonPolygons 6.1); all roadmaps on main by keyword; the titles of the 405 open pull
  requests and the files of 14 of them (#717, #986, #1634, #2865, #3453, #3501, #3528, #4526,
  #4683, #4685, #4688, #4702, #4714, #4746); Tau Ceti at the pin and at `bc52adc` for Newton
  polytopes of products, extreme points of Minkowski sums, Osada, Brauer, Schur's products, the
  truncated exponential, Ljunggren, the fixed divisor, prime divisors of values, Jordan's lemma,
  primes without roots, `specialize`, the resolvent and Hilbert's theorem at integer points; the
  other eleven drafts of the family. No owner found.
- Statements that go beyond lean-POLY (the equality case of Osada, the segment criterion, the
  number-field form of 6.4, the route of 7.2): each has a locator or a complete route, checked.
- Each "fixed" entry of the response in `prereview.md` (F01–F10, C01–C17, N01–N04 and the third
  revision) against the head: all applied.

## Response to pre-review 2

- C01: fixed. Recounted by enumeration: `2240` primitive polynomials, and the divisibility holds
  for all of them.
- C02: fixed. 3.3 names the pinned one-slope case `Polynomial.den_dvd_card_newtonSlopes` and, in
  prose with its file, the divisibility of the degree of a factor; the Tau Ceti contract lists
  the first as named and not used, and `Suggested.lean` pins it by `#check` after
  `Polynomial.den_dvd_count_newtonSlopes` and names the second in the docstring. The slopes are
  written with the sign of the pinned convention (`−7/8`, `−3/4`).
- C03: fixed. "Proved" is kept for the statements whose proofs use no target; the three
  corollaries are "derived" in the README, the module docstring, the docstrings and `body.md`.
- C04: fixed. Step (1) of 7.2 states the cover (integral closure of `ℚ[t][1/D]` in the splitting
  field, finite étale where the discriminant is a unit) and the injective, equivariant reduction
  of the roots as steps of this route, and credits IG.2.5 only with its own statement.
- C05: fixed. *Scope* and the supplier contract name IG.2.7 and say how it differs from
  Theorem 46; `body.md` lists it as named, not used.
- C06: fixed. The reference is L'Enseignement Mathématique (2) 33 (1987), 183–189, confirmed in
  the reference lists of two later papers; the paper itself is still not read, and the entry
  says so.
- C07: fixed. The proof is in `Suggested.lean` and compiles at the pins. Counts: 46 Lean-named
  theorems, 38 `sorry`, 5 proved, 3 derived.
- N01–N03: nothing to change. N04: `body.md` names Problems 124–126 as cited in *Beyond this
  roadmap*.
- Beyond the review: the Check of 6.2 on `f(1 + 20k)/2` ended with a status word ("new"); it
  says that none of the four values has `2` or `5` as a factor (factorizations recomputed).
- Q1, Q2: not decided here; left to the owner.
