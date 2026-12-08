<!-- 2026-12-08 second independent pre-review of the draft ~/lean-POLY/Roadmaps/PolynomialsOverFiniteFields -->
Second pre-review of the draft `PolynomialsOverFiniteFields` (README.md, Suggested.lean,
metadata.toml, body.md), against Mathlib `1b1ccf4`, Tau Ceti `2fd255d` (pin) and Tau Ceti
`origin/main` `f98bd9c` (2026-12-07 14:32 UTC, as present locally, not fetched), roadmap
`upstream/main` `77d86a9` (2026-12-08), and the 405 open pull requests of `open-prs.tsv` (titles by
keyword; #4683, #3453, #3027 and #986 read through the API).

Verdict: CHANGES NEEDED

**Summary.** No Lean statement was found false. All 42 admitted statements survive a one-tactic
probe, and the statements of Layers 3, 4 and 6.1 were recomputed independently. The changes needed
are again ownership, and both blocking items postdate the first pre-review. Tau Ceti main has,
since `b0d1bf6` (2026-12-07), the factorization of an irreducible polynomial over an extension of
finite fields (Layer 1, both targets). The open pull request #4683
(AdditivePolynomialsAndWoundUnipotentGroups, opened 2026-12-07 17:59 UTC) owns the `𝔽_q`-linear
polynomials, their closure under composition, and the subspace polynomial of an `𝔽_q`-subspace
(most of 5.1 and part of 5.2, 5.3). Two routes are defective: the second case of the route of
Warning's second theorem picks `k` minimal where it must be maximal, and the route of Theorem 3.18
treats only irreducible `f` although the statement is for every monic `f`. Three owners on main are
not named, and the open pull request #3027 moves the supplier of Layer 2. The fixes claimed in
`prereview.md` are all in the head.

## Findings

1. **F01** (P1) Layer 1 is proved on current Tau Ceti main

   `git -C ~/TauCeti show origin/main:TauCeti/FieldTheory/Finite/Minpoly/BaseChange.lean` (added by
   `b0d1bf6`, 2026-12-07 09:23 UTC; absent at `2fd255d` and at `92cc747`, the ref body.md names).
   Its docstring cites Lidl–Niederreiter, Theorem 3.46. For finite fields `k ⊆ k'`, `P ∈ k[X]`
   irreducible with a root `x` in a field `K ⊇ k'`, `d = gcd(deg P, [k' : k])`:
   - `Irreducible.natDegree_minpoly_baseChange`:
     `(minpoly k' x).natDegree = P.natDegree / gcd(P.natDegree, finrank k k')`.
   - `Irreducible.minpoly_pow_card_pow_injective`: the `d` polynomials `minpoly k' (x ^ |k| ^ i)`,
     `i < d`, are distinct.
   - `Irreducible.map_eq_C_leadingCoeff_mul_prod_minpoly_pow_card_pow` (and the monic form
     `Irreducible.map_eq_prod_minpoly_pow_card_pow`): `P.map (algebraMap k k')` is
     `C (lc P)` times the product of these `d` minimal polynomials.

   This is `Polynomial.normalizedFactors_map_of_irreducible` (README 88–91, Suggested 73–80) in a
   stronger form: explicit factors instead of a count. A root always exists (a splitting field),
   so the hypothesis `x` costs nothing. `TauCeti/FieldTheory/Minpoly/BaseChange.lean` on the same
   ref has `Irreducible.map_of_coprime_finrank` (for arbitrary fields: coprime degrees keep `P`
   irreducible), one direction of `Polynomial.irreducible_map_iff_coprime` (README 92–93,
   Suggested 84–87); the other direction is the factor count. The README itself says "The
   irreducibility criterion is the case of one factor" (100–101), so the second target is also a
   one-step corollary of the first.

   Smallest fix, by the owner's rule (no duplication of main): Layer 1 is not a target. Remove
   1.1 and its two theorems, the three `#check` pins of 1.1, the first headline of the Summary
   (README 4–5), the layer guide line, the Layer 1 entry of *Owned here*, the two Tau Ceti names
   and three Mathlib names of the supplier contracts that only 1.1 uses, and the first bullet of
   *Prior formalization*. Scope may say in content terms that the factorization over an extension
   is not a target. body.md names the four declarations under "Related Tau Ceti work after the
   pin". Renumber the layers (six), recount (40 admitted, 48 theorems, 15 pins), and rewrite the
   module docstring. No `*Needs:*` line of another layer cites Layer 1.

2. **F02** (P1) Layer 5 overlaps the open pull request #4683

   #4683, AdditivePolynomialsAndWoundUnipotentGroups (head `f08bdd0`), README:
   - §1.1 and Conventions: `IsPPolynomial p f`, "every monomial of its support is a single
     variable raised to a power of `p`" (Suggested 91–92 there), for `MvPolynomial σ R`; additive
     exactly when a `p`-polynomial if `p = 0` in `R`. In one variable and with `q` for `p` this is
     the body of `Polynomial.IsLinearized` (Suggested 391–392 here).
   - §1.2, for `q = pʳ` and `R` an `𝔽_q`-algebra: "The `𝔽_q`-linear polynomials are exactly the
     `Σ aᵢ x^(qⁱ)`", where `𝔽_q`-linear means additive and `f(cx) = c·f(x)` as polynomial
     identities; and `Σ aᵢτⁱ ↦ Σ aᵢ x^(qⁱ)` is a ring isomorphism from `R{τ}` onto them "under
     composition". These contain `Polynomial.IsLinearized.aeval_smul`, the additivity bullet of
     5.1 and `Polynomial.IsLinearized.comp`, over a commutative ring instead of a field.
   - §2.3, for a field `L ⊇ 𝔽_q`: the zero set of a separable `ev(f)` in `L_s` is an
     `𝔽_q`-subspace; and for a finite-dimensional `𝔽_q`-subspace `V`, `a_V = ∏_(v ∈ V)(x − v)`
     (Tau Ceti's `AddSubgroup.additivePolynomial`) is `𝔽_q`-linear, by
     `a_V(cx) = c^|V|·a_V(x) = c·a_V(x)`. With §1.2 this is
     `Polynomial.isLinearized_prod_X_sub_C_pow` at `k = 0`, and the separable case of
     `Polynomial.IsLinearized.exists_submodule_eq_rootSet`.

   Not in #4683: the common multiplicity `natTrailingDegree L` of the roots (5.2), the subspace of
   roots of an inseparable `L` in an arbitrary extension, the `q^k`-th powers (5.3), and the
   permutation criterion (5.3). body.md line 37 says no open PR states linearized polynomials; that
   is no longer true. Two owners of one theorem is the finding that blocked the previous family.

   Smallest fix: name #4683 by title in *Scope and ownership* (prose, no link, no code span) with
   the boundary above, and in body.md under "Open PRs". Then either (a) consume it: 5.1 keeps the
   definition as the one-variable form with the three proved lemmas, `aeval_smul` and `comp` become
   consumed facts of its §1.2, 5.3 keeps the `q^k`-th powers and the permutation criterion, 5.2
   keeps the multiplicity and the general subspace statement, and body.md gets
   `- depends on: #4683`; or (b) keep Layer 5 whole and settle the boundary with its author before
   filing (Question 1). In both cases state 5.3 with `AddSubgroup.additivePolynomial` (C03).

3. **F03** (P2) The second case of the route of Warning's second theorem chooses the wrong `k`

   README 574–577: "Otherwise choose `k ≤ d` minimal such that some affine `U` of dimension
   `k − 1` has `|U ∩ S| ≢ 0`; every `k`-dimensional `V ⊇ U` then meets `S` outside `U`". The
   minimal such `k` is always `1` (a point of `S` is a `0`-dimensional `U` with `|U ∩ S| = 1`),
   and for `k = 1` nothing gives `|V ∩ S| ≡ 0` on the lines `V` through `U`. Example in the
   stated case: `f₁ = f₂ = x₁` over `𝔽₂`, `n = 3`, `d = 2`, `S = {x₁ = 0}`, where every plane
   meets `S` in `4`, `2` or `0` points; `U = {(0, 0, 0)}`, `V = {(0, 0, 0), (1, 0, 0)}` gives
   `|V ∩ S| = 1` and `(V ∖ U) ∩ S = ∅`. Lidl–Niederreiter (p. 274) take `1 ≤ k ≤ d` such that every affine subspace
   of dimension `k` has `|V ∩ S| ≡ 0` and some `U` of dimension `k − 1` has `|U ∩ S| ≢ 0`. Fix:
   "choose `k ≤ d` maximal such that some affine `U` of dimension `k − 1` has `|U ∩ S| ≢ 0`
   (`k = 1` qualifies, as `S ≠ ∅`); then every affine subspace of dimension `k, …, d` meets `S` in
   a multiple of `p`, so every `k`-dimensional `V ⊇ U` meets `S` outside `U`".

4. **F04** (P2) The route of Theorem 3.18 proves it only for irreducible `f`

   `Polynomial.isPrimitivePolynomial_iff_orderOf_coeff_zero` (Suggested 248–257) assumes `f` monic
   of degree `≥ 1`, not irreducible, and README 311–312 stresses "without assuming
   irreducibility". The route (README 297–299) argues with "a root `α`" in `𝔽_{q^m}` and the norm,
   which presupposes that `f` is irreducible; it does not say why the right-hand side forces
   irreducibility. Lidl–Niederreiter's converse (p. 90–91) does: by their Lemma 3.17, if `r` is
   least with `X^r ≡ c` and `c` has order `h` in `𝔽_q^×`, then `ord f = h r`; so `ord f` is prime
   to `p`, `f` is squarefree, and for `f = f₁ ⋯ f_k` with `k ≥ 2` the exponent
   `∏ (q^(mᵢ) − 1)/(q − 1)^(k−1) < r` already makes `X` a constant modulo `f`. The statement is
   true (recomputed on every monic polynomial of degree `≤ 6, 4, 3, 3` over `𝔽₂, 𝔽₃, 𝔽₅, 𝔽₄`). Fix:
   add these two steps to the route (Lemma 3.17 as a prose step with its one-line proof, then the
   exclusion of `k ≥ 2`), and add Mathlib's `FiniteField.algebraMap_norm_eq_pow`
   (`Mathlib/FieldTheory/Finite/GaloisField.lean:207` at the pin) to `*Needs:*` of 3.4 for
   `N(α) = α^r`.

5. **F05** (P2) Three owners on main are not named in *Scope and ownership*

   - SieveMethodsAndPrimePatterns §0.10, "Finite-field irreducible counts for the vector sieve"
     (main, README line 845): `j Π_q(j) ≤ q^j` for every finite field and `j ≥ 1`. README 698–701
     says the upper bound is "stated in [FiniteReductiveGroups] 5.1 … for `n ≥ 2` and for the
     count `N*_q(n)`"; it is stated on main for `N_q` itself and every `n ≥ 1` as well. Name it,
     and prefer it as the supplier of the upper bound in 2.2 (no detour through `N*`).
   - QuadraticFormInvariantsPartII 5.3 "Finite fields are `C₁`" (main, lines 1275–1279) is a
     target: a form of degree `1 ≤ d < N` over a finite field has a nonzero zero, from
     `char_dvd_card_solutions`. README 564–566 states Chevalley's theorem as "a prose corollary of
     Mathlib's theorem" without naming it. Its 5.4 uses norm forms of finite extensions ("normic
     forms") on its route, next to `MvPolynomial.normForm` of 6.2.
   - ShortGRH/RemainingAndMainTermsOfSecondMoments 8.2 (main, lines 1110–1124) defines a primitive
     polynomial ("irreducible with a root of order `q^r − 1`") and states
     `φ(q^r − 1) ≤ r·#{primitive polynomials of degree r}`. README 705–707 discusses the count of
     primitive polynomials without naming it.

   Fix: one clause each in *Not owned here*, and in body.md's list of borders.

## Small corrections (non-blocking)

1. **C01** Open pull request #3027 moves the supplier of Layer 2. Its head adds
   CharacterSumsOverFiniteFields §3.1a "The number of monic irreducible polynomials" (Gauss's
   formula and `(q^n − 2q^{n/2})/n ≤ Π_q(n) ≤ q^n/n` for `n ≥ 1`), and rewrites
   FiniteReductiveGroups 5.1: item (a) becomes `d·N_q(d) ≤ q^d`, and the two-sided bound for
   `N*_q(n)` is replaced by a pointer to §3.1a. The contract `### From [FiniteReductiveGroups]`
   (README 774–778) is right on main today and wrong once #3027 merges. body.md: name #3027 under
   "Open PRs" with this consequence; no depends-on line, since the routes rest on main. Re-read
   before filing and at every review round.

2. **C02** body.md is behind Tau Ceti main. "main at `92cc747`" (line 43): `origin/main` is
   `f98bd9c`. The post-pin list lacks the four declarations of F01,
   `TauCeti.FiniteField.sum_eval_of_natDegree_lt`
   (`TauCeti/FieldTheory/Finite/PowerSums.lean`: `∑ x, g(x) = −g.coeff (q − 1)` for
   `natDegree g < 2(q − 1)`, the step `∑_c f(c)^t = −b_{q−1}` of the route of 4.2), and
   `Polynomial.ncard_monicIrreduciblesOfDegree_div_pow_le`
   (`TauCeti/FieldTheory/Finite/Irreducible/Harmonic.lean`). `TauCeti/FieldTheory/Finite/MinpolyOrbit.lean`
   is `TauCeti/FieldTheory/Finite/Minpoly/Orbit.lean` on main (the README rightly keeps the pin
   path). "Ownership" (line 37): correct the sentence on linearized polynomials (F02) and add the
   owners of F05.

3. **C03** 5.3 restates a Tau Ceti definition. `∏ β : U, (X − C (β : F))` (Suggested 454–455) is
   `U.toAddSubgroup.additivePolynomial` of the pinned
   `TauCeti/Algebra/Polynomial/AdditivePolynomial.lean`, which README 720–721 names. "Import
   existing Tau Ceti APIs" asks to prototype against it: import the module, state the theorem with
   `AddSubgroup.additivePolynomial`, and pin `AddSubgroup.aeval_additivePolynomial_add` (the
   additivity of `a_U` on every commutative algebra, at the pin), which the route may use.

4. **C04** The route of 4.2 has a supplier in the pinned Tau Ceti that is not named. README 375–376:
   "`∑_c c^t` is `0` for `0 ≤ t < q − 1` (Mathlib) and `−1` for `t = q − 1`, where `q − 1` of the
   terms are `1`". `TauCeti.FiniteField.sum_pow_of_lt`
   (`TauCeti/FieldTheory/Finite/PowerSums.lean:59` at `2fd255d`):
   `∑ x, x ^ m = if m = q − 1 then −1 else 0` for `m < 2(q − 1)`. Name it in `*Needs:*` of 4.2 and
   in `### From Tau Ceti` (prose or docstring, the module is not imported).

5. **C05** Conventions, README 48–50: "the three statements with a sum over `K` assume
   `[Fintype K]`". Two have a sum (`injective_iff_sum_pow`, `isPermutationPolynomial_iff_sum_addChar`);
   the third, `isPermutationPolynomial_X_pow_add_C_mul_X_iff`, has none and needs `[Fintype K]`
   for `quadraticChar`.

6. **C06** `isPrimitivePolynomial_iff_order_eq` (Suggested 239–241): the conjunct
   `f.coeff 0 ≠ 0` is implied by the third (`order f = 0 ⟺ f(0) = 0` over a finite field, and
   `q^m − 1 ≥ 1` for `m ≥ 1`, `order 1 = 1 ≠ 0` for `m = 0`). Keep it for agreement with
   Theorem 3.16 and say so in the bullet, or drop it. The negative control of README 309–310 is
   about Lidl–Niederreiter's convention, not about this statement: it cannot fail here.

7. **C07** `*Needs:*` lines that miss a route tool: 3.4 (the norm, see F04); 4.3 (the route of the
   Dickson criterion works in `𝔽_{q²}`: `FiniteField.finrank_extension`, which the contract lists
   for 3.4 and 6.2 only); 1.1 (a common finite extension in which `f` splits; moot after F01);
   3.2 (the separability of `X^e − 1` for `p ∤ e`).

8. **C08** The module docstring does not separate the Lean-named statements that are corollaries
   of other targets from the rest: `not_isPermutationPolynomial_of_natDegree_dvd_card_sub_one`
   (Hermite at `t = (q − 1)/d`, README 384), `isPermutationPolynomial_iff_natDegree_pow_modByMonic`
   (Hermite with `t = q − 1`), `order_dvd_card_pow_sub_one` (3.2 with the order of a unit),
   `order_le_card_pow_sub_one`, `exists_isHomogeneous_eval_eq_zero_iff` (the norm form of a basis).
   Call them derived there.

## Format notes (non-blocking)

1. **N01** README 265 and 311: "The count was checked for …", "Theorem 3.18 was checked on …" are
   process voice. Write them as facts, as 204–206 does ("… satisfy …").
2. **N02** README 516–518 cites Theorem 7.9 for `q`-polynomials over `F ⊇ 𝔽_q`. The source states
   it for `p`-polynomials over `𝔽_q` (p. 351). The Lean form covers it with `K = ZMod p`; say "for
   `p`-polynomials".
3. **N03** README 557–559: Lemma 6.10 is stated in the source under `d < n`; here `d = n` is
   allowed and forces `W₁ = W₂`. One clause, as for Lemma 3.6 and Theorem 6.11.

## Questions for the author

1. F02: consume #4683 for the `𝔽_q`-linear polynomials, or keep Layer 5 and agree the boundary
   with its author? If consumed, does `Polynomial.IsLinearized` stay as the one-variable carrier
   next to its `IsPPolynomial` on `MvPolynomial`?
2. F01: after the demotion, is the factorization over an extension mentioned in Scope at all?
3. C01: file before #3027 merges (Layer 2 consumes FiniteReductiveGroups 5.1), or wait and consume
   CharacterSumsOverFiniteFields §3.1a, which states both bounds for `N_q(n)` and `n ≥ 1`?
4. FunctionFieldArithmetic 5.5 on main uses, for places of a function field, "a place of degree
   `d` splits into `gcd(d, r)` places of degree `d/gcd(d, r)`" and credits AlgebraicCurves Layer 8.
   For the rational function field this is Layer 1. Worth one clause in Scope if Layer 1 is
   mentioned there.

## Source issues

- None new in the locators: all are as printed. Lidl–Niederreiter, proof of Theorem 6.11 (p. 274),
  is misreported in the route (F03). Theorem 7.9 is for `p`-polynomials (N02).

## What was checked

- Compilation: `scratch_poly/compile.sh` on the head: 42 `sorry` warnings, no error, no other
  warning. One-tactic probe on every `sorry` (`rfl`, `decide`, `omega`, `simp`, `simp_all`,
  `norm_num`, `tauto`, `aesop`, `grind`, `exact?`, each required to close the goal): none closes.
  `pp.numericTypes` listing of all 55 declarations: binders and casts as intended.
  `[DecidableEq K]` in `order_lcm`, 1.1 and 7.1 is needed (the `lcm` and `normalizedFactors`
  instances fail without it).
- Statements recomputed with my own scripts (scratch `py/`): `order_eq_zero_iff`, the bound, the
  order form of primitivity and Theorem 3.18 on all monic polynomials of degree `≤ 6, 4, 3, 3`
  over `𝔽₂, 𝔽₃, 𝔽₅, 𝔽₄`; `order_pow` (`b ≤ 5`), the degree from the order, the count by order for
  every `e < 80` (also `e = 0`, `e` not prime to `q`), `order_lcm` on all pairs of degree `≤ 2`
  including `0`, `order_reverse`. Lemma 7.3 in the `≠ 0` form, both forms of Hermite's criterion
  and Corollary 7.5 on all polynomials of degree `< q` for `q ≤ 5` and on samples for
  `q = 7, 8, 9`; monomials; Dickson for `k < 40` and every `a ≠ 0`; Theorems 7.10 and 7.11, for
  `q ∈ {2, 3, 4, 5, 7, 8, 9}`. The counts `24, 168, 1320, 2880, 432` of 5.3. Warning's second
  theorem and Lemma 6.10 on the three families of 6.1: `127, 43`; `703, 25`; `211, 197` as stated.
- By hand: every other Check value of Layers 2, 5, 6.2 and 7 that is a closed formula; the maxima
  of the Check of 2.2; the 44 prime powers; degenerate cases (`f = 0`, units, `f = X`, `e = 0, 1`,
  `c = 0`, `q = 2`, `m = 0`, `n = 0`, empty families, empty affine subspaces, `L = 0`).
- Sources: 40 Lidl–Niederreiter locators (PDF index = printed page + 14), von zur Gathen–Gerhard
  14.2 and 14.38, Lang V 5.5, Prasolov 5.4.5, Pohst–Zassenhaus (9.40): number, page and content
  agree.
- Owners: keyword and content searches of `upstream/main` (permutation, linearized, additive and
  `p`-polynomials, order and period of a polynomial, primitive polynomials, Warning, norm forms,
  counts of irreducibles, Galois groups over finite fields); the pinned Tau Ceti by content; Tau
  Ceti `origin/main` for every Lean-named target; Mathlib at the pin. Sections cited by the README
  exist on main with the cited content (FiniteReductiveGroups 5.1, CharacterSumsOverFiniteFields
  3.1 and 3.2, CombinatoricsOfWords 4.1, ComputationalNumberTheory 0.15, CurvesOverFiniteFields
  1.4, ArithmeticDynamics 6.25, CrystallineCohomologyPartII 6.6, NumberFieldArithmetic 3.10,
  PolynomialGaloisGroups Layer 5).
- First pre-review: F01–F10, C01–C09, N01–N04 and the third revision are in the head; body.md
  counts (50 theorems, 42 admitted, 8 proved, 4 + 1 definitions) agree with `Suggested.lean`.
- Form: lines `≤ 100`; no code span broken across lines; every Lean-like code span of the README
  occurs in `Suggested.lean`; no `notes`, "(script)", PR number or `set_option` in the filed
  files; `metadata.toml` has only `topic`; *Prior formalization* agrees with lean-POLY at
  `ee86ee8` (six modules, no `sorry`).

**Not verified.** The exhaustive Checks of 5.2 and 5.3 on root subspaces, multiplicities and the
`5, 16, 67, 7, 6` subspace polynomials, the seven norm forms of 6.2 and the enumeration of 7.1
were not recomputed (the subspace counts and the mathematics were checked by hand). Open pull
requests other than the four named were searched by title only.

## Response to pre-review 2

Each item was checked before it was applied. Tau Ceti main was read at `f98bd9c`, the roadmap
repository at `upstream/main` `77d86a9`, #4683 at head `f08bdd0` (README and `Suggested.lean`,
blob hashes compared with the API), Lidl–Niederreiter pp. 89–91, 273–274 and 351 in the PDF.

**F01.** Fixed. `TauCeti/FieldTheory/Finite/Minpoly/BaseChange.lean` on main proves the explicit
factorization (factor count, common degree, distinctness), which contains
`normalizedFactors_map_of_irreducible`, and `irreducible_map_iff_coprime` is one step from it.
Both theorems, the three `#check` pins of 1.1, the Summary headline, the two Tau Ceti and three
Mathlib contract entries and the Layer 1 section are removed. The numbers of Layers 2–7 are kept
(a renumbering would touch every cross-reference): the layer guide says that there is no Layer 1,
and *Not owned here* names the factorization in content terms, with nothing post-pin. body.md
names the five declarations under "Related Tau Ceti work after the pin".

**F02.** Fixed by consuming #4683 (option (a), taken further for 5.3). Moved to #4683, stated in
the README as consumed results in prose and removed from `Suggested.lean`:
`IsLinearized.aeval_smul` and the additivity bullet (its 1.2), `IsLinearized.comp` (its 1.2), and
`isLinearized_prod_X_sub_C_pow` (its 2.3 with 1.2 at `k = 0`; the `q^k`-th powers are the
composition with `X^(q^k)`, so one step from consumed results, and are a prose corollary). The
pins `add_pow_char_pow` and `FiniteField.pow_card` went with the route of 5.1. Kept, as #4683
does not state them: `IsLinearized.exists_submodule_eq_rootSet` (inseparable `L`, arbitrary
extension), `IsLinearized.rootMultiplicity_eq_natTrailingDegree` and
`IsLinearized.isPermutationPolynomial_iff`, with `Polynomial.IsLinearized` and its three proved
lemmas as the one-variable carrier, described as the one-variable form of the `p`-polynomials of
#4683. The routes of 5.2 and 5.3 use the consumed additivity and linearity, so body.md has
`- depends on: #4683`. A contract section *From AdditivePolynomialsAndWoundUnipotentGroups*
carries the hypotheses (`q = pʳ`, an `𝔽_q`-algebra; Galois-stable subspace of a separable
closure). No link, no PR number and no Lean name of #4683 in the README.

**F03.** Fixed. The source (p. 274) takes `k` such that every `k`-dimensional affine subspace
meets `S` in a multiple of `p` and some `(k − 1)`-dimensional one does not; the route now takes
the least `k` with the first property, shows `1 ≤ k ≤ d`, and gives the count
`(q^(n−k+1) − 1)/(q − 1) ≥ q^(n−k) ≥ q^(n−d)`.

**F04.** Fixed. The route of Theorem 3.18 now follows the source: Lemma 3.17 (p. 89) as a prose
step with its proof, the forward direction through the norm, and in the converse the squarefree
factorization and the exclusion of `k ≥ 2` by `d < (q^m − 1)/(q − 1)`.
`FiniteField.algebraMap_norm_eq_pow` is in `*Needs:*` of 3.4, in the contracts and pinned.

**F05.** Fixed. *Not owned here* names SieveMethodsAndPrimePatterns 0.10 (also the supplier of
the upper bound in 2.2, with a contract section), QuadraticFormInvariantsPartII 5.3 and 5.4 and
RemainingAndMainTermsOfSecondMoments 8.2; body.md lists them.

**C01.** Fixed in body.md ("Open PRs": #3027 moves the supplier; no depends-on). The README cites
FiniteReductiveGroups 5.1 as on main.

**C02.** Fixed: main at `f98bd9c`; the five base-change declarations,
`TauCeti.FiniteField.sum_eval_of_natDegree_lt`,
`Polynomial.ncard_monicIrreduciblesOfDegree_div_pow_le`, the path `Minpoly/Orbit.lean`; the
Ownership paragraph.

**C03.** Moot after F02: the subspace polynomial is no longer stated in Lean. The README and the
module docstring identify it with Tau Ceti's `AddSubgroup.additivePolynomial` at the pin.

**C04.** Fixed: `TauCeti.FiniteField.sum_pow_of_lt` in `*Needs:*` and the route of 4.2, in
*From Tau Ceti*, and in the docstring of `injective_iff_sum_pow` (the module is not imported).

**C05.** Fixed in *Conventions*.

**C06.** Fixed: the conjunct is kept for agreement with Theorem 3.16, and the bullet and the
docstring say that it follows from the other two. The former negative control is a plain Check;
two real negative controls are added (monic is needed: `2X² + 2X + 1` over `𝔽₃`; both conditions
of Theorem 3.18 are needed: `X² + 2` and `X³ + X² + 2` over `𝔽₃`), computed in
`notes/fix2_checks.py`.

**C07.** Fixed: 3.4 (the norm), 4.3 (`FiniteField.finrank_extension`), 3.2
(`Polynomial.X_pow_sub_one_separable_iff`, pinned and in the contracts); 1.1 is gone.

**C08.** Fixed: the module docstring lists the five derived statements.

**N01, N02, N03.** Fixed.

**Questions.** 1: consumed, as the family plan prescribes for an open roadmap; whether
`Polynomial.IsLinearized` stays as the one-variable carrier is left to the owner (kept).
2 and 4: the Scope bullet for the factorization exists because the layer numbers start at 2; it
names FunctionFieldArithmetic 5.5; the owner may strike either. 3: not decided; the README is
right on main today, and body.md says what changes when #3027 merges.

**State.** `Suggested.lean`: 45 theorems, 37 admitted, 8 proved, 15 `#check` pins; no statement
that remains was changed. Compiles at the pins with 37 `sorry` warnings and nothing else.

**Renumbering (after the response above).** By the owner's decision the layers are renumbered
1–6 (old 2.1 → 1.1, …, old 7.1 → 6.1) in README.md, `Suggested.lean` and body.md, and the
sentence about a missing Layer 1 is removed; the section numbers in the review and in the
response above are the old ones. No statement was changed.
