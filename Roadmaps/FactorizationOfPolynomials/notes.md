# Working notes: FactorizationOfPolynomials

Not part of the roadmap. Pins: Mathlib `1b1ccf4`, Tau Ceti `2fd255d`.

## GAPS entries and targets

- 10.1 (distinct-degree factorization): Layer 1. 1.1 `gcd_eq_prod_filter_normalizedFactors`,
  `gcd_X_pow_card_pow_sub_X_eq_prod` (every `i`, also `i = 0`),
  `card_roots_toFinset_eq_natDegree_gcd` (`f ≠ 0`); 1.2 `distinctDegreeRemainder`,
  `distinctDegreeFactor` (defs as in POLY), `_eq_prod` (monic, squarefree; `i ≥ 1` for the
  factor), `distinctDegreeRemainder_eq_one`, `prod_distinctDegreeFactor`; all as POLY.
- No GAPS entry (owner decision Q3, third revision): 1.0, the squarefree part over a perfect
  field of characteristic `p`. Proved API `map_frobeniusEquiv_symm_contract_pow`,
  `derivative_eq_zero_iff_exists_pow_eq` (Mathlib `expand_contract` + `polynomial_expand_eq`);
  targets `div_gcd_derivative_eq_C_mul_prod`, `gcd_derivative_div_gcd_pow_eq_prod` (vzGG
  Exercise 14.27(i), (ii), p. 426). Stated with `normalizedFactors` and `Multiset.count`, without
  the squarefree factors `gᵢ` of the unfiled sibling on remainder sequences.
- 10.2 (Rabin's test): not owned; ComputationalNumberTheory 0.15 on main, named in Scope.
- 10.3 (Berlekamp): Layer 2. Structure theorem `mk_mem_frobeniusFixedSubalgebra_iff` for all
  `f` as POLY's `mk_mem_berlekampSubalgebra_iff` (prime powers `g^e ∣ f`, no decidability), for
  the Tau Ceti subalgebra. Beyond POLY (monic squarefree there): dimension for `f ≠ 0` (distinct
  factors, `toFinset.card`), `rank_berlekampMatrix_sub_one_add_card` for monic `f` (additive
  form, no ℕ subtraction), separation for every `f`. Irreducibility criterion: prose corollary.
- 10.4 (Cantor–Zassenhaus): Layer 3. Dichotomy as `Xor` for one irreducible `g`, as POLY's
  `xor_dvd_pow_sub_one_dvd_pow_add_one`; counts with `Set.ncard` over
  `{a | a.degree < natDegree f ∧ …}` and `S : Set K[X]`, with right-hand side `(q^d − 1)^r`,
  instead of POLY's `residues` Finset, `S : Finset K[X]` and the number of coprime residues;
  `ncard_degree_lt_isCoprime` is POLY's `card_residues_filter_isCoprime` in set form;
  characteristic 2 (vzGG Exercise 14.16) not in POLY.
- 10.5 (Hensel), the part not owned: 4.1 `exists_hensel_step` (POLY form, no degree bounds on
  `s`, `t`), 4.2 `exists_hensel_lift_int` (any `p : ℕ`, as POLY), `hensel_lift_int_unique`
  (`p` prime, as POLY); 4.4 transfer of divisibility (vzGG Cor 15.15; any `u`, as POLY; route
  by Bézout modulo `p` and the `l`-th power, not through 4.2); not in POLY: 4.3 multifactor
  (vzGG Thm 15.18). Monic case modulo `p^k`: ComputationalNumberTheory 1.26 / 1.26a (main),
  named, not on the route.
- 10.6 (Landau–Mignotte bound): only used, as a prose step in 5.1 from the two Mathlib
  Mahler-measure lemmas (see ownership question 1).
- 10.7 (Zassenhaus, Swinnerton-Dyer): Layer 5. Recombination stated for every divisor `g` of a
  primitive `f`, as POLY.
- 10.8 (LLL), the part not owned: Layer 6 (size reduction, exchange, potential, existence) and
  Layer 7 (resultant bound, vzGG Lemma 16.20, factor lattice, first reduced vector). The LLL
  inequalities are GeometryOfNumbersAndQuadraticArithmetic 5.1.3–5.1.4 (main).
- 10.9: not assigned to this roadmap.
- 10.10 (Trager): Layer 8, POLY forms (`dvd_map_adjoinRootNorm` for every monic `P`); shift
  theorem with `P.Separable`, `f.Separable` instead of `CharZero` + `Squarefree`.

## Decisions

- Area: "Number Theory: Factorization of Polynomials" (topic math.NT).
- `Fintype K` / `Fintype.card K` in Layers 1–3 (not `Nat.card`): Mathlib's
  `FiniteField.frobeniusAlgHom` needs `Fintype`, and it is the body of `berlekampSubalgebra`.
- Congruences over `ℤ` as `C m ∣ a - b`, "u divides g mod m" as `∃ w, C m ∣ g - u * w`.
- Norm inequalities over `ℤ` squared (`∑ aᵢ²`), to avoid `√`; recombination keeps POLY's real
  form (it was checked numerically in the squared integer form).
- Recombination keeps the factor `|lc f|` in the bound, as POLY. Without it the theorem should
  still hold (`|lc q| ≤ M(q)`), but that was not checked; not claimed.
- `factorLattice` is defined as `degreeLT ℤ j ⊓ (Ideal.span {u, C m}).restrictScalars ℤ`, so the
  definition needs no proof obligations; `coeffVector` is a plain function (additivity is route).
- `lllPotential` uses exponent `2 * (n - 1 - i)` (0-indexed): product of the Gram determinants of
  the initial segments of lengths `1..n-1` (vzGG `D`).
- `exists_isLLLReduced` does not repeat `LinearIndependent ℝ b'` (it is part of `IsLLLReduced`).
- Route of 6.3: potential argument on a real lattice needs a positive lower bound of the
  potential over all bases (Hermite's inequality); the alternative is POLY's minimality argument
  (LLLExistence.lean). Both are named in the README.
- Layer 7 statements are new (not in POLY): designed from vzGG Lemma 16.20, (6)–(7), Thm 16.23
  and the supplier's 5.1.4; hypotheses found by brute force (`f = g = m` control).
- vzGG's "reduced basis" (Def. 16.8) is weaker than the supplier's `IsLLLReduced`; the README
  says so in Conventions.
- Lenstra's thesis PDF is a scan without text; LLL 1982 and the other original papers are cited
  for attribution only, without locators. Mignotte–Ştefănescu: only Theorem 4.3.5 is cited.

## Ownership questions (for the owner; not in the README)

1. GAPS 10.6: the task brief says Mignotte's bound is ClassicalArithmeticCompletion 3.15. That
   target is Mignotte's 1988 inequality for irreducible factors, not the classical
   Landau–Mignotte divisor bound; its text notes that the classical bound follows from the
   Mathlib lemmas. Here the classical bound is a prose step in 5.1. Should it be a Lean-named
   target somewhere?
2. 6.3 `exists_isLLLReduced` versus open #3381 HKZAndSlideReducedBases 2.1 (existence of HKZ
   bases; an HKZ-reduced basis satisfies the Lovász condition and size reduction, so 6.3 would
   follow from 2.1 plus that implication). 6.3 is kept here because the termination argument is
   the content; `depends on: #3381` is not listed since no route rests on it.
3. The generalizations beyond POLY (Berlekamp for non-squarefree `f`, characteristic 2,
   multifactor lift, separable shift theorem) and all of Layer 7 are checked only numerically.
4. The two unfiled sibling roadmaps (remainder sequences/resultants; finite fields) are named in
   Scope by content only; no definition of theirs is used, so there is no local copy from them.
5. ComputationalNumberTheory 1.26 overlaps 4.2–4.3 in the monic case; this roadmap restates the
   general case rather than deriving it from 1.26.

## Numerical checks (`notes/`, run with `python3 -I`, outputs `*.out`)

- `ff.py`: finite-field arithmetic (copied from the finite-fields draft's notes).
- `finite.py` → `finite.out`: Layer 1 (root count for all nonzero `f`; gcd formula with random
  `P`; `gcd(X^(q^i) − X, f)` for `i = 0..`; distinct-degree factorization; control `X²`) and
  Layer 2 (rank + number of distinct factors = degree for all `f` of small degree, squarefree or
  not; membership criterion with prime powers; Berlekamp's identity; nontrivial splitting) over
  `𝔽_2, 𝔽_3, 𝔽_4, 𝔽_5`.
- `splitting.py` → `splitting.out`: separation by a basis; Layer 3 for odd `q` (xor,
  equidistribution, proportion, `r = 0, 1, 2, 3`), controls `q = 4` and unequal degrees;
  characteristic 2 trace splitting with control; count of coprime residues for arbitrary degrees.
- `intpoly.py`, `hensel.py` → `hensel.out`: Hensel step (vzGG Example 15.8 and 834 random steps
  with unbounded cofactors), uniqueness modulo `p^8`, multifactor lifting, Corollary 15.15 with
  a non-squarefree control.
- `integer.py` → `integer.out`: `Int.bmod` ranges; recombination for every divisor (701 cases)
  with controls; Swinnerton-Dyer `S₀..S₄` (degree, monic, irreducible, real roots, factor
  degrees modulo 15 primes); Hadamard bound for the resultant with Mathlib's Sylvester
  conventions including zero and constant polynomials; Lemma 16.20 (4556 cases; 40
  counterexamples among pairs of constants); exact LLL with assertions on every size reduction
  and exchange (Gram–Schmidt formulas, potential `< 3/4`, integrality, `≥ 1`); vzGG Example
  16.21; first reduced vector for 72 irreducible `g`; brute-force check of 7.1 (third statement)
  including prime constants and negative `m`.
- `norm.py` → `norm.out`: Layer 8 over `ℚ[y]/(P)` for four `P` (multiplicativity, conjugate
  product, `f ∣ N(f)`, norms of irreducibles, gcd factorization, `N(g) = g^n`), shifts, controls.

Not checked numerically: `map_adjoinRootNorm_eq_prod` with repeated roots of `P`;
`finite_setOf_not_squarefree_adjoinRootNorm_comp` in positive characteristic (argument only);
`factorLattice_eq_span` in the direction "lattice ⊆ span" (division argument only);
`exists_sizeReduced`, `exists_isLLLReduced` for non-integral bases (argument only).

## Compilation

`/ufs/braams/TauCetiRoadmap/scratch_poly/compile.sh Suggested.lean`: 53 `declaration uses sorry`
warnings, nothing else (third revision; the first draft had 61). A scratch copy with
`set_option pp.numericTypes true` and `#check` of all 74 declarations of the first draft was
inspected (work directory, `Scratch.lean`, `scratch.log`); it found one
precedence error (`∑ …, a ^ 2 ^ i + 1` parsed with `+ 1` inside the sum), fixed with
parentheses. Overlay oleans built for `TauCeti.RingTheory.Polynomial.Resultant.AdjoinRoot` and
`TauCeti.NumberTheory.Multiquadratic.Prime.GaloisGroup` (and their Tau Ceti dependencies).

## Fix round after the pre-review (2026-12-07)

Scripts `notes/fix-nfix.py`, `notes/fix-ffix.py`, `notes/fix-hfix.py`, `notes/fix-lfix.py` with
their `.out` files (`python3 -I`); see "Response to pre-review" in `prereview.md`.

## Third revision: owner decisions Q1–Q4 (2026-12-07)

- Q1: 4.2–4.3 keep their own route through 4.1. ComputationalNumberTheory 1.26 (monic `f`,
  `k ≥ 1`, exactly one monic pair over `ZMod (p^k)`; lifts of a finite pairwise coprime monic
  factorization) is named in 4.2, 4.3, the Dependencies line of Layer 4 and Scope as the monic
  special case, and removed from the supplier contracts; no *Needs:* line lists it.
- Q2: 6.3 stays Lean-named; its bullet says that the content is the termination by the potential
  argument. `body.md` names HKZAndSlideReducedBases 2.1 as a neighbour with the implication
  HKZ-reduced ⇒ LLL-reduced; no depends-on line. The README names it in Scope only, in prose.
- Q3: new 1.0. Ownership search by content: Mathlib at the pin has `Polynomial.expand_contract`,
  `polynomial_expand_eq` (root namespace, `Mathlib/FieldTheory/Perfect.lean`),
  `PerfectField.separable_iff_squarefree`, `Polynomial.separable_or`; on `gcd f f'` it has only
  statements about roots (`Mathlib/Algebra/Polynomial/FieldDivision.lean`: the root
  multiplicity of the derivative when the multiplicity is not a zero divisor, and
  `1 < rootMultiplicity ↔ IsRoot (gcd p p')`), none about irreducible factors. Tau Ceti
  `2fd255d` has `Polynomial.roots_gcd_derivative_add_dedup`
  and the root counts by `natDegree (gcd p p')` in characteristic `0` only
  (`TauCeti/RingTheory/Polynomial/Roots.lean`). No roadmap on main states squarefree
  decomposition of polynomials (searched all READMEs for squarefree decomposition / part /
  factorization, Yun, `contract`, vanishing derivative). POLY `ee86ee8`
  `POLY/Squarefree/Decomposition.lean` has the characteristic-`0` / small-degree forms only.
  Locators read: vzGG (2) and Algorithm 14.19, p. 394 (PDF 408); (4), Corollary 14.25 and the
  example `x^p − y`, p. 397 (PDF 411); Exercises 14.27 and 14.30, p. 426 (PDF 440).
- Q4: no filing-order constraint; README and `body.md` say that no route rests on a sibling.
- Checks: `notes/owner-sqfree.py` → `notes/owner-sqfree.out` (`python3 -I`): all polynomials of
  degree `≤ 10` over `𝔽_2` (2048), `≤ 7` over `𝔽_3` (6561), `≤ 5` over `𝔽_4` (4096) and `𝔽_5`
  (15625), with `0` and the constants: `f' = 0` ⟺ `p`-th power, with the explicit root; first
  target for all `f`; multiplicities in `gcd(f, f')`; second target for all `f ≠ 0`, and it
  fails for `f = 0`; `v` squarefree, `w' = 0`, root of `w`, the recursion gives the radical;
  the concrete values of the README Checks; vzGG Exercise 14.27(iv).
- One-tactic probes on the two new targets (`rfl`, `simp`, `decide`, `omega`, `ring1`, `tauto`,
  `exact?`): none closes (work directory `owner/P1.lean`, `P2.lean` and logs).
- Counts: 53 admitted targets, 6 proved API statements, 10 owned definitions, 2 local copies,
  14 `#check` pins.

## Sync with POLY `be3d095` (2026-12-07)

- `exists_hensel_lift_int`: `hp : p.Prime` dropped (POLY has no such hypothesis). Checked in
  `notes/sync-poly.py` → `notes/sync-poly.out` (`python3 -I`): 5428 cases over
  `p = 4, 6, 8, 9, 10, 12, 2, 3, 5`, `k = 1, 2, 3`, with `p ∣ lc(f)` and `deg f > deg g + deg h`
  included: exactly one monic `hₖ` modulo `p^k`; `p = 0`, `p = 1` by inspection.
- `exists_C_pow_dvd_sub_mul_of_dvd`: `hu : u.Monic` dropped. Same script: 108616 cases with the
  hypotheses satisfied, `u` not monic in 87912, `p ∣ lc(u)` in 64720, no violation; `u ≡ 0`
  modulo `p` never satisfies the hypotheses. Route replaced by the Bézout argument of POLY.
- `hensel_lift_int_unique` keeps `hp` as POLY does. The script found the lift unique for
  composite `p` too, and vzGG Theorem 15.14 needs only that `p` is not a zero divisor; dropping
  `hp` there would go beyond POLY and was not done.
- One-tactic probes on the two changed statements (`rfl`, `simp`, `decide`, `omega`, `ring1`,
  `tauto`, `aesop`, `exact?`; `exact?` alone in its own file): none closes.
- Counts unchanged: 53 admitted targets, 6 proved API statements, 10 owned definitions, 2 local
  copies, 14 `#check` pins. Compiles with 53 `declaration uses sorry` and nothing else.
