# Working notes: PolynomialsOverFiniteFields

Not part of the roadmap. Pins: Mathlib `1b1ccf4`, Tau Ceti `2fd255d`.

## GAPS entries and targets

- 9.2 (the part not owned elsewhere): factorization over `𝔽_{q^k}` = 1.1
  `normalizedFactors_map_of_irreducible` (distinct, `gcd(k, m)` factors, degree `m / gcd`) and
  `irreducible_map_iff_coprime`. Root description and divisibility criterion: Mathlib / Tau Ceti.
  The product formula has no Lean name (third revision): one step from Tau Ceti main's
  `mem_normalizedFactors_X_pow_card_pow_sub_X_iff` and `separable_X_pow_card_pow_sub_X`; named
  in Scope only.
- 9.3: Gauss's identity and the Möbius formula are consumed (prose in 2.1): Check of
  CharacterSumsOverFiniteFields 3.1 on main; route of #3453 RiffleShufflesAndFiniteFieldPolynomials
  2.1 (open) together with CombinatoricsOfWords 4.1 (main). Owned: the density `qⁿ ≤ 2nN` for
  `n ≥ 1` (2.1) and the uniform asymptotics 2.2 `tendsto_mul_ncard_monicIrreduciblesOfDegree_div`.
  The upper and lower bounds are consumed from FiniteReductiveGroups 5.1 (`n ≥ 2`, `N* = N`);
  the strict integer form `qⁿ < nN + 2q^⌊n/2⌋` has no Lean name (third revision) and is named in
  Scope only. `N_q(n) ≥ 1` is Tau Ceti at the pin.
- 9.5: Layer 3. `order` (def) with 3.1 API; 3.2 irreducible (root order, divides `q^m − 1`,
  degree = `ord_e(q)`, `order_pow` = L–N 3.8); 3.3 cyclotomic criterion and count (L–N 3.5,
  stated for all `e`, `m ≥ 1`, multiplied out); 3.4 `IsPrimitivePolynomial` (def), minpoly form,
  order form (no irreducibility hypothesis), count (`m · # = φ(q^m − 1)` for all `m`), L–N 3.18.
- 9.7: Layer 4. Hermite (both forms, L–N 7.4, 7.6), Lemma 7.3, Cor 7.5, character criterion 7.7,
  degree one (over any commutative ring), monomials (`k ≥ 1`), 7.10, 7.11, Dickson 7.16 (all `k`,
  `a ≠ 0`). Beyond GAPS: 7.3, 7.6, 7.7, 7.10, 7.11.
- 9.8: Layer 5. `IsLinearized` (def); linearity, composition (additivity is a prose step of the
  route of 5.1, from `add_pow_char_pow`; third revision); roots form a subspace in
  any extension; multiplicity = `natTrailingDegree` (no splitting hypothesis); subspace polynomials
  and their `q^k`-th powers (L–N 3.52 in full); permutation criterion (L–N 7.9).
- 9.10: Layer 6. Lemma 6.10 (`card_inter_modEq_of_parallel`); Warning's second theorem
  `card_pow_le_card_solutions` without `fᵢ ≠ 0` and without `d < n` (ℕ subtraction makes the
  bound `1` for `d ≥ n`); `normForm` with evaluation, homogeneity and the sharpness statement.
  Chevalley–Warning is Mathlib; Ax–Katz is CrystallineCohomologyPartII 6.6.
- 11.9(a): Layer 7 `natCard_gal_eq_lcm` (order of Gal and degree of the splitting field), no
  separability. Cyclicity and the Frobenius generator: Mathlib; cycle type: Tau Ceti
  `fullCycleType_eq_map_natDegree_normalizedFactors` at the pin. 11.9(b) is the completed
  PolynomialGaloisGroups; 11.9(c) is the sibling radicals draft.

## Decisions

- Counts with division are stated multiplied out (`m · count = φ(e)` or `0`), so `m = 0` and
  non-divisible cases need no special treatment.
- `order` returns `0` when no `X^e − 1` is divisible (junk), differing from L–N for `f(0) = 0`;
  every theorem assumes `f(0) ≠ 0` where it matters.
- `IsPrimitivePolynomial` uses the same shape as the post-pin Tau Ceti definition
  (`Monic ∧ Irreducible ∧ orderOf (AdjoinRoot.root f) = q^deg − 1`) so that the eventual merge is
  a rename; the README does not mention the post-pin file.
- `IsPermutationPolynomial` over every commutative ring (only the degree-one lemma uses it).
- `IsLinearized q L` as a support condition; the theorems fix `q = Nat.card K` for a finite
  subfield `K` with `[Algebra K F]`, so `𝔽_{q^m}` is any finite `F ⊇ K`.
- Warning's second theorem: dropping `d < n` and `fᵢ ≠ 0` is harmless (checked).
- The density bound `qⁿ ≤ 2nN` was checked for all `n ≥ 1` (vzGG only claims `qⁿ ≥ 16`); the
  finite remaining cases are listed in the route.

## Owner decisions (third revision)

- The strict integer bound, the product formula and `IsLinearized.aeval_add` have no Lean name:
  each is one step from Tau Ceti main (or from the pin). Proofs of the two steps from main's
  statements compile at the pin (`step.lean` in the scratch work directory `demote/`): the product
  formula in about twenty lines from the membership form and the separability, the additivity in
  about ten lines from main's two lemmas and also from `add_pow_char_pow` alone.
- Layer 2 no longer derives the bounds from Gauss's identity: it consumes FiniteReductiveGroups
  5.1. The three exceptional cases of the density use the formula of 5.1:
  `n N_q(n) = 2, 6, 6` at `(q, n) = (2, 2), (3, 2), (2, 3)`.

## Ownership questions for the owner (earlier rounds)

1. Gauss's identity / Möbius formula: consumed as prose (no Lean name here). A post-pin Tau Ceti
   file already proves them (`TauCeti/FieldTheory/Finite/Irreducible/Count.lean`), together with
   the upper bound under the same name `Polynomial.mul_ncard_monicIrreduciblesOfDegree_le` and the
   lower bound in ℤ. Keep 2.1's upper and lower bounds as targets, or drop them in view of the
   post-pin file?
2. `depends on: #3453` is listed although no route rests on it (Gauss's identity is one line from
   1.1). Keep or drop?
3. Primitive polynomials (3.4) are post-pin Tau Ceti (definition and count). Keep as targets?
4. Permutation-polynomial results beyond GAPS 9.7 (7.3, 7.6, 7.7, 7.10, 7.11): keep here, or leave
   7.10/7.11 to a later roadmap?
5. Dickson polynomials: the permutation criterion is owned here; a sibling draft on polynomial
   composition/decomposition may also discuss Dickson polynomials. Border to confirm.

## Numerical checks (scripts and outputs in notes/)

- `ff.py`: arithmetic in `𝔽_{p^r}` and in `𝔽_q[X]` (shared helpers).
- `irreducibles.py` → `irreducibles.out`: `N_q(n)` tables; Gauss and Möbius; the product formula for
  `qⁿ ≤ 300` (and `n = 0` failing: `0` vs `1`); all bounds of 2.1 for 18 prime powers `q ≤ 128`,
  `n ≤ 40` (density equality at `q = 2, n = 2`; failure at `n = 0`); the uniform error table;
  factorization over `𝔽_{q^k}` by Frobenius orbits and directly over `𝔽₄`.
- `order.py` → `order.out`: 3.1–3.4 on all polynomials of small degree over `𝔽₂, 𝔽₃, 𝔽₄, 𝔽₅`;
  controls: `order_pow` at `b = 0`, the count at `m = 0, e = p`, the cyclotomic criterion without
  coprimality (`X² + X + 1 ∣ Φ₂₄` over `𝔽₂`).
- `perm.py` → `perm.out`: five criteria vs bijectivity (exhaustive for `q ≤ 5`, sampled for
  `q = 7, 8, 9`, including degree `≥ q`); `q!` count; Cor 7.5; monomials (`k = 0` control); 7.10
  (`r = 0` control at `q = 2`); 7.11; Dickson for `k < 40`, all `a ≠ 0` (`a = 0` control:
  `q = 2, k = 3`).
- `linearized.py` → `linearized.out`: additivity, linearity, subspace of roots, multiplicity =
  trailing degree, permutation criterion, subspace polynomials and `q`-th powers, composition, in
  `𝔽_{2⁶}, 𝔽_{2⁴}, 𝔽_{3⁴}` for `q = 2, 3, 4, 9`; control: `X²` over `𝔽₁₆` is not `𝔽₄`-linear.
- `warning.py` → `warning.out`: Warning's second and first theorems and Lemma 6.10 on random systems
  (zero polynomials and `d ≥ n` included); control: dimension `d − 1`; norm forms for seven
  `(q, n)`; control `x² + y²` over `𝔽₅`.
- `galois.py` → `galois.out`: splitting degree = lcm of distinct factor degrees for every monic
  polynomial of small degree over `𝔽₂, 𝔽₃, 𝔽₄, 𝔽₅` (squarefree or not).

## Compilation

`/ufs/braams/TauCetiRoadmap/scratch_poly/compile.sh <absolute path>/Suggested.lean`: 42 `sorry`
warnings, no error and no other warning (50 theorems, 8 proved; third revision). A scratch copy
with `set_option pp.numericTypes true` and `#check @` of the
headlines (work dir `pp.lean`) was inspected: no `∀ x > 0` binders; big operators are
parenthesized as intended (`Nat.card K ^ n < n * … + 2 * …`, `∏ d ∈ n.divisors, ∏ g ∈ …, g`).

## Second pre-review (2026-12-08)

- Layer 1 (factorization over `𝔽_{q^k}`, GAPS 9.2 in part) is demoted: Tau Ceti main proves it
  (`TauCeti/FieldTheory/Finite/Minpoly/BaseChange.lean`). Layer numbers 2–7 are kept.
- Layer 5 yields to the open AdditivePolynomialsAndWoundUnipotentGroups (#4683): additivity,
  `𝔽_q`-linearity, composition and subspace polynomials are consumed (its 1.2, 2.3); the roots
  (5.2) and the permutation criterion (5.3) stay. 37 `sorry`, 45 theorems.
- `notes/fix2_checks.py` → `fix2_checks.out`: the added controls of 3.4 and the count in the
  route of 6.1.
