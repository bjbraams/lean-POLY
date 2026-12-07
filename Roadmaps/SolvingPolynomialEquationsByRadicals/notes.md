# Working notes: SolvingPolynomialEquationsByRadicals

These notes are not part of the roadmap.

## GAPS entry → README target

- 11.1 (extension of isomorphisms, degree divides `n!`): 1.1 `exists_ringHom_extend` (proved
  API), `exists_ringEquiv_extend`; 1.2 `of_map_eq_mul`, `finrank_dvd_factorial_natDegree` (no
  separability; Tau Ceti has only the separable form `natCard_gal_dvd_factorial_natDegree`).
- 11.4 (Cardano): 4.1 `cardano`, `exists_cardano`, `exists_cardano_of_roots`; the classification
  by discriminant is consumed from Completed PolynomialGaloisGroups Layer 3.
- 11.5 (Ferrari): 4.2 `vieta_of_X_pow_four_add`, `ferrari_prod`, `ferrari_sum` (proved API),
  `ferrari_prod_X_sub_C_sq`, `ferrari_factorization`; the identification with Tau Ceti's
  resolvent cubic is a Check; quartic classification consumed (Completed PGG Layer 4).
- 11.6 (Kummer theory, Lagrange resolvents): (a)–(b) radical extensions cyclic / degree: Tau Ceti
  Kummer files at the pin (named in Scope); (c) resolvents: Layer 2; (d) correspondence: Layer 3,
  consuming the intermediate fields of a finite Kummer extension from Tau Ceti at the pin
  (`TauCeti/FieldTheory/Kummer/IntermediateField.lean`).
- 11.8 (general polynomial has group `Sₙ`): consumed from ArithmeticDynamics 5.59 (first level)
  for `n ≥ 2`, `(n, char) ≠ (2, 2)`; remarks in 5.3 for `n ≤ 1` and the quadratic in
  characteristic `2`. Layer 5 owns the fixed field of `Sₙ` (5.2), the irreducibility and
  Abel–Ruffini (5.3), and the quintic family 5.4.
- 11.9(c) (density of factorization patterns): Layer 7.
- 11.10 (Gauss–Wantzel): Layer 6.
- Not here: 11.7 (PolynomialGaloisGroupsPartIII 3.1–3.2, on main; consumed), 11.9(a)
  (finite-fields sibling), 11.9(b) (Completed NumberFieldArithmetic 3.10 and Tau Ceti
  `fullCycleType_galActionHom_restrict_eq_factorDegrees`; Completed PGG Layer 5 owns only
  `factorDegrees`).

## Decisions

- Abel–Ruffini for the general polynomial is stated over every field, as non-membership of the
  roots in `solvableByRad F (AlgebraicClosure F)` (the PGG-III convention); Mathlib's
  `isSolvable_gal_of_irreducible` has no characteristic hypothesis, so no route rests on PGG-III;
  the group `Sₙ` for `n ≥ 5` is ArithmeticDynamics 5.59, also without characteristic hypothesis.
- `lagrangeResolvent` is a linear map in `y` (Escofier's resolvent is linear in `x`); the
  defining formula is a proved lemma. The sum length `n` is a parameter so that 2.1 needs no
  Galois hypothesis.
- Boundary with ClassicalArithmeticCompletion 7.71 (Lagrange resolvents for characters of a
  finite Galois group; owner's decision on Q1): what 7.71 states is not a target. The eigenvector
  identity in the Galois case is 7.71's equivariance at a generator, and `(1, y) ∈ F` is its
  trace statement; both are remarks of 2.1 naming 7.71. `lagrangeResolvent_apply_mul` (any
  automorphism with `σⁿ = 1`, no Galois hypothesis) is proved in `Suggested.lean`;
  `lagrangeResolvent_mem_range` keeps `(η, y)ⁿ ∈ F` and `(η, y)(η⁻¹, y) ∈ F`; inversion and
  generation stay targets.
- ArithmeticDynamics 5.59 (owner's decision on Q3): the Galois group `Sₙ` of the general
  polynomial is a prose corollary of 5.59 at level one (read through its 5.42), for `n ≥ 2` and
  `(n, char F) ≠ (2, 2)`. Outside 5.59 the statement is true and has no Lean name: `n ≤ 1` is
  trivial, and the quadratic (any characteristic) is irreducible and separable, hence has group
  `S₂`. Removed with the old route: `hasFullSymmetricGaloisGroup_genericPolynomial`,
  `MvPolynomial.exists_irreducible_hasFullSymmetricGaloisGroup` (the same group in another
  form) and `hasFullSymmetricGaloisGroup_map_iff` (the transport step). Irreducibility has its
  own route (Gauss's lemma, specialization to `Xⁿ + t`, Eisenstein). 5.2 and 5.1 together would
  prove the group `Sₙ` in every case; they enter 5.3 only through a Check.
- 5.4 stays a statement about `S₅` (owner's decision on Q2).
- Kummer correspondence over an algebraic closure `Ω`, with `HasEnoughRootsOfUnity F n`; the
  Galois group statement carries the explicit pairing as a conjunct.
- Ruler-and-compass constructibility defined geometrically (`IsRulerCompassConstructible`, with
  distinctness of lines and circles, radii as distances of distinct constructed points) and
  algebraically (`constructibleField`); their agreement is 6.1. lean-POLY has only the algebraic
  definition.
- `algebraicIndependent_esymm` is absent at the Mathlib and Tau Ceti pins and is on Tau Ceti main
  after the pin (`TauCeti/RingTheory/MvPolynomial/Symmetric/FundamentalTheorem.lean`, for
  `n ≤ |σ|`). By the no-duplication rule it has no Lean name here: 5.1 states it in prose, from
  two Mathlib lemmas, which are pinned by `#check`; a Check of 5.3 uses it.
- House form (second revision): `import Mathlib` and the five Tau Ceti modules that declarations
  use; `#check` pins of Mathlib route tools and of names from those five modules at the end of
  each layer under a `--` comment; Tau Ceti names from other modules are in docstrings with their
  files. Dotted declaration names (`IsSplittingField.…`, `MvPolynomial.…`) replace the namespace
  blocks, so that the README spans are the full names.
- Gauss–Wantzel in geometric form is `isRulerCompassConstructible_exp_iff`, proved from the three
  admitted statements, since the Summary names it.
- Neighbours found by content search: ArithmeticDynamics 5.59 (Odoni; first level is the group
  `S_d` of the general polynomial, `d ≥ 2`, `(d, char) ≠ (2, 2)`), Completed Multiquadratic
  (`TauCeti.Multiquadratic.sqrtTower`, radicands in the base field), and Tau Ceti's
  `TauCeti.IntermediateField.exists_sq_mem_range_adjoin_simple_eq_of_finrank_eq_two`, consumed
  in 6.3. Mathlib's `Polynomial.freeMonic` is the free monic polynomial; `genericPolynomial` is
  now its image over the field of fractions (variable `k` = coefficient of `Xᵏ`). Tau Ceti's
  `MvPolynomial.renameStabilizer` (renaming action on polynomials) is named in Scope.
- Owner's decisions (ROADMAP_PLANS.md §7): ruler-and-compass constructibility is owned here;
  Dedekind's reduction theorem is consumed from NumberFieldArithmetic 3.10; Galois's solvability
  theorem is consumed from PolynomialGaloisGroupsPartIII 3.1–3.2.
- Gauss–Wantzel: the two Lean-named headlines are in totient form; Stewart's Theorem 20.13 is the
  Fermat-prime form and is cited only for the composed prose corollary.
- The density theorem keeps lean-POLY's form (proportion of primes `≤ N`), reducible `f` allowed.
- #986 (radical criterion and explicit field embeddings) is superseded by #763 (now
  PolynomialGaloisGroupsPartIII on main) and is not consumed.

## Numerical checks (scripts in `notes/`, outputs kept beside them)

- `algebra_identities.py`: Cardano, the resolvent form (and its negative control), Ferrari's
  cubic, product and sum for every `i`, the shift to Tau Ceti's resolvent cubic, Ferrari's
  factorization (residue `(8u³+8pu²+(2p²−8r)u−q²)/(8u)`).
- `resolvents.py`: resolvent identities in `ℚ(i)(2^{1/4})/ℚ(i)`, inversion for `r = 0..3`,
  control `(i, 1) = 0`, `(−i, β) = 4β`.
- `galois_checks.py`: quintic family sweep (430 pairs `(a, b)`, 0 failures; `X⁵ − 2X + 2` has one
  real root), discriminants of the general quadratic and cubic, Kummer degrees over `ℚ`.
- `prereview_fixes.py`: the splitting fields of `X² ∓ √2` over `ℚ(√2)`; `X⁵ − 3X − 3` (one real
  root); 430 pairs and 466 triples in the sweep; `X⁵ + 15X + 12` (group of order 20, one real
  root, patterns modulo 427 primes) and `X⁵ − 2X + 2` (group of order 120);
  `[ℚ(2^{1/3}, ω) : ℚ] = 6`.
- `wantzel_density.py`: totient-power-of-2 set equals Fermat products up to `10⁵` (147 values),
  degrees of `∛2` and `cos(2π/9)`, factorization-pattern proportions for four polynomials.
