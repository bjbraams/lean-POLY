# Working notes: IrreducibilityCriteriaAndPrimeDivisors

These notes are not part of the roadmap.

## GAPS entry → README target

- 5.4 (Newton polytopes, Ostrowski): Layer 1. `MvPolynomial.newtonPolytope` over a commutative
  semiring; `newtonPolytope_mul_subset` (any semiring), `newtonPolytope_mul` (no zero divisors),
  `coeff_mul_of_mem_extremePoints`, `newtonPolytope_pow`, `vectorSpan_newtonPolytope_mul`, the
  Laurent forms, and the new segment criterion. The real case is NN-SOS 1.2.
- 5.5 (Osada, Brauer): 2.1 and 2.2. Perron consumed from CAC 3.1, 3.2, 3.21, 3.30, 3.39, 3.45
  (2.3, prose).
- 5.6 (small values): 3.1 Pólya, 3.2 Schur's products, 3.3 truncated exponential. CAC 3.9 and
  3.35 named as borders.
- 5.7 (Cohn): CAC 3.10, 3.31, prose in *Beyond* and *Scope*.
- 5.9 (Ljunggren–Selmer trinomials): Layer 4; Selmer's `xⁿ − x − 1` is Mathlib.
- 5.10 (Hilbert, arithmetic-progression form only): Layer 7, Theorem 46 as
  `MvPolynomial.exists_forall_irreducible_specialize` and the one-parameter consequence. Hilbert
  irreducibility itself (rational parameters, Zariski density) and the integral thin-set count are
  consumed from IG.2.4–2.5.
- 16.1 (rational-function and fixed-divisor parts): 5.1 and 5.2. CAC 3.6, 3.38, 3.43, 3.57 own the
  binomial basis, Gregory–Newton and detection on consecutive integers.
- 16.2 (Schur's theorem on prime divisors): Layer 6.

## Decisions

- Integer-valuedness is the explicit hypothesis `∀ n : ℤ, ∃ m : ℤ, f.eval (n : ℚ) = m`, since CAC
  3.6 has no Lean name.
- Monic criteria are stated as `Irreducible f` in `ℤ[X]`; Pólya's theorem is over `ℚ` because its
  hypothesis does not give primitivity (`2((x − 1)⋯(x − 10) + 1)`).
- Schur's plus-sign classification is in `ℤ[X]`, where the empty product gives the prime `2`.
- Ljunggren with `n > 2m`: at `n = 2m` the exceptional pattern fails (`Φ₁₀₈ = x³⁶ − x¹⁸ + 1`).
- The common-root lemma uses `Polynomial.mirror`, matching
  `Polynomial.IsUnitTrinomial.irreducible_of_coprime'`; it was checked for all `0 < m < n ≤ 24`.
- PS 101 is stated for integer-valued `f ∈ ℚ[X]` (as in the source), not for `f ∈ ℤ[X]` only;
  for arbitrary `f ∈ ℚ[X]` it fails: `(x − 1/2)/3` never takes integer values.
- Prasolov's Theorem 5.1.6 prints the union of the sets of prime divisors; the proof gives the
  intersection, which is the headline.
- Prasolov's proof of Theorem 2.2.7(b) is replaced by the Kronecker argument.
- Schinzel's Lemma 2 is proved by a different route (integral weak Hilbert from IG.2.5, descent
  from `ℚ` to `K` by the primitive-element argument of IG.2.4's permanence, Jordan and
  Chebotarev), so that no form of Hilbert's theorem is owned here. The weak Hilbert step and the
  descent are prose route steps.
- Coleman's slopes are a route step, not a headline: the pin has no real-valued `p`-adic
  valuation on `ℚ` as an `AddValuation`; it is built from `padicValRat` in the route.
- The truncated exponential is not an owned definition: the statements of 3.3 use Mathlib's
  `PowerSeries.trunc (n + 1) (PowerSeries.exp ℚ)` (`trunc m` keeps degrees `< m`; indices `0`,
  `1`, `2`, `3` give `0`, `1`, `1 + x`, `1 + x + x²/2`, checked in Lean).

## Ownership questions (for the owner; not in the README)

- The progression form 5.10 is derived from IG.2.5 (integral thin-set count, with the thin-set
  description of non-full specialization), not from IG.2.4 alone, plus an owned descent step from
  `ℚ` to a number field that repeats the primitive-element argument of IG.2.4's permanence with
  integral parameters. Should IG own an integral form of Hilbert's theorem over number fields, or
  is the descent owned here?
- `MvPolynomial.newtonPolytope` here is over any commutative semiring, while NN-SOS 1.2 defines
  `newtonPolytope` for real coefficients only (Tau Ceti main now has the general definition).
  Which roadmap owns the general definition and its API?

## Scripts (`notes/`, run with `python3 -I`)

- `check_newton_polytope.py` → `.out`: Ostrowski on 299 random products; `ℤ/4ℤ` control; segment
  examples; Laurent cancellation.
- `check_dominant.py` → `.out`: Osada (420 strict, 2772 equality cases), Brauer (280 cases),
  controls.
- `check_small_values.py` → `.out`: Pólya's bound, Schur's products (126, 501, 119 sets), the
  truncated exponential for `n ≤ 20`, Coleman's vertices and slopes for `p ≤ 7`, `n < 60`.
- `check_trinomial.py` → `.out`: Ljunggren for `n ≤ 30`, `2m < n` (840 trinomials, 98
  exceptional), common roots for all `m < n ≤ 24`, `xⁿ + x + 1`, `Φ₁₀₈`.
- `check_integer_valued.py` → `.out`: fixed divisors, primitive bound, rational functions, prime
  divisors of `x² + 1`, `x³ − 2`, Schur's example to `2000`, common prime divisors.
- `check_hilbert.py` → `.out` (stderr discarded: sympy deprecation warnings): progressions for
  `x² − t`, `x³ − t`, the biquadratic `x⁴ − 2(t + 2)x² + (t − 2)²` reducible modulo every prime
  below `200` at `t = 3`.

## Compilation

`/ufs/braams/TauCetiRoadmap/scratch_poly/compile.sh Suggested.lean`: 39 `sorry` warnings, no other
messages. Counts: 46 Lean-named theorems, 39 admitted, 7 proved (3 API lemmas of the definitions,
`Polynomial.den_dvd_count_newtonSlopes`, 3 corollaries of targets); 5 owned definitions, 2 local
copies. A scratch copy with `set_option pp.numericTypes true` and `#check` of every theorem is
in the work directory.
