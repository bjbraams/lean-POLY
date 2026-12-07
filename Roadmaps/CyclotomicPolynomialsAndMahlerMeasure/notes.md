# Working notes: CyclotomicPolynomialsAndMahlerMeasure

## GAPS entries and targets

- GAPS 8.5(a), discriminant of `Φₙ` for all `n`: README 2.1 (three statements: field form,
  cleared form, explicit form with exact `ℕ` division).
- GAPS 8.5(b), resultant of two cyclotomic polynomials: the absolute value is
  HabiroCyclotomicCompletions 4.1 (consumed, not restated); README 2.2 adds the sign
  `Res(Φₙ, g) ≥ 0` for `n ≥ 3` and states the signed resultant as a prose corollary.
- GAPS 8.6, coefficients: Migotti (3.1), two odd prime factors (3.2), `n < 105` (3.3), `Φ₁₀₅`
  (3.4), Schur (4.1–4.3, unboundedness as prose corollary), Suzuki (4.4).
- GAPS 16.5, cyclotomic factors and `2 cos(rπ)`: 5.1–5.4. Kronecker for the Weil height is
  ClassicalArithmeticCompletion 6.16 and HeightsAndUnits 1.3 (border); Lehmer, Dobrowolski,
  Smyth, `θ₀` are ClassicalArithmeticCompletion 6.5, 6.48, 6.59, 6.60, 6.70, 6.73.
- GAPS 16.8, multivariate Mahler measure: Layer 6. Smyth's `m(1 + x + y)` and Boyd–Lawton go
  to *Beyond* (special values and limits are a separate subject).

## Decisions

- Schur's primes: lean-POLY uses post-pin `TauCeti.tendsto_primeCounting_mul_sub_mul_div`. The
  README follows Prasolov's dyadic argument with Mathlib `Chebyshev.pi_ge` (only a lower bound for
  `π` is needed). The post-pin declaration is listed in body.md only.
- `discr_cyclotomic_eq_numberField_discr` assumes `[NumberField K]` rather than producing the
  instance with `haveI` in the statement.
- `exists_primes_schur` has no hypothesis on `t`; the truncation and Schur's theorem need only odd
  `t` (no `t ≥ 3`), checked at `t = 1` including `s = {2}`.
- `exists_coeff_cyclotomic_eq` bounds the index by the degree, so that `z = 0` is not trivial.
- `logMahlerMeasure` uses Mathlib's `log 0 = 0`; integrability holds for every `P`, the null-set
  statement and additivity of `m` need `P ≠ 0` (control `P = 0`, `Q = 2`); multiplicativity of
  `M` holds for all `P, Q`.
- The proved lemma `mahlerMeasure_map_prod_cyclotomic` is a short composition of Mathlib's
  `prod_mahlerMeasure_eq_mahlerMeasure_prod` and `cyclotomic_mahlerMeasure_eq_one`.
- Headline count: 33 Lean-named headlines (32 admitted), just above the threshold of 30 for
  merging into IrreducibilityCriteriaAndPrimeDivisors.

## Ownership questions (for the owner; not in the README)

- Whether the signed form of 8.5(b), i.e. `Res(Φₙ, g) ≥ 0` combined with Habiro 4.1, belongs
  here or with HabiroCyclotomicCompletions.
- Whether, at 33 headlines, this draft stands alone or merges into
  IrreducibilityCriteriaAndPrimeDivisors.

## Locators (printed page = PDF page − offset)

- Prasolov, offset 12: Theorem 3.3.1, p. 90; Theorem 3.3.5, p. 93; §3.3.5, p. 94; §3.3.6,
  pp. 95–96; §3.3.7 Lemma and Schur/Suzuki, pp. 96–97; Example, p. 174; Theorem 4.5.4, p. 175;
  Theorem 4.5.6, p. 176.
- Stewart, offset 10: Exercises 21.7–21.12, p. 264.
- Lang, offset 14: p. 281 (`Φ₁₀₅`, coefficient `−2` at `X⁷` and `X⁴¹`).
- Bourbaki Algebra II: Chapter V, §11, Exercise 19, p. A.V.165 (PDF 278).
- Brunault–Zudilin, offset 16: Prop 1.1, p. 2; p. 8; (3.1), p. 30; Prop 3.1, p. 31; Prop 3.2 and
  Ex 3.2, pp. 32–33; p. 35 (powers of variables, Ex 3.3); Prop 3.4, p. 36; Theorem 3.5,
  pp. 37–38.
- Borwein, offset 8: p. 15; p. 43.

## Numerical checks

Scripts and outputs in `notes/` (run with `python3 -I`):
- `cyclotomic_checks.py` → `cyclotomic_checks.out`: Layers 1–4. Its section labels predate the
  README numbering: its "2.4" is README 2.2, its "3.1–3.3" are README 3.1–3.2, its "3.4, 3.5" are
  README 3.3–3.4, and its "4.2, 4.3, 4.4" cover README 4.1–4.4.
- `kronecker_mahler_checks.py` → `kronecker_mahler_checks.out`: Layers 5–6 (mpmath roots,
  sympy minimal polynomials, quadrature and iterated Jensen in two variables).
- `extra_checks.py` → `extra_checks.out`: the Lam–Leung form of 3.1, the `n = 1` control of 2.2
  and the control of 6.2.

## Compilation

`Suggested.lean` compiles with `scratch_poly/compile.sh` (32 `sorry` warnings, no other
messages). A scratch copy with `pp.numericTypes` was checked for binders: numerals are typed as
intended (`(2 : ℕ) * n` in 1.1, `(-1 : ℤ)` signs in 2.1, `(1 : ℤ) - ↑s.card` in 4.3, `(2 : ℝ)`
powers in 6.5). Missing Tau Ceti oleans (Height/MahlerMeasure, Cyclotomic/Computable and their
dependencies) were built into the scratch overlay first.
