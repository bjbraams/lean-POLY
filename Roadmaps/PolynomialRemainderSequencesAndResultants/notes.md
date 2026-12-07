# Working notes: PolynomialRemainderSequencesAndResultants

These notes are not part of the roadmap.

## GAPS entry → README target

- 1.8 (Newton interpolation over a field): 1.1, with no owned divided difference (owner's
  decision on Q1 of the pre-review). The Newton coefficient on `a_i, …, a_{i+k}` is the
  coefficient of `X^k` of `Lagrange.interpolate (Finset.Ico i (i + k + 1)) a b`. Targets:
  `coeff_interpolate_Ico_succ` (the recurrence, from Mathlib's
  `Lagrange.interpolate_eq_add_interpolate_erase`), `interpolate_Ico_sub_C_coeff_mul_nodal`
  (adding a node), `interpolate_Ico_eq_sum_C_coeff_mul_nodal` (Newton's form), all three for
  nodes `a_i, …` with any first index `i`. Explicit formula with nodal weights, the polynomial
  case and the identification with the divided difference of SplinesAndMultiresolution 1.1–1.2
  as prose. Linearity is Mathlib's (`Lagrange.interpolate` is a linear map).
- 2.2 (pseudo-division): 2.1 `pseudoQuo`, `pseudoRem`, identity, degree, uniqueness, divisibility
  (any commutative ring, GAPS had an integral domain for divisibility); 2.2 base change.
- 2.6 (extended Euclid): 3.1 invariants for every index; 3.2 degrees, length, last remainder,
  cofactor degrees, quotient degree sum; 3.3 `sturmSeq` bridge and pseudo-remainder sequences.
  Lemma 3.8 (vii) and degree-bounded Bézout coefficients as prose.
- 3.7 (squarefree, Yun): 4.1 for `f ≠ 0` with `lc(f)` (GAPS: monic); 4.2 gcd with derivative and
  `f / gcd(f, f′)`; 4.3 Yun invariants and correctness, for `f ≠ 0`.
- 3.8 (Mason–Stothers): 5.1 `mason_stothers` (`n₀` over any field); 5.2 `davenport`. Fermat as
  prose (Mathlib `Polynomial.flt` plus zero cases); Davenport equality example as a Check.
- 4.1 (Bézoutian): HypergeometricMotives 3.8 owns the definition and det for exact degrees;
  the formal-degree determinant is prose (6.1). Owned here: rank and signature (6.1, 6.2) with
  their Euclidean steps; Corollaries 9.8–9.9 as prose for the Hermite consumer (the sibling draft
  RealRootCountingAndIsolation, described by content in the README).
- 4.8 (trinomials): 7.2 `discr_X_pow_add_C_mul_X_pow_add_C` (Swan), with the binomial resultant
  `resultant_X_pow_sub_C_X_pow_sub_C` as route lemma of standing; `k = 1` as prose.
- 4.10 (elimination and extension): 7.1 `map_resultant_eq_zero_iff` over a commutative ring;
  membership and the multivariate form as prose.

## Decisions

- Demoted to prose (one or two steps from a target or supplier): the explicit formula for the
  Newton coefficient (Mathlib's `Lagrange.coeff_eq_sum`), `fermat_le_two` (Mathlib
  `Polynomial.flt`), `natDegree_davenport_example` (a computation; Check), the Bézout determinant
  at formal degrees (HGM 3.8 + `resultant_add_mul_right`).
- Prasolov Example 1.3.10 prints `(−1)ˢ`; the correct sign at Mathlib's (and Prasolov's own)
  Sylvester convention is `(−1)^{(r+1)s}`; they differ exactly when `r` and `s` are both odd
  (`notes/checks_resultants.out`). Prasolov's convention: `S(f, g)` with rows of `f` first,
  `R(f, g) = det S`; for `r = s = 1`, `det [[1, −a], [1, −b]] = a − b`.
- `gcd_derivative_eq_prod_squarefreeFactor_pow` needs `f ≠ 0` (`gcd 0 0 = 0` vs product `1`);
  `div_gcd_derivative_eq` does not (both sides `0`).
- Yun with non-monic `f`: invariants carry `C (lc f)`; `hᵢ` is a monic gcd so unaffected.
- Pseudo-remainder sequence relation stops at `ℓ + 1`: `pseudoRem p 0 = 0` but `p % 0 = p`.
- Signed remainder signs: `(−1)^{⌊i/2⌋}`, from `sturmSeq p q = p :: sturmSeq q (−p % q)`.
- Signature: Mathlib's root-level `sigPos`/`sigNeg` (not in a namespace at the pin).
- Mathlib's `Polynomial.abc` needs `[DecidableEq k]`; fine over any field classically.

## Ownership questions for the owner (not in the README)

- ROADMAP_PLANS gives GAPS 4.1 (Bézoutian) to this roadmap, but HypergeometricMotives 3.8 (on
  main) already owns the Bézout matrix and its determinant for exact degrees. This draft consumes
  it by verbatim copy and owns only rank and signature. Should the signature theorem instead sit
  with the real-root-counting sibling?
- Boundary with SplinesAndMultiresolution 1.1–1.2 (decided: no owned divided difference): on
  distinct real nodes `coeff_interpolate_Ico_succ` is the defining recursion of that roadmap's
  divided difference read through its 1.2; here it is a theorem over every field.

## Checks (scripts and outputs in notes/)

- `common.py`: Mathlib Sylvester matrix, resultant and discriminant conventions (verified against
  sympy: `Res(x+1, x−1) = −2`, `Res(2x³−x+5, 3x²+x−7) = −753`, `disc = −2692`).
- `checks_interp.py/.out`: Layer 1 in its first form (with an owned divided difference).
- `checks_newton.py/.out`: Layer 1 in its present form, with Mathlib's junk conventions for
  `Lagrange.interpolate`: the three targets on random distinct nodes for `i = 0..3`, `k = 0..3`,
  the instances of the README Checks and the negative controls on nodes that are not distinct.
- `checks_pseudo_euclid.py/.out`: Layers 2–3.
- `checks_squarefree.py/.out`: Layer 4 over `ℚ`, `GF(11)`, `GF(13)`, negative controls in `GF(3)`.
- `checks_mason.py/.out`: Layer 5.
- `checks_bezout.py/.out`: Layer 6 (HGM formula vs bivariate quotient, det at formal degrees,
  rank, signature vs Cauchy index, Euclidean step, Corollaries 9.8–9.9).
- `checks_resultants.py/.out`: Layer 7 (binomial resultants, Swan `n ≤ 8`, specialization).
- `checks_named.py/.out`: the named instances quoted in the README Checks (fix round).
- `check_form.py`: line lengths, broken code spans, README code spans present in Suggested.lean.

## Compilation

- `scratch_poly/compile.sh <absolute path>/Suggested.lean`: 41 `sorry` warnings, nothing else
  (second revision: house form, `import Mathlib` and one Tau Ceti module; five API statements are
  proved).
- One-tactic probes in `scratch_poly/work/PolynomialRemainderSequencesAndResultants/conform/`:
  `Probe.lean` (`rfl`, `simp`, `decide`, `omega`, `ring1`, `exact?`, then `simp` with the owned
  definitions unfolded; `probe.log`) and `Probe2.lean` (only the last; `probe2.log`). No statement
  closes; `exact?` ran out of heartbeats on 18 of the 41 and found nothing on the other 23.
  `Probe.lean` also imports the three Tau Ceti modules that `Suggested.lean` does not import and
  checks the five names given in docstrings.
- `conform/convert.py` rebuilds `Suggested.lean` from the copy saved before the second revision.
- First round: scratch copy with `set_option pp.numericTypes true` in the same work directory
  (`SuggestedPP.lean`, `pp.log`).
