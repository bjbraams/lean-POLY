# Working notes: SymmetricPolynomialsAndBinaryForms

Not part of the roadmap. Map from lean-POLY GAPS entries to targets, decisions, and the numerical
checks (scripts and outputs in `notes/`).

## GAPS entries and targets

- 6.2(c) complete homogeneous generators: 1.1 `hsymmAlgHom_injective`, `hsymmAlgHom_surjective`
  (every commutative ring); Newton for `h` is consumed from SymmetricFunctions 1.4 (prose).
- 6.2(d) Artin basis: not owned. KLRAlgebras 0.2 (on main) owns the basis `x^a`, `0 ≤ a_r ≤ n − r`,
  of `Pol_n` over `Λ_n` over a commutative ring. Named in Scope; 4.1 gives the rank over a field.
  Settled: consumed (ROADMAP_PLANS.md §7).
- 6.4(a) power sums: 1.2 `psumAlgHom_injective` (generalized: `n!` a non-zero-divisor instead of a
  unit; `ℤ/4` shows necessity for `n = 2`), `psumAlgHom_surjective` (`|σ|!` a unit),
  `esymm_two_notMem_adjoin_psum`.
- 6.4(b) `z_λ` expansions: consumed, SymmetricFunctions 1.4 (on main), plus Tau Ceti's
  `sum_card_smul_psumPart_partition` (`n! hₙ` over every ring). Prose 1.4.
- 6.4(c) Waring: 2.1–2.2, `waringCoeff` (of a `Nat.Partition`), `prod_factorial_count_dvd`,
  `psum_eq_sum_esymmPart`, `psum_eq_sum_hsymmPart` (h-form added), sums over Mathlib's
  `Nat.Partition k` with `esymmPart`, `hsymmPart`; no owned index set. Not located
  in the local sources as a stated formula; derived from Macdonald (2.10′), (2.10).
- 6.4(d) power sums determine tuples: 1.3 `exists_perm_of_sum_pow_eq`.
- 6.7 alternating: 3.1–3.4 (`sq_alternant_fin_two`, `sq_alternant_fin_three` and
  `isAlternating_alternant` are proved API; divisibility by `xᵢ − xⱼ` and regularity of `Δ` are
  prose steps). Generalized from "domain with `2 ≠ 0`" to "`2` a non-zero-divisor"
  for divisibility, and to "`2` invertible" (any commutative ring) for the `Aₙ` decomposition.
  `Δ` is Tau Ceti's alternant for exponents `0..n−1` = `∏_{i<j}(xⱼ − xᵢ)` (POLY used the
  opposite sign, exponents `n−1−j`).
- 14.6 nonmodular CST: 4.1–4.5. `prod_degrees_eq_natCard` is stated over every field (route: 4.1 +
  `Representation.finrank_symmetricAlgebraInvariants`, no invertibility); POLY had `|G|`
  invertible. `jacobian_ne_zero_of_surjective_aeval` over every field (separability of the Galois
  extension), as `POLY.Representation.jacobian_ne_zero_of_surjective_aeval`.
  `isUnit_det_pderiv_of_aeval_eq` without invertibility, as POLY's lemma of the same name (which
  takes the nonvanishing of the determinant as a hypothesis). Sum formula and converse: faithful,
  `|G|` invertible.
- 14.8 forms: 5.1–5.4, over fields of characteristic `0` (COVERAGE Hypotheses). Discriminants via
  Mathlib `discrim`, `Cubic.discr`; quartic `I`, `J` via local copies of ArithmeticStatisticsPartI
  §0.3 `invI`, `invJ` evaluated at the generic coefficients (no owned discriminant definitions).

## Decisions

- Owner's decision (ROADMAP_PLANS.md): this family owns the CST converse and the degree formula when
  `|G|` is invertible; ReflectionInvariantTheory (on main) owns the char-0 cases 2.2, 2.4, 3.6.
  Our 4.2 (every field) strictly contains RIT 3.6 `prod_degrees_eq_card` (char 0); 4.5 contains
  RIT 3.6 `sum_degrees_eq_add_card_reflections` and the count part of 2.2; 4.4 contains RIT 2.4
  (faithful form). Ownership question: keep both (different hypotheses), or let one roadmap own.
- Post-pin Tau Ceti modules used by POLY (Degrees, ReflectingHyperplane, Hyperplane.Product,
  HilbertSeries, UniqueFactorization, CountLE, NewtonPolynomial, FundamentalTheorem,
  NoetherNormalization) are named only in body.md; the README routes own those steps (Hilbert
  series of Sym and of `K[θ]` in 4.1; multiset comparison in 4.4 via `card_filter_degrees_le_le`;
  Jacobian factorization in 4.5 via the different).
- `isUnit_det_pderiv_of_aeval_eq` has no invertibility hypothesis (trivial inertia ⇒ unramified
  in codimension one, for every finite group; Benson p. 86; lean-POLY proves it so).
- Counts: 24 admitted statements (17 headlines, 7 supporting), 3 proved API lemmas, 14 owned
  definitions, 4 local copies. Nothing padded, nothing merged.
- No open PR overlaps (384 open PRs scanned; #3794, #3797, #3347 checked).

## Locators read

Macdonald I (2.8)+Remark p. 22; (2.10), (2.10′), (2.11) p. 23; (2.12) p. 24; (2.14) pp. 24–25.
Bourbaki A.IV §6 Thm 1 p. A.IV.62; Prop. 3 p. A.IV.71; Corollary p. A.IV.72. Prasolov Thm 3.1.2
p. 81. Lang p. 193; Ex. IV.12 p. 215. Benson Thm 7.2.1 p. 83, proofs pp. 83–86; Thm 7.3.1 pp. 86–87.
Smith Prop. 4.4.3 p. 103. Sturmfels Prop. 1.1.3 p. 5; Thm 2.4.1 p. 44; Thm 4.2.7 p. 152; Cor. 4.2.8,
4.2.9 p. 153; Thm 4.3.1 p. 155; Cor. 4.4.1 p. 162. Olver Ex. 2.24 (2.29)–(2.30) p. 29; Def. 2.41 and
paragraph p. 39; Thm 2.42 p. 40.

## Numerical checks (python3 -I, outputs `*.out`)

- `check_generators.py`: Newton for `h` (4 variables, `k ≤ 6`); `e` in `h`; `e₂` over `ℤ` needs
  `1/2`; `ℤ/4` relation `2(Y₁² − Y₂)`; `𝔽₂` `p₂ = p₁²`; `𝔽_p`, `n = p` counterexample; `𝔽₅`,
  `n = 3` exhaustive determination.
- `check_waring.py`: integrality `k ≤ 12`; both forms in 2, 3, 5 variables, `k ≤ 6`; explicit
  coefficients; sign negative control; Newton recursion for the universal `Wₖ`, `k ≤ 9`.
- `check_alternating.py`: `det(x_i^j) = ∏_{i<j}(xⱼ − xᵢ)`, alternating, `n ≤ 4`; `Δ²` for `n = 2, 3`
  with negative control; `A₃` decomposition example (`h = −1/2`).
- `check_cst.py`: `S₃/𝔽₅`, `μ₃/𝔽₇`, `GL₂(𝔽₂)`, `GL₂(𝔽₃)` (product holds, sum fails: 14 vs 22),
  `{±1}/𝔽₅²`, degree comparison, Hilbert series of `S₃`.
- `check_binary_forms.py`: Cayley–Sylvester table `d, k ≤ 8`; Hermite `≤ 10`; box symmetry; Hilbert
  series for `d = 2, 3, 4`; quintic negative control; joint kernel of `Ω, Δ` = CS for eleven
  `(d, k)`; discriminants and `I`, `J` killed; `I, J` invariance under an `SL₂(ℚ)` matrix; rank of
  the Jacobian of `(I, J)`; `𝔽₂` negative control (`a₁` invariant).
- `check_spans.py`: README code spans against Suggested.lean, line lengths.

## Second revision (house form, 2026-12-07)

- `Suggested.lean`: `import Mathlib` and six Tau Ceti modules; no `module` header; 14 `#check`
  pins at the ends of the layers; Tau Ceti suppliers of other modules in docstrings.
- One-tactic probe of every `sorry`: none closes. The two discriminants are proved (`simp`/`rw`
  and `ring`).
- Tau Ceti main at `92cc747`: `MvPolynomial.X_sub_X_dvd_of_rename_swap` and
  `MvPolynomial.isRegular_vandermonde` imply the two demoted statements in one step each.
- Neighbours found by content: ModularCurvesPartII 0.2 (local Serre criterion, tame),
  ArithmeticStatisticsPartIII 2.2 (coefficient vectors of binary forms), Foams 2.11 (Young
  diagrams in a rectangle), ArithmeticVolumesAndIntegralFormsOnUnitaryShimuraVarieties 8.14c
  (antisymmetric polynomials); pinned Tau Ceti: the unnamed subtype behind `FormIndex`,
  `MvPolynomial.linearSubstRep`, `TauCeti.SpecialLinear.binaryForms`.
- Scripts and outputs of this revision:
  `/ufs/braams/TauCetiRoadmap/scratch_poly/work/SymmetricPolynomialsAndBinaryForms/conform/`
  (`check_jacobians.py`, `probe*.lean`, `check_spans.py`, `build_lean.py`, `edit_*.py`).
- Locators read in addition: Benson, Proposition 5.4.2, p. 65; Derksen–Kemper, Theorem 3.9.4,
  pp. 115–116.

## Third revision (Waring over `Nat.Partition`, 2026-12-07)

- Owner decision: `waringIndex` and `card_waringIndex` retired. `waringCoeff μ =
  k (ℓ − 1)!/∏ mᵢ!` on `μ : Nat.Partition k` (`ℓ = μ.parts.card`, `mᵢ = μ.parts.count i`, product
  over `μ.parts.toFinset`); integrality is `prod_factorial_count_dvd`; the formulas are
  `psum_eq_sum_esymmPart` and `psum_eq_sum_hsymmPart`.
- Counts: 24 admitted (6, 3, 2, 6, 7), 17 headlines, 7 supporting, 3 proved API lemmas, 14 owned
  definitions, 4 local copies, 15 `#check` pins (`Nat.multinomial_spec` added).
- `check_waring_partition.py` (Lean semantics of `ℕ` subtraction and division): exact division
  `k ≤ 12`; quotient = `∑ᵢ i · multinomial(parts.erase i)`; both forms in 1–5 variables,
  `k = 1..6` (30 cases, 15 with `n < k`); coefficients for `k ≤ 4`; `k = 0` fails for `n ≥ 1`;
  sign control; Newton recursion `k ≤ 9`. The older `check_waring.py` in `notes/` tests the
  multiplicity-vector form.
- One-tactic probe (`rfl`, `simp`, `decide`, `omega`, `ring`, `exact?`, `aesop`, `norm_num`) of
  the three statements: none closes (`probe.lean`, `probe2.lean`).
- Owner decision: 4.4 stays a Lean-named target; *Scope* states the hypotheses of
  ModularCurvesPartII 0.2 and that the converse follows from it by localization.
- Scripts and outputs:
  `/ufs/braams/TauCetiRoadmap/scratch_poly/work/SymmetricPolynomialsAndBinaryForms/retire/`.
