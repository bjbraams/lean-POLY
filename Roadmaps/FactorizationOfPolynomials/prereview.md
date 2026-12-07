# Pre-review: FactorizationOfPolynomials

Pins: Mathlib `1b1ccf4`, Tau Ceti `2fd255d`. Roadmaps on main as fetched (`upstream/main`
aad422fad); open PRs from the GitHub API list (386); Tau Ceti main = local `origin/main`
(92cc74725f2). Scratch: `/ufs/braams/TauCetiRoadmap/scratch_poly/work/prereview/FactorizationOfPolynomials/`.

## Verdict

CHANGES NEEDED

## Summary

No false statement was found: all 61 Lean-named statements survive argument and brute force,
including the generalizations beyond the POLY library and all of Layer 7 (details under "What was
checked"). The changes needed are of form and ownership: `Suggested.lean` is not in the house
form; four admitted statements have proofs of one to seven lines (one is `Iff.rfl`); one owned
definition exists by content in the pinned Tau Ceti; one target is proved in greater generality on
Tau Ceti main. There are 4 findings (all P2), 12 small corrections, 4 format notes, 4 questions.

## Findings

### F01 (P2) `Suggested.lean` is not in the house form

Evidence, `Suggested.lean`:
- line 1 `module`; lines 2–22 `public import Mathlib.…` (individual modules); line 55
  `@[expose] public section`. The rule is: first line `import Mathlib`, then the Tau Ceti modules
  used, no `module` / `public import` / `@[expose] public section`.
- lines 23–26 import four Tau Ceti modules. No declaration uses any of them: the scratch copy
  `T.lean` (`import Mathlib` only, the four imports and the four Tau Ceti `#check` lines removed)
  compiles with no error. They are imports "only for a `#check`".
- line 677 `/-! ## Supplier declarations named in the README -/` is a section header with no
  declaration under it, followed by 33 `#check` lines (677–711). Among them core or basic types:
  `@Xor`, `@ZMod`, `@Squarefree`, `@EuclideanSpace`, `@AdjoinRoot`, `@Set.ncard`, `@Nat.nth`,
  `@Int.bmod`, `@Equiv.swap`, `@Function.update`.
- `body.md` line 34 ("imports individual Mathlib modules and the Tau Ceti modules …") follows the
  old form.

Smallest fix: `import Mathlib` as the first line and no other import; delete `module`, the
`public import` lines and `@[expose] public section`; replace the section header by a plain `--`
comment (the module docstring, lines 42–43, already announces the block); keep only the Mathlib
pins whose exact form a statement or route depends on (e.g. `Polynomial.resultant`,
`Polynomial.mahlerMeasure_le_sqrt_sum_sq_norm_coeff`,
`Polynomial.norm_coeff_le_choose_mul_mahlerMeasure_of_one_le_mahlerMeasure`,
`FiniteField.frobeniusAlgHom`, `InnerProductSpace.gramSchmidt`); name the four Tau Ceti
declarations in the docstring and the README supplier list only (but see F03, which adds one Tau
Ceti import that is used). Update `body.md` line 34.

### F02 (P2) Four admitted statements are not targets: `Iff.rfl` or a few lines

One-tactic and short-proof probe (`P1.lean`, `P3.lean`, `T.lean` in the scratch; `T.lean` compiles
with 57 `sorry` and no error):
- `mem_berlekampSubalgebra` (`Suggested.lean:171`): `Iff.rfl`.
- `coeff_balancedMod` (`:368`): `by_cases hi : i ∈ f.support` and
  `simp [balancedMod, finsetSum_coeff, coeff_X_pow, Finset.sum_ite_eq, hi]` in each branch
  (4 lines).
- `distinctDegreeRemainder_eq_one` (`:143`): `rw [distinctDegreeRemainder_eq_prod hm hsq,
  Multiset.filter_eq_nil.mpr (fun g hg => by have := hi g hg; omega)]; rfl` (a one-step corollary
  of the preceding target).
- `mem_factorLattice` (`:551`): `simp only [factorLattice, Submodule.mem_inf,
  Polynomial.mem_degreeLT, Submodule.restrictScalars_mem, Ideal.mem_span_pair]` and a
  `linear_combination` (7 lines).

Smallest fix: state these four with the proofs above (proved API), or remove the first. Counts in
`body.md` (lines 32, 34, 50) and in the README become 57 admitted theorems; do not call the proved
ones headlines.

### F03 (P2) `berlekampSubalgebra` duplicates a definition of the pinned Tau Ceti

`Suggested.lean:167`: `berlekampSubalgebra f := AlgHom.equalizer (FiniteField.frobeniusAlgHom K
(AdjoinRoot f)) (AlgHom.id K _)`. At the pin, `TauCeti/FieldTheory/Finite/Frobenius.lean:93`
defines `TauCeti.FiniteField.frobeniusFixedSubalgebra K A n := AlgHom.equalizer
((FiniteField.frobeniusAlgHom K A) ^ n) (AlgHom.id K A)` for every `K`-algebra `A`, with
`mem_frobeniusFixedSubalgebra : a ∈ … ↔ a ^ (Nat.card K) ^ n = a` (line 107) and
`frobeniusAlgHom_pow_apply` (line 82). The owned definition is the case `A = AdjoinRoot f`,
`n = 1`. The README does not mention it (no occurrence of `frobeniusFixed`).

Smallest fix: define `berlekampSubalgebra f` as
`TauCeti.FiniteField.frobeniusFixedSubalgebra K (AdjoinRoot f) 1` (then
`import TauCeti.FieldTheory.Finite.Frobenius` is an import that a declaration uses), or drop the
definition and state 2.2–2.4 for that subalgebra; list the module among the Tau Ceti suppliers in
the README and `body.md`; `mem_berlekampSubalgebra` then is `mem_frobeniusFixedSubalgebra` with
`pow_one` and `Nat.card_eq_fintype_card` (still proved API, F02).

### F04 (P2) `gramSchmidt_update_add_smul` is proved in greater generality on Tau Ceti main

`Suggested.lean:447`: `gramSchmidt ℝ (Function.update b i (b i + c • b j)) = gramSchmidt ℝ b` for
`j < i`. Tau Ceti main (not at the pin), `TauCeti/Analysis/InnerProductSpace/GramSchmidt/
Unitriangular.lean:68`: `gramSchmidt_eq_iff_sub_mem_span_Iio : gramSchmidt 𝕜 g = gramSchmidt 𝕜 f
↔ ∀ i, g i - f i ∈ span 𝕜 (f '' Set.Iio i)` for any index order and `RCLike` field, and line 87
`gramSchmidt_eq_of_isUpperUnitriangular`. The draft's statement is the instance where `g − f`
is `c • b j` at `i` and `0` elsewhere. By the owner's rule this is not a target.

Smallest fix: remove the Lean name and the `sorry`; keep the fact as a route step of 6.1 stated in
content terms; name the two declarations in `body.md` under "Related Tau Ceti work after the pin".
`exists_sizeReduced` stays (it has more content). Counts change accordingly (56 admitted after
F02).

## Small corrections

- C01. README line 648: "`Res(2, 3X) = 2` and `Res(X² + 1, X) = 1`, both equal to the bound". The
  second is not an equality: `Res² = 1`, bound `‖f‖²^{deg g} ‖g‖²^{deg f} = 2¹ · 1² = 2`. The
  first is (`4 = 4¹ · 9⁰`). State the second as a strict case, or replace it by an equality case
  such as `Res(X, 1) = 1` (bound `1`).
- C02. `Suggested.lean:600–605`: the docstring of `normLift` calls the outer variable `x` and
  that of `eval_map_normLift` says "inner variable"; in `K[X][X]` as defined (coefficients
  `(modByMonicHom …).map C`, powers `C (X ^ j)`) the outer variable is `y`, and line 607 evaluates
  the outer variable at `C (root P)`. Correct the two docstrings.
- C03. Superfluous hypotheses (each tested by brute force without the hypothesis; 0 failures, see
  the list below, or unused in the argument):
  `hf`, `hsq` in `exists_basis_separates` (`:225`);
  `hS : S ⊆ {g | g ∈ normalizedFactors f}` in `ncard_signs_mul_two_pow` (`:258`) and
  `ncard_trace_pattern_mul_two_pow` (`:287`): the set counted depends only on `S ∩` factors;
  `hlc`, `hdeg` in `exists_hensel_lift_int` (`:314–315`): the conclusion does not mention
  `gₖ.natDegree`; either drop them or add the conjunct `gₖ.natDegree = g.natDegree`, which is
  what they buy (`hensel.py`: existence holds in all 766 + 13116 + 23214 instances without them);
  `hlc` in `exists_C_pow_dvd_sub_mul_of_dvd` (`:350`; 4632 instances with `p ∣ lc f`, 0
  failures; von zur Gathen–Gerhard Corollary 15.15 has it, so keeping it with a remark is also
  defensible);
  `hc` in `norm_gramSchmidt_comp_swap_mul` (`:474`; holds for dependent families, 0 failures in
  6000);
  `hf` in `irreducible_gcd_of_squarefree_adjoinRootNorm` (`:666`): the norm of `0` is `0`, not
  squarefree, so `hN` implies it;
  `[Fact (Irreducible P)]` in `dvd_map_adjoinRootNorm` (`:634`; the divisibility is the
  Cayley–Hamilton argument, which needs only `P` monic) — check and drop or say why it stays.
- C04. One-step corollaries with Lean names: `two_pow_le_card_normalizedFactors_swinnertonDyer`
  (`:428`, from the degree bound `:420` and the degree `2^k`),
  `irreducible_iff_rank_berlekampMatrix_sub_one` (`:218`, from `:212`),
  `exists_gcd_sub_C_nontrivial` (`:199`, from `:193`). Keep at most as stated corollaries in the
  README without calling them headlines, or prove them from the admitted targets in
  `Suggested.lean`.
- C05. `prod_sub_C_eq_pow_card_sub` (`:162`) is the product formula `∏_a (X − a) = X^q − X`
  composed with `h`. That formula is the first target of the unfiled sibling on finite fields and
  exists on Tau Ceti main after the pin (`TauCeti/FieldTheory/Finite/ProdXSubC.lean:32`,
  `prod_X_sub_C_eq_X_pow_card_sub_X`); at the pin Mathlib has only
  `FiniteField.roots_X_pow_card_sub_X`. Say in 2.1 that it is the composition of the product
  formula (README "Needs" line of 2.1 leaves the "factorization of `X^q − X`" unnamed) and add the
  post-pin name to `body.md`.
- C06. README lines 847–849 "The open roadmap HKZAndSlideReducedBases 2.1": "open" is a status
  word and the roadmap is not on main. Describe by content ("the existence of
  Hermite–Korkine–Zolotarev reduced bases is not a target here") and keep the name for `body.md`.
- C07. README lines 419–420, 843–844, 913: 1.26 of ComputationalNumberTheory is called "the monic
  case of 4.2 and 4.3; not on the route". 1.26 is stated over `ZMod (p ^ k)` with `∃!`; 4.2 is
  stated over `ℤ` with congruences. Say in one sentence how the two forms correspond (reduce
  modulo `p^k`; multiply by the inverse of `lc(f)`), since a reader will ask why 1.26 is not used
  (see Q1).
- C08. Locators: README line 569 cites Lemma 16.15, p. 483 for the decrease of the potential; the
  factor `3/4` is Lemma 16.16(ii) (same page), 16.15 is the invariance under size reduction.
  Line 563 cites Lemma 16.13, p. 481 for the formula `c*_k + μ_{kj} c*_j`; the lemma states
  inequalities, the formula is in its proof. Line 725 cites Winkler (5.4.1), p. 141 for the
  definition of the norm; (5.4.1) is the multiplicativity, the definition precedes it on the same
  page.
- C09. "Needs" lines: 8.1 lists `AdjoinRoot.norm_mk_eq_resultant` (README 721, 903), but the
  route of 8.1 does not use it, while 8.2 does and lists only 8.1; 7.3 lists 6.3 although both
  theorems assume a reduced basis and do not need existence.
- C10. Checks that do not determine their instance: README line 589 "The lattice of `X³ − 1` in
  7.2: potential about `1.8 · 10²⁷`, reduced after `6` exchanges" — 7.2 names no such lattice,
  and the values depend on the basis order and the algorithm (reproduced only for the order
  `(u, Xu, m)`: 1.828e27, 6 exchanges; other orders give 1.9e20 / 6 and 1.7e19 / 5). Line 708
  "the first reduced vector is `X`" depends on the reduced basis chosen. Name `u`, `m`, `j`, the
  basis and its order, or state a basis-independent fact.
- C11. 5.1 routes the divisor bound through two Mathlib Mahler-measure lemmas. The pinned Tau Ceti
  has `Polynomial.prod_supNorm_le_two_pow_mul_supNorm_prod`
  (`TauCeti/Analysis/Polynomial/SupNorm/Factor.lean`, Gelfond's bound for factors), which is a
  supplier at the pin for the same step; name it as an alternative or say why not.
- C12. `body.md` "Related Tau Ceti work after the pin" should also name:
  `one_le_det_of_map_eq_gram` (`TauCeti/Analysis/InnerProductSpace/Gram/Integral.lean:33`, the
  integrality step of `one_le_lllPotential`), the two declarations of F04, the product formula of
  C05, and `Ideal.existsUnique_monic_mul_eq` (`TauCeti/RingTheory/Henselian/Factorization.lean:63`,
  unique lifting of coprime monic factorizations over a Henselian pair; not applicable to `ℤ`, a
  neighbour of 4.2). The three names already listed there were verified: absent at `2fd255d`,
  present on main.

## Format notes

- N01. `body.md` line 32 and line 50 call all 61 theorems "headline theorems"; after F02/F04 give
  the counts as admitted targets / proved API / owned definitions / local copies.
- N02. `body.md` line 51 claims checks at `q = 7, 8, 9`. My reruns covered `q = 2, 3, 4, 5`; keep
  the claim only if the README Checks (not the unfiled notes) carry such instances.
- N03. `body.md` line 28: the phrase "it is named in *Scope* in prose" must follow C06.
- N04. Lines ≤ 100 in README and `Suggested.lean`; `metadata.toml` has only `topic = "math.NT"`;
  no code span broken across lines; every Lean-like code span of the README occurs in
  `Suggested.lean`; no reference to `notes`. After F01 re-check the last point for the names whose
  `#check` is removed (they must then be prose, not code spans, or stay pinned).

## Questions

- Q1. 4.2–4.3 versus ComputationalNumberTheory 1.26 (main): 1.26 is the monic case over
  `ZMod (p^k)` with `∃!`, and its prose covers finite pairwise coprime monic factorizations. The
  draft's 4.2 (leading coefficient prime to `p`, `g` not monic) follows from 1.26 after
  multiplying by the inverse of `lc(f)` modulo `p^k`; 4.3 likewise. Should 4.2–4.3 be stated as
  consequences of 1.26 (route through the owner), or kept with their own route through 4.1 as now?
  Only 4.1 (cofactors, any commutative ring) and 4.4 have no counterpart there.
- Q2. 6.3 `exists_isLLLReduced` versus HKZAndSlideReducedBases 2.1 (open PR #3381, head 0ffc2589):
  2.1 gives an HKZ-reduced basis of the same lattice for every linearly independent family, and
  an HKZ-reduced basis is LLL-reduced (size-reduced by definition; the minimality of `b*_i` at
  `v = b_{i+1}` gives `‖b*_i‖² ≤ ‖b*_{i+1}‖² + μ²‖b*_i‖²`, the Lovász condition with constant
  `1`). So 6.3 is a two-step corollary of that target. Keep 6.3 as a target because the potential
  argument is the content (then say so in 6.3 and list no dependency), or demote it to a remark
  with `depends on: #3381`?
- Q3. Squarefree decomposition over `𝔽_q` when the degree is at least `p` (inseparable factors)
  is assumed away in Layers 1–3 and owned by no roadmap on main, no open PR found, and not by the
  sibling on remainder sequences in a form that covers `p`-th powers. Is that intended?
- Q4. `~/lean-POLY/ROADMAP_PLANS.md` says this roadmap consumes the two unfiled siblings; no route
  in the draft rests on them (the README and `body.md` say so). With C05 the product formula would
  become a consumed sibling result: then the filing order matters.

## Source issues

All locators were read on the cited printed pages (offsets: von zur Gathen–Gerhard PDF = printed
+ 14; Lidl–Niederreiter PDF 162 = p. 148; Winkler PDF 150–151 = pp. 141–142; Pohst–Zassenhaus
PDF 359 = p. 346; Mignotte–Ştefănescu PDF 276 = p. 267). All were found; none unverified.
Differences between source and draft:
- Corollary 15.15, p. 449 is 4.4 as stated (`u` monic nonconstant, not necessarily irreducible,
  `p ∤ lc f`).
- Theorem 15.14, p. 448 (uniqueness) assumes more than `hensel_lift_int_unique` (leading
  coefficients non-zero-divisors, equal leading coefficients and degrees for both pairs); the
  weaker hypotheses were tested (704 classes, `p = 2`, `k = 2`) and argued. Say "after" rather
  than cite it as the statement.
- Lemma 16.20, p. 487 requires both degrees positive; the draft has "not both constant" (tested:
  2396 instances, 72 with a constant prime `g`).
- Definition 16.8 (reduced basis) is weaker than the copied `IsLLLReduced`; the README says so.
- C08 lists three locators whose number points at a neighbouring item on the cited page.
- Lenstra–Lenstra–Lovász 1982 and the other original papers are cited without locators
  (attribution only); the thesis PDF has no text layer.

## What was checked

- Compilation at the pins of the draft as is (61 `sorry` warnings, no error) and of a house-form
  copy without Tau Ceti imports (`T.lean`, no error).
- `set_option pp.numericTypes true` listing of all 74 declarations: numeric types and binders as
  intended; no big operator absorbing a trailing `+ - *`.
- One-tactic probe `first | rfl | simp | omega | ring | decide | simp [defs]` on all 61 `sorry`:
  only `mem_berlekampSubalgebra` closes; targeted short proofs for three more (F02). An `exact?`
  probe on all 61 was started and stopped after 12 minutes and 15 GB without output: NOT
  completed.
- Layers 1–3, exhaustive over all nonzero `f` (monic or not, squarefree or not) for `q = 2`
  (deg ≤ 6), `3` (≤ 4), `4`, `5` (≤ 3) (`ffcheck.py`): gcd formulas for every `i` including `0`;
  root count; distinct-degree remainders, factors and their product; the membership criterion of
  the Berlekamp subalgebra for arbitrary `f` (65104 instances at `q = 5`); dimension = number of
  distinct irreducible factors; rank + number of distinct factors = degree for all monic `f`;
  Berlekamp's identity for non-squarefree monic `f`; coprime-residue count with mixed degrees;
  equidistribution and proper-splitting counts for `r = 0, 1, …` (POLY has `2 ≤ r`); the
  characteristic-2 trace dichotomy and pattern counts for `q = 2, 4`. No failure.
- Layer 4 (`hensel.py`, `p = 2, 3`, `k = 2, 3`): existence, uniqueness, the multifactor lift
  (1466 / 4516 / 10428 instances, including a constant factor `1`), transfer of divisibility
  (1224, 13696, 1224, 736 instances; fails without squarefreeness modulo `p`, as it should).
- Layers 6–7 (`lattice.py`, exact arithmetic): invariance under `b_i += c b_j`, the exchange
  formulas, the product of the two norms, the decrease by `3/4` (2171), `1 ≤ D` (4109), the upper
  bound, on 6000 random families including dependent and zero vectors; the resultant bound on
  15625 pairs including `0` and constants (`Res(0,0) = 1`, `Res(0,3) = 1`, `Res(0,X) = 0` in
  Mathlib's convention; 1321 equalities); the common-factor lemma (9656 instances, `m ∈ −7..7`);
  the short-multiple lemma (2396); membership and span of the factor lattice (417069 checks,
  `m ∈ −4..4` including `0`, `deg u ≤ 2`); 7.3 exhaustively over all LLL-reduced bases for
  `j = 2` (5520 instances) and through exact LLL for larger `j` (568 / 400). No failure.
- Layer 8: compared with the proved POLY statements (identical except 8.3); the separable form of
  8.3 by argument (roots `γ + sβ`; equal `β` separated by separability of `f`, distinct `β`
  collide for at most one `s` per pair). NOT checked numerically by me:
  `map_adjoinRootNorm_eq_prod` with repeated roots of `P`, and 8.3 in positive characteristic.
- POLY library at `ee86ee8` and `COVERAGE.md` §10: the README's "Prior formalization" claims
  agree with the declarations (which statements are identical, which are generalized, that
  Layer 7 and the potential are absent).
- Owners on main: GeometryOfNumbersAndQuadraticArithmetic 5.1.1–5.1.2 (copies verbatim), 5.1.4
  (exists, cited content); ComputationalNumberTheory 0.15, 1.22–1.28, 1.26a;
  ClassicalArithmeticCompletion 3.15 (Mignotte's 1988 inequality for irreducible factors, as the
  draft says); EffectiveDiophantineMethods 1.2. Keyword search of the 933 roadmaps on main and the
  386 open PR titles for Berlekamp, distinct/equal-degree, Swinnerton-Dyer, Trager, LLL
  termination, factor lattice: no other owner. PR #3381 README read (Q2).
- Content search of the pinned Tau Ceti and of Tau Ceti main for the 11 owned definitions and the
  Gram–Schmidt, Hensel, resultant-bound and product-formula targets (F03, F04, C05, C12).
- The two unfiled siblings are described by content only in README and `body.md`; no overlap of
  targets found other than C05.
- README Checks recomputed; all correct except C01 and the under-determined ones in C10.

## Response to pre-review

Scripts and outputs of this round: `notes/fix-nfix.py` (Layer 8), `notes/fix-ffix.py` (Layers
2–3), `notes/fix-hfix.py` (Layer 4), `notes/fix-lfix.py` (Layers 6–7), each with its `.out`, run
with `python3 -I`. `Suggested.lean` compiles at the pins with 52 `declaration uses sorry` and no
other warning or error.

- **F01.** Fixed. `import Mathlib` and `import TauCeti.FieldTheory.Finite.Frobenius` (used, F03);
  no `module`, `public import`, `@[expose] public section`. The four Tau Ceti modules that no
  declaration uses are not imported; their declarations are named in the module docstring and in
  the README. The closing block is ten `#check` lines under a `--` comment, announced in the
  docstring; no core type; README spans for core types now occur in declarations or are prose.
- **F02.** Fixed. `distinctDegreeRemainder_eq_one`, `coeff_balancedMod`, `mem_factorLattice` are
  proved with the proofs of the pre-review; `mem_berlekampSubalgebra` is removed (it is Tau Ceti's
  `mem_frobeniusFixedSubalgebra`). In addition `prod_sub_C_eq_pow_card_sub` is proved (11 lines,
  from Mathlib's `FiniteField.roots_X_pow_card_sub_X`).
- **F03.** Fixed. Verified at `2fd255d` (`TauCeti/FieldTheory/Finite/Frobenius.lean:93`, `:107`).
  The owned definition is removed; 2.2–2.4 are stated for
  `TauCeti.FiniteField.frobeniusFixedSubalgebra K (AdjoinRoot f) 1`
  (`mk_mem_frobeniusFixedSubalgebra_iff`, `finrank_frobeniusFixedSubalgebra_adjoinRoot`,
  `exists_basis_separates`).
- **F04.** Fixed. Verified on Tau Ceti main (`gramSchmidt_eq_iff_sub_mem_span_Iio`, absent at the
  pin). The Lean name is removed; the invariance is a prose step of 6.1 with a route; `body.md`
  names the two declarations.
- **C01.** Fixed. Recomputed in Mathlib's Sylvester convention: `Res(2, 3X)² = 4 = 4`,
  `Res(X, 1)² = 1 = 1`, `Res(X² + 1, X)² = 1 < 2`.
- **C02.** Fixed (outer variable `y`).
- **C03.** Fixed, each derived and tested: `hf`, `hsq` of `exists_basis_separates` dropped (739
  polynomials with at least two distinct factors, `q = 2, 3, 4, 5`, 438 not monic, 218 not
  squarefree); `hS` dropped twice; `hlc` and `hdeg` of `exists_hensel_lift_int` dropped (8200
  instances, `p = 2, 3`, `k = 2, 3, 4`, 4380 with `p ∣ lc(f)` or `f = 0`); the route of 4.2 is
  now the linear step, since 4.1 needs both hypotheses, and 4.1 gives the form with cofactors;
  `hlc` of `exists_C_pow_dvd_sub_mul_of_dvd` dropped (26520 instances, 12416 with `p ∣ lc(f)`);
  `hc` of `norm_gramSchmidt_comp_swap_mul` dropped (11952 exchanges, 8360 in dependent families);
  `hf` of `irreducible_gcd_of_squarefree_adjoinRootNorm` dropped; `[Fact (Irreducible P)]` of
  `dvd_map_adjoinRootNorm` dropped (the norm of a finite free algebra, any monic `P`; 420
  polynomials over five non-reduced or split quotients). `hlc` of the multifactor lift stays
  (control `f = 2X + 2`, added as a Check).
- **C04.** Fixed. The three one-step corollaries are prose corollaries without Lean names.
- **C05.** Fixed otherwise than proposed: the statement is proved at the pin, so nothing is
  consumed from the sibling; the post-pin name is in `body.md`. (The sibling's first target is the
  product over the monic irreducible polynomials, not `∏_a (X − a)`.)
- **C06.** Fixed: the word "open" is removed. The name stays in prose without a link, as the
  drafting brief prescribes for open PRs.
- **C07.** Fixed (correspondence stated in the Dependencies of Layer 4 and in the contract).
- **C08.** Fixed after re-reading the three pages: Lemma 16.13(i), p. 481, and its proof, p. 482;
  Lemma 16.15 and Lemma 16.16(ii), p. 483 (16.15 is `d_k = ∏ ‖g*_l‖²`, not the invariance under
  size reduction as the pre-review says); Winkler: definition on p. 141 before (5.4.1).
- **C09.** Fixed: the route of 8.1 now uses `AdjoinRoot.norm_mk_eq_resultant` for
  multiplicativity, 8.2 lists it; 7.3 no longer lists 6.3.
- **C10.** Fixed: the 6.2 Check is replaced by two determined instances; the 7.3 Checks name the
  basis (`(u, X u, 7⁶)`; `(X, X², 2)` is LLL-reduced).
- **C11.** Fixed: named as an alternative supplier in 5.1 and in the contracts.
- **C12.** Fixed; also `TauCeti.norm_gramSchmidt_le_norm`. All names checked on main and absent
  at the pin.
- **N01–N04.** Fixed: counts are 52 admitted targets (13 headlines named in the docstring), 4
  proved API, 10 owned definitions, 2 local copies; `q = 2, 3, 4, 5`; span and line checks rerun.
- **Not checked numerically by the pre-review.** `map_adjoinRootNorm_eq_prod`: 3297 polynomials
  over 14 moduli, with repeated roots (`y²`, `(y+1)²`, `y³`, `(y²+y+1)²` over `𝔽_4`) and with
  the inseparable `y² − t` over `𝔽_2(t)`, `y³ − t` over `𝔽_3(t)`: no failure. 8.3 in
  characteristic `p`: for nine separable pairs over `𝔽_p(t)`, `p = 2, 3, 5`, the discriminant of
  the norm of `f(x − sα)` is a nonzero polynomial in `s`; over `𝔽_3, 𝔽_5, 𝔽_7` the bad `s` are
  exactly its roots. With inseparable `P` or `f` the discriminant vanishes identically; the
  statement keeps both separability hypotheses.
- **One-tactic probe.** `rfl`, `simp`, `decide`, `omega`, `ring`, `tauto` on the 52 admitted
  statements: none closes (`tauto` runs out of heartbeats on two). `exact?` in 13 batches of
  four under `timeout 120` (about 40 s and 11.5 GB each): 35 fail, 17 run out of heartbeats, no
  proof found.
- **Q1–Q4.** Not decided; the draft is unchanged on them. Note for Q1: 4.2 now also covers
  `p ∣ lc(f)`, which 1.26 does not give.

## Verification of statement changes

Independent check, after the response above, of every Lean-named admitted statement against the
sorry-free library `~/lean-POLY/POLY/` at `ee86ee8`. Files:
`/ufs/braams/TauCetiRoadmap/scratch_poly/work/FactorizationOfPolynomials/verify/`.

**Method.** `V0.lean` is `Suggested.lean` as it stood before this section (52 admitted
statements; copy in `Suggested.before.lean`) with `import POLY.FactorizationAlgorithms` added and
the Tau Ceti import replaced by a verbatim copy of the pinned `frobeniusFixedSubalgebra` and its
membership lemma (that module is not compiled in the POLY build). `patch.py` replaces the
`sorry` of a statement by the proof in `proofs/<name>.lean` and touches nothing else, so every
statement is text-identical to the roadmap's; owned definitions are the roadmap's own and are
identified with POLY's inside the proofs (`rfl` or induction). `V.lean` is the result; it is
checked with `lake env lean -DautoImplicit=false -DrelaxedAutoImplicit=false` in `~/lean-POLY`
(POLY pins, newer than the roadmap pins): no error, 35 statements proved, 17 `sorry` left
(`V.log`). `extras.lean` adds four checks that are not roadmap statements. Computations:
`check_ff.py`, `check_int.py` (`python3 -I`), outputs in `check_ff.out`, `check_int.out`.

**Result.** 52 statements examined. 22 are identical to a POLY declaration. 30 differ from POLY
or have no POLY counterpart; of these 13 are proved in Lean and 17 are justified by a written
route and computation. None is NOT JUSTIFIED; no hypothesis was restored.

### Identical to POLY (22, each closed by `exact` of the POLY declaration)

`gcd_eq_prod_filter_normalizedFactors`, `card_roots_toFinset_eq_natDegree_gcd`,
`distinctDegreeRemainder_eq_prod`, `distinctDegreeFactor_eq_prod`, `prod_gcd_sub_C_eq`,
`exists_hensel_step`, `hensel_lift_int_unique`, `balancedMod_eq_of_dvd_sub`,
`map_swinnertonDyer_real`, `swinnertonDyer_monic`, `natDegree_swinnertonDyer`,
`irreducible_map_swinnertonDyer_rat`, `natDegree_le_two_of_mem_normalizedFactors_swinnertonDyer`,
`exists_sizeReduced`, `gramSchmidt_comp_swap_of_ne`, `gramSchmidt_comp_swap_left`,
`eval_map_normLift`, `map_adjoinRootNorm_eq_prod`, `adjoinRootNorm_mul`, `adjoinRootNorm_map`,
`exists_irreducible_associated_adjoinRootNorm_pow` (POLY:
`exists_irreducible_dvd_map_associated_adjoinRootNorm_pow`),
`associated_prod_gcd_of_squarefree_adjoinRootNorm` (decidability instances differ; `convert`).

### Different from POLY, proved in Lean (13)

- `exists_hensel_lift_int` (4.2). Difference: `hlc : ¬ p ∣ lc f` and
  `hdeg : natDegree f = natDegree g + natDegree h` dropped. It does NOT follow from the POLY
  theorem used as a black box: if `p ∣ lc f`, every `f' ≡ f` modulo `p ^ k` violates `hlc`.
  PROVED directly (53 lines): Bézout cofactors lifted from `ZMod p`, then induction on `k ≥ 1`
  with `b = (s e) %ₘ hₖ`, `q = (s e) /ₘ hₖ`, `a = e t + q g`, new pair `gₖ + p^k a`,
  `hₖ + p^k b`; the congruence is one `linear_combination`. Only POLY's
  `C_dvd_of_map_eq_zero` is used. The statement is true as it stands, `p ∣ lc f` and `f = 0`
  included.
- `exists_C_pow_dvd_sub_mul_of_dvd` (4.4). No POLY counterpart; `hlc` dropped relative to the
  source. PROVED directly (50 lines): with `f = g q`, `u` and `q` are coprime modulo `p`, so
  `t q ≡ 1` modulo `(u, p)`; then `g (1 + p r) ∈ (u, p^l)` and the geometric sum removes
  `p r`. The proof does not use `hu : u.Monic`: that hypothesis is superfluous (kept; the source
  has it, and the route of the README through 4.2 uses it).
- `mk_mem_frobeniusFixedSubalgebra_iff` (2.2). Difference: POLY has `Squarefree f` and
  `∀ g ∈ normalizedFactors f`; the roadmap has no hypothesis and all prime powers `g ^ e ∣ f`.
  PROVED directly (56 lines), `f = 0` included (take `g = X`, `e = natDegree h + 1`).
- `ncard_proper_mul_two_pow` (3.2). Difference: `hr : 2 ≤ r` dropped; `Set.ncard` instead of a
  finset; right side `(q^d − 1)^r` instead of the number of coprime residues. PROVED from POLY's
  `card_residues_filter_proper_mul_two_pow` for `2 ≤ r`, directly for `r ≤ 1` (both sides `0`,
  by POLY's `gcd_eq_one_iff`, `gcd_eq_self_iff`), with the roadmap's admitted
  `ncard_degree_lt_isCoprime` for the right side.
- `ncard_signs_mul_two_pow` (3.2). Difference: `S` a set (POLY: any finset, no inclusion
  hypothesis, so `hS` was never in POLY); `Set.ncard`; right side as above. PROVED from POLY's
  `card_residues_filter_signs_mul_two_pow` at `S ∩` factors and the admitted
  `ncard_degree_lt_isCoprime`.
- `xor_dvd_pow_sub_one_dvd_pow_add_one` (3.1). Difference: POLY has `∨` for the factors of a
  given `f`; the roadmap has `Xor` for any irreducible `g ∤ a`. PROVED from POLY's
  `dvd_pow_card_pow_natDegree_sub_one_sub_one` (`2` is a unit for odd `q`).
- `exists_finset_associated_primPart_balancedMod` (5.2). Difference: `Squarefree f` and
  `Irreducible g` dropped. PROVED: POLY's proof verbatim; both hypotheses are unused there.
- `dvd_map_adjoinRootNorm` (8.2). Difference: `[Fact (Irreducible P)]` dropped. PROVED: POLY's
  proof uses the instance only for `natDegree P ≠ 0`; for `P = 1` the quotient is the zero ring.
- `irreducible_gcd_of_squarefree_adjoinRootNorm` (8.4). Difference: `hf : f ≠ 0` dropped.
  PROVED from POLY: the norm of `0` is `0 ^ natDegree P = 0`, not squarefree.
- `exists_isLLLReduced` (6.3). Difference of form only (linear independence inside the copied
  `IsLLLReduced`; Lovász condition as `(3/4 − μ²) ‖b*ⱼ‖² ≤ ‖b*ᵢ‖²`). PROVED from POLY.
- `gcd_X_pow_card_pow_sub_X_eq_prod` (1.1) and `prod_distinctDegreeFactor` (1.2). No POLY
  counterpart. PROVED from the identical statements above and Mathlib (`i = 0` included).
- `lllPotential_le` (6.2). No POLY counterpart. PROVED in three lines from POLY's
  `norm_gramSchmidt_le` at `y = 0`, which is `‖b*ᵢ‖ ≤ ‖bᵢ‖`. See "Demotion" below.

### Different from POLY, justified by route and computation (17)

No Lean reduction within the budget of about 40 lines. Each route is a complete argument.
- `finrank_frobeniusFixedSubalgebra_adjoinRoot`, `rank_berlekampMatrix_sub_one_add_card`,
  `exists_basis_separates` (2.2–2.4). Differences: `f ≠ 0` (resp. monic, resp. arbitrary)
  instead of monic squarefree; `toFinset.card`; the pinned `frobeniusFixedSubalgebra`. Lean
  (`extras.lean`): the pinned subalgebra equals POLY's `berlekampSubalgebra`, and for monic
  squarefree `f` the three roadmap statements follow from POLY. Route for general `f`: by the
  proved 2.2 criterion the fixed elements are the `h` constant modulo each maximal prime power
  `gᵢ^(eᵢ)`; the Chinese remainder theorem for the pairwise coprime `gᵢ^(eᵢ)` gives a `K`-linear
  bijection with `K^r`, `r` the number of distinct `gᵢ`; 2.3 is rank–nullity; for 2.4 the
  elements with equal constants at `g₁`, `g₂` form a proper subspace, which contains no basis
  (`f = 0`: no factors; unit `f`: zero ring). Computation: every monic `f` of degree `≤ 6, 4, 3,
  3` for `q = 2, 3, 4, 5` (rank of `Q − I` plus distinct factors = degree; 489 polynomials, 151
  not squarefree); all fixed elements enumerated for degree `≤ 4`, constants read off, the
  subspace of equal constants has index `q` for 566 ordered pairs of factors. Non-monic `c f`:
  same ideal, same normalized factors.
- `ncard_degree_lt_isCoprime` (3.2). No counterpart. Route: Chinese remainder theorem, units of
  the fields `K[X]/(g)`; `f = 1`: the set is `{0}`. Computation: 290 monic squarefree `f`.
- `xor_dvd_sum_pow_two_pow`, `ncard_trace_pattern_mul_two_pow` (3.3). No counterpart. Route:
  `T² + T = a^(2^m) + a ≡ 0` modulo `g`, so `T ∈ {0, 1}` in `K[X]/(g)`; the trace is additive
  and onto `𝔽₂`, so each fibre has `2^(m−1)` elements. Computation: 2080 pairs `(g, a)` with
  `a` not reduced; 70 pairs `(f, S)`, `r = 0` included (`q = 2, 4`).
- `exists_hensel_lift_int_prod` (4.3). No counterpart. Route: `hlc` and `hfac` give
  `deg f = ∑ deg uᵢ`; split off one monic factor at a time by the proved 4.2; the last cofactor
  is constant modulo `p^k` because its product with a monic polynomial of degree `deg f` is
  `f`. Computation: witnesses constructed and verified in 20688 instances (`p = 2, 3, 5`,
  `k = 0..3`, empty family, factors `1`); control `f = 2X + 2`, `p = 2` shows `hlc` is needed.
- `norm_gramSchmidt_comp_swap_mul` (6.2). No counterpart; `hc` (independence) dropped. Route:
  with `A = ‖c*ⱼ‖²`, `B = ‖c*ₖ‖²`, the new squared norms are `A' = B + μ² A` and `A B / A'` if
  `A' ≠ 0`, and `0`, `A` if `A' = 0` (then `B = 0`); Mathlib's `gramSchmidt` projects on the
  span of each earlier vector, so zero vectors are harmless. Computation, exact rationals:
  61225 exchanges, 26617 in dependent families.
- `lllPotential_comp_swap_lt`, `one_le_lllPotential` (6.2). No counterpart. Routes as in the
  README (the factor is `A'/A < 3/4`; the potential is the product of the Gram determinants of
  the proper initial segments, positive integers). Computation: decrease in 12359 exchanges,
  lower bound for 16882 independent integer families, `n = 0..4`.
- `resultant_sq_le`, `not_isCoprime_map_of_dvd_mod`, `dvd_of_dvd_mod_of_lt` (7.1). No
  counterpart. Routes as in the README; the pinned Mathlib has both suppliers of the second
  (`Polynomial.resultant_ne_zero`, `Polynomial.exists_mul_add_mul_eq_C_resultant`). Computation
  in Mathlib's Sylvester convention: 18625 pairs (zero, constants); 13312 instances of the
  second (`m = −7..7`) and 4100 of the third (`m = −9..9`; 264 with `g` a constant prime).
- `factorLattice_eq_span` (7.2). No counterpart. Route: divide by the monic `u`; the remainder
  lies in `(u, m)` and has degree `< deg u`, so it is `≡ 0` modulo `m`. Computation: the witness
  `w` searched directly, 16335 quadruples, `m = −4..4`.
- `dvd_of_isLLLReduced_factorLattice`, `associated_of_isLLLReduced_factorLattice` (7.3). No
  counterpart. Route: 5.1.4 of the owner gives `‖b₀‖² ≤ 2^(j−1) ‖g‖²`; with `deg b₀ ≤ j − 1`
  and `‖g‖ ≥ 1` the hypothesis of the short-multiple lemma follows; then `b₀ = c g`, and
  `c = ± 1` because `g` is an integer combination of the basis. `m = 0` and constant `g` make
  the hypotheses contradictory. Computation: all 456 reduced bases for `j = 2`, `u = X + c`,
  `2 ≤ |m| ≤ 12` (complete: `‖b₁‖² ≤ 3m²/2`).
- `finite_setOf_not_squarefree_adjoinRootNorm_comp` (8.3). Difference: `P.Separable` and
  `f.Separable` instead of `[CharZero K]` and `Squarefree f`. Lean (`extras.lean`): in
  characteristic `0` it follows from POLY. Route in general: over a splitting field the norm of
  `f(x − s α)` is `∏ᵢ f^{σᵢ}(x − s βᵢ)` (POLY proves this product formula for every monic `P`),
  with roots `γ + s βᵢ`; two of them coincide only for `i ≠ i'` and
  `s = (γ' − γ)/(βᵢ − βᵢ')`, at most `(deg f)² C(deg P, 2)` values. Computation over `𝔽_p`,
  `p = 3, 5, 7, 11`, `P` quadratic: 1445 separable `f`, never more than `(deg f)²` bad shifts;
  every shift is bad for the 40 inseparable `f`. Infinite fields of characteristic `p` were not
  recomputed here.

### Demotion of the upper bound for the potential

Tau Ceti main (`origin/main` 92cc74725f2, not at the pin `2fd255d`) has
`TauCeti.norm_gramSchmidt_le_norm : ‖gramSchmidt 𝕜 f i‖ ≤ ‖f i‖`
(`TauCeti/Analysis/InnerProductSpace/GramSchmidt/Ortho.lean:163`). `lllPotential_le` is
`gcongr` followed by that lemma (checked in `V.lean` with POLY's equivalent). It is demoted: the
Lean name and the `sorry` are removed; 6.2 states the upper bound as a prose step with its
route; *Scope* says in content terms that the inequality `‖b*ᵢ‖ ≤ ‖bᵢ‖` is not a target;
`body.md` names the declaration and its path.

### Consumption from the two unfiled siblings

Nothing. No route rests on a target of PolynomialRemainderSequencesAndResultants or of
PolynomialsOverFiniteFields. Checked against their READMEs: 2.1 uses `∏_c (h − c) = h^q − h`,
proved in `Suggested.lean` from Mathlib (the sibling's product formula is the one over the monic
irreducible polynomials); 1.1 uses Mathlib's divisibility criterion; every statement of Layers
1–3 assumes a squarefree input, so squarefree decomposition is not used; 4.1–4.2 take Bézout
cofactors from coprimality modulo `p` with no degree bound, so the cofactor degrees of the
extended Euclidean algorithm are not used; 7.1 and 8.1 use resultant lemmas of the pinned
Mathlib and Tau Ceti. The sentence in `~/lean-POLY/ROADMAP_PLANS.md` that this roadmap uses the
two siblings, and the sibling's "Downstream consumers" bullet on factorization algorithms,
describe intended uses that no route of this draft makes.

### Counts and compilation

51 Lean-named admitted targets, 4 proved API statements, 10 owned definitions, 2 local copies.
`Suggested.lean` compiles at the roadmap pins with 51 `declaration uses sorry` and no other
warning or error (`verify/compile-final.log`); no line exceeds 100 characters; every Lean-like
code span of the README occurs in `Suggested.lean`.

## Third revision

Owner decisions on Q1–Q4, applied on 2026-12-07.

### Q1: Hensel lifting keeps its own route

4.2 and 4.3 keep their route through 4.1 and division by monic polynomials.
ComputationalNumberTheory 1.26 on main is named as the monic special case, in its actual form
(for `k ≥ 1`, monic `f ∈ ℤ[X]` and coprime monic factors modulo `p`: exactly one pair of monic
polynomials over `ZMod (p ^ k)`; and lifts of a finite pairwise coprime monic factorization),
in 4.2, 4.3, the Dependencies line of Layer 4 and Scope. 4.2 says in one sentence what it adds:
`f` and `g` not monic, including `p ∣ lc(f)`, and the Bézout cofactors where 4.1 applies. The
bullet for 1.26 under "From roadmaps" in the supplier contracts is removed; no *Needs:* line and
no line of `body.md` lists 1.26 as a supplier.

### Q2: 6.3 stays a Lean-named target

The bullet of `exists_isLLLReduced` says that its content is the termination of the reduction
by the potential argument. `body.md` names HKZAndSlideReducedBases 2.1 as a neighbour, with the
sentence that an HKZ-reduced basis is LLL-reduced, so that its 2.1 gives existence by another
route; there is no depends-on line. The README names that roadmap once, in Scope, in prose with
its section number, as before.

### Q3: the squarefree part over a perfect field (new 1.0)

Ownership, searched by content.
- Mathlib at the pin: `Polynomial.expand_contract` (`f′ = 0` ⇒ `f = (contract p f)(X^p)`),
  `polynomial_expand_eq` (`f(X^p)` is a `p`-th power over a perfect ring),
  `PerfectField.separable_of_irreducible`, `PerfectField.separable_iff_squarefree`
  (Corollary 14.25 of von zur Gathen–Gerhard). Consumed, with `#check` pins. On `gcd f f′`
  Mathlib has statements about roots only.
- Tau Ceti `2fd255d`: `Polynomial.roots_gcd_derivative_add_dedup` and root counts through
  `natDegree (gcd p p′)`, in characteristic `0`. Not the statement.
- Roadmaps on main: none states squarefree decomposition or the squarefree part of a
  polynomial.
- The unfiled sibling on remainder sequences owns the factors `gᵢ`, the decomposition
  `f = lc(f) ∏ gᵢ^i` with uniqueness in every field, and `gcd(f, f′)`, `f / gcd(f, f′)` and
  Yun's algorithm for characteristic `0` or degree below the characteristic. 1.0 does not use
  its definition; Scope describes it by content.

Proved in `Suggested.lean` (API, not targets), each a composition of two Mathlib lemmas:
- `Polynomial.map_frobeniusEquiv_symm_contract_pow`: commutative ring without zero divisors,
  `[Fact p.Prime]`, `[CharP R p]`, `[PerfectRing R p]`; `f′ = 0` implies
  `(map (frobeniusEquiv R p).symm (contract p f)) ^ p = f`.
- `Polynomial.derivative_eq_zero_iff_exists_pow_eq`: same setting, `f′ = 0 ↔ ∃ h, h ^ p = f`.

Targets (field `K`, `[PerfectField K]`, `[CharP K p]`, `p = 0` allowed):
- `Polynomial.div_gcd_derivative_eq_C_mul_prod`: for every `f`, `f / gcd f f′` is `C lc(f)`
  times the product of the `g` in `(normalizedFactors f).toFinset` with
  `¬ p ∣ (normalizedFactors f).count g`.
- `Polynomial.gcd_derivative_div_gcd_pow_eq_prod`: for `f ≠ 0`, with `u = gcd f f′` and
  `v = f / u`, `u / gcd u (v ^ natDegree f)` is the product of the `g ^ count g` over the `g`
  with `p ∣ count g`.

Locators, read in the PDF of the third edition: (2) and Algorithm 14.19, p. 394; (4),
Corollary 14.25 and the example `x^p − y` over `𝔽_p(y)`, p. 397; Exercises 14.27 and 14.30,
p. 426.

Tests (`notes/owner-sqfree.py`, output `notes/owner-sqfree.out`, `python3 -I`), in the Lean
conventions (monic gcd, `gcd 0 0 = 0`, `f / 0 = 0`, no factors for `0` and constants):
- every polynomial of degree `≤ 10` over `𝔽_2` (2048), `≤ 7` over `𝔽_3` (6561), `≤ 5` over `𝔽_4`
  (4096) and over `𝔽_5` (15625), zero and constants included;
- `f′ = 0` exactly for the `p`-th powers (64, 27, 64, 25 cases), and the explicit root works;
- the first target holds for every `f`, also `f = 0`;
- the second target holds for every `f ≠ 0` and fails for `f = 0` (`0 ≠ 1`);
- the multiplicity of `g` in `gcd(f, f′)` is `e` or `e − 1` as in the route; `v` is squarefree,
  `w′ = 0`, the root of `w` has the multiplicities `e / p`, and the recursion returns the
  product of the distinct factors;
- the values of the README Checks, with Exercise 14.27(iv) for five irreducible polynomials
  over `𝔽_2` (degree `49`);
- negative control for perfectness: `X^p − t` over `𝔽_p(t)`.

Probes: `rfl`, `simp`, `decide`, `omega`, `ring1`, `tauto` and `exact?` close neither target
(`owner/P1.log`, `owner/P2.log` in the work directory; `rfl`, `decide` and `exact?` run out of
heartbeats).

The hypothesis `[Fact p.Prime]` is not carried by the targets: for `p = 0` they are true and
the first one is the formula for the squarefree part in characteristic `0`, which the sibling
states for all fields of characteristic `0`. Scope says so.

### Q4: no filing-order constraint

No route rests on either unfiled sibling; the README says "No route here uses that roadmap" for
the one on remainder sequences, and `body.md` says that the filing order does not matter.

### Counts and compilation

53 Lean-named admitted targets (14 named as headline theorems in the module docstring), 6
proved API statements, 10 owned definitions, 2 local copies, 14 `#check` pins. `Suggested.lean`
compiles at the roadmap pins with 53 `declaration uses sorry` and no other warning or error
(`owner/compile-final.log`); no line of `README.md` or `Suggested.lean` exceeds 100 characters;
every Lean-like code span of the README occurs in `Suggested.lean`.

## Sync with POLY

`Suggested.lean`, the README and `body.md` were compared with `POLY/FactorizationAlgorithms/` at
lean-POLY `be3d095`.

- Hypotheses dropped, as in POLY: `hp : p.Prime` in `Polynomial.exists_hensel_lift_int` (4.2;
  Checks added for `p = 6`, `p = 0`, `p = 1`) and `hu : u.Monic` in
  `Polynomial.exists_C_pow_dvd_sub_mul_of_dvd` (4.4; Check added for
  `u = 3X² + X − 4` modulo `9`). The route of 4.4 is the Bézout argument (`s u + t q ≡ 1`
  modulo `p`, raised to the `l`-th power); it no longer needs 4.2. Both were tested in
  `notes/sync-poly.py` (composite `p`; non-monic `u` with `p ∣ lc(u)`), and no one-tactic probe
  closes either.
- Every other Lean-named statement with a POLY counterpart is identical to it or more general.
  More general here: dimension for `f ≠ 0`, rank for monic `f`, separation for every `f` (2.2–2.4;
  POLY: monic squarefree); the shift theorem 8.3 (separable, any characteristic). Other form:
  the Tau Ceti Frobenius-fixed subalgebra in place of POLY's `berlekampSubalgebra`; `Set.ncard`
  and `S : Set K[X]` with the right-hand side `(q^d − 1)^r` in 3.2 in place of finsets of
  residues; `IsLLLReduced` of the supplier, which includes linear independence. Not in POLY:
  1.0, 3.3, 4.3, the product formula and the potential of 6.2, Layer 7.
- POLY is more general in one place that was left alone: its product form of the
  Swinnerton-Dyer polynomials holds over any domain with square roots of the primes; the
  roadmap states it over `ℝ` and names the general form in the route of 5.3.
- `hensel_lift_int_unique` keeps `hp`, as POLY does; the computation suggests that it holds for
  composite `p` as well.
- "Prior formalization" in the README and in `body.md` was rewritten from the code at
  `be3d095`, which at the time of writing is two commits ahead of `origin/main`.
- Counts unchanged: 53 admitted targets (14 headline theorems), 6 proved API statements, 10
  owned definitions, 2 local copies, 14 `#check` pins; `Suggested.lean` compiles at the roadmap
  pins with 53 `declaration uses sorry` and nothing else.
