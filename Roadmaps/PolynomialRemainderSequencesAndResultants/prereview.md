# Pre-review: PolynomialRemainderSequencesAndResultants (PR-A)

:robot: Independent pre-review by Claude Opus 5.5 (Claude Code) of the draft in
`~/lean-POLY/Roadmaps/PolynomialRemainderSequencesAndResultants/` (README.md, Suggested.lean,
metadata.toml, body.md), at the submission pins Mathlib `1b1ccf4` and Tau Ceti `2fd255d`, against
roadmap main `2e1ba61` and the 384 open pull requests listed on 2026-12-07.

## Verdict

CHANGES NEEDED.

## Summary

`Suggested.lean` compiles at the pins with 46 `sorry` warnings and nothing else, and no
Lean-named statement was found false: all 46 were tried at degenerate cases, and Layers 3 and 7
and the Checks of Layer 6 were recomputed independently. The local copy of the Bézout matrix is
verbatim. The findings are of four kinds:
- two prose targets are false at a degenerate case (F01, F02);
- one Lean-named headline is a Mathlib lemma at the pin, and two owned objects run parallel to
  existing ones without a bridge (F03, F05, F06);
- one proof route has a false step (F04);
- four locators do not contain the cited content, and thirteen Checks point to scripts that are
  not filed (F07, F08).

## Findings

**F01 (P1). The membership corollary of 7.1 is false when both polynomials have degree `0`
in `x₀`.** README.md:591–594 states without hypothesis that the resultant `h` lies in the ideal
`(f, g)`. For `f = g = x₁` (degree `0` in `x₀`), `Res_{0,0} = 1` and `1 ∉ (x₁)`. Mathlib's
`Polynomial.exists_mul_add_mul_eq_C_resultant` carries `H : m ≠ 0 ∨ n ≠ 0`
(`Mathlib/RingTheory/Polynomial/Resultant/Basic.lean:878`), and Cox–Little–O'Shea state the
membership (8), p. 167, "if at least one of `f, g` has positive `x₁`-degree". Smallest fix: add
"if `f` or `g` has positive degree in `x₀`", and cite (8), p. 167, next to Proposition 5, p. 164
(which is the univariate identity).

**F02 (P1). The field corollary of 2.1 is false at `g = 0`.** README.md:172–175 states that over
a field the pseudo-quotient and pseudo-remainder are `lc(g)^δ (f / g)` and `lc(g)^δ (f % g)`,
"both by `eq_pseudoQuo_of_eq`", which needs `g ≠ 0`. For `f = C c` with `c ≠ 0` and `g = 0`:
`δ = 1`, the single step has `j = 0`, coefficient `c`, and gives `(C 0 · 0 + C c, C 0 · f − 0)`,
so `pseudoQuo (C c) 0 = C c`, while `0^1 · (f / 0) = 0`. (For `deg f ≥ 1` the pseudo-quotient
by `0` is `0`; the remainder part is true for every `f`.) Smallest fix: "for `g ≠ 0`". The
Conventions bullet on junk values (README.md:63–64) gives `pseudoRem f 0 = 0` and should also
give `pseudoQuo f 0` (`f` for constant `f`, else `0`). The route of 3.3 uses the corollary only
with a nonzero divisor and is not affected.

**F03 (P2). `interpolate_Ico_eq_neville` is a Mathlib lemma at the pin.**
`Lagrange.interpolate_eq_add_interpolate_erase` (`Mathlib/LinearAlgebra/Lagrange.lean:439`,
at `1b1ccf4`) states, for `i ≠ j` in `s` and injective nodes,
`interpolate s v r = interpolate (s.erase j) v r * basisDivisor (v i) (v j) + …`
(the second term with `i` and `j` exchanged), with
`basisDivisor x y = C (x − y)⁻¹ * (X − C y)`. With `s = Finset.Ico i (i + k + 2)` and the first
and last index this is README.md:114–116 and Suggested.lean:123–129 after rewriting the two
erased sets. The README lists the recurrence as owned (README.md:684–685), gives a route that
proves it from scratch (README.md:129–131), and body.md names it among the points where the
roadmap goes further. Smallest fix: remove the Lean name, state the recurrence as a prose
corollary of the Mathlib lemma (or as a proved lemma in `Suggested.lean`), add the lemma to
*Needs* of 1.2, to the Mathlib contract and to the `#check` list, start the route of 1.2 from
it, and correct the Summary, Scope, the module docstring and body.md (headline count 45).

**F04 (P2). The route of 5.2 has a false step in characteristic `p ≥ 5`.** README.md:466–467:
"the derivative of `f³` is nonzero since `3 ≠ 0` and `f` is nonconstant". Over `GF(5)`,
`f = X⁵` is nonconstant with `f′ = 0`. If also `g′ = 0`, all three derivatives vanish and 5.1
does not apply. The statement is true: lean-POLY's `davenport` (POLY/Squarefree/MasonStothers.lean,
lines 212–242 at `ee86ee8`) handles this case by descent, writing `f = f₁(Xᵖ)`, `g = g₁(Xᵖ)`
with `f₁, g₁` coprime and nonconstant and inducting on `deg f`. Smallest fix: add the descent
step to the route ("if all three derivatives vanish, then `f′ = g′ = 0` because `2, 3 ≠ 0`, so
`f = f₁(Xᵖ)`, `g = g₁(Xᵖ)`; the inequality for `f₁, g₁` implies it for `f, g`").

**F05 (P2). Layer 3 builds an extended Euclidean algorithm next to Mathlib's without a bridge.**
Mathlib has `EuclideanDomain.xgcdAux`, `xgcd`, `gcdA`, `gcdB`
(`Mathlib/Algebra/EuclideanDomain/Defs.lean:201–232`) with `xgcdAux_rec` and
`EuclideanDomain.gcd_eq_gcd_ab` (`Basic.lean:207`), whose step
`(r, s, t, r′, s′, t′) ↦ (r′ % r, s′ − r′ / r * s, t′ − r′ / r * t, r, s, t)` is the recursion
of README.md:223–224. The README does not name these declarations anywhere (not in 3.1, Scope
or the contracts), and `xgcdRemainder`, `xgcdCofactorLeft`, `xgcdCofactorRight` are not related
to them. By unfolding (not proved by me): for `y ≠ 0` and `IsXgcdLength y x ℓ`,
`EuclideanDomain.xgcdAux x 1 0 y 0 1 = (r_ℓ, t_ℓ, s_ℓ)` for the sequences of `(f, g) = (y, x)`,
so `gcdA x y = xgcdCofactorRight y x ℓ` and `gcdB x y = xgcdCofactorLeft y x ℓ`. Smallest fix:
add this agreement as a target (Lean-named, or prose with the route by `xgcdAux_rec`), list the
Mathlib declarations in *Needs*, in "Not owned" and in the contract, and add one Check of it
(`f = X³ − 1`, `g = X² − 1`).

**F06 (P2). Layer 1 defines a second `dividedDifference` and asserts agreement with the first
without a target.** SplinesAndMultiresolution on main owns `dividedDifference` of type
`(f : ℝ → ℝ) → (n : ℕ) → (Fin (n + 1) → ℝ) → ℝ` (§1.1), the explicit formula
`dividedDifference_eq_sum_nodalWeight` and the leading coefficient
`dividedDifference_eq_coeff_interpolate` (§1.2), and the polynomial case (§1.3). The draft
defines `dividedDifference (a b : ℕ → F) : ℕ → ℕ → F` under the same name, restates the leading
coefficient as `coeff_interpolate_Ico`, and says in Scope (README.md:700–702) "on distinct real
nodes the two divided differences agree". No target, route or Check supports that sentence.
Smallest fix: state the agreement as a prose corollary in 1.2 with its route (both are the
coefficient of `X^k` of the same interpolant, by `coeff_interpolate_Ico` and
SplinesAndMultiresolution §1.2), add §1.2 to *Needs* and a `### From [SplinesAndMultiresolution]`
contract, and say in one sentence why a separate definition is kept (arbitrary field, values
instead of a function, no derivative branch).

**F07 (P2). Thirteen Checks cite scripts that are not part of a filed roadmap, and sample
unnamed cases.** README.md:141, 190, 249, 288, 318, 385, 416, 451, 474, 522, 569, 613, 654 refer
to `notes/checks_*.py`. A filed roadmap directory holds `README.md`, `Suggested.lean` and
`metadata.toml` (for example SplinesAndMultiresolution on main); `notes/` is not filed, so the
references dangle, and "Forty random configurations", "116 random pairs" name no case. Smallest
fix: delete these bullets, or replace each by one named instance with its value (the scripts
stay in the draft's `notes/` and are described in body.md).

**F08 (P2). Four locators do not contain the content they are cited for** (details under Source
issues S01–S04): von zur Gathen–Gerhard Theorem 3.11 (an operation count, not the degree sum);
Mignotte–Ştefănescu (35) (the Newton basis, not the explicit formula); von zur Gathen–Gerhard
Lemma 14.22 (the gcd lemma, not Yun's invariants); Theorem 14.20 (the squarefree part, not the
squarefree decomposition). body.md states "Every locator was checked against the printed
page". Smallest fix: the locators of S01–S04.

**F09 (P2). Three hypotheses are stronger than the statement needs.**
- `map_resultant_eq_zero_iff` (Suggested.lean:504–508) assumes `0 < f.natDegree` and
  `0 < g.natDegree`; one of them suffices. If `m = deg f > 0` and `g = C b`, then
  `Res_{m,0}(f, g) = bᵐ`, so `φ(Res) = 0` iff `φ(b) = 0`; and if `φ(b) = 0`, either
  `φ(lc f) = 0` (first disjunct) or `f̄` has degree `m > 0` and a root, at which `ḡ = 0`
  vanishes (second disjunct). The other case is symmetric. This is the hypothesis of
  Cox–Little–O'Shea ("at least one") and of Mathlib (`m ≠ 0 ∨ n ≠ 0`). The negative control at
  README.md:614 (both of degree `0`) fits the weaker hypothesis.
- `yun_invariants` (Suggested.lean:418) assumes `f ≠ 0`; for `f = 0` both sides of both
  conjuncts are `0` for every `i ≥ 1` (`yunV 0 i = yunW 0 i = 0` by `0 / gcd 0 0 = 0`, and
  `C (lc 0) = 0`), as for `div_gcd_derivative_eq`, which has no such hypothesis.
  `yunFactor_eq_squarefreeFactor` needs it (`gcd 0 0 = 0 ≠ 1`).
- `davenport` (Suggested.lean:450) assumes both `f` and `g` nonconstant; "not both constant"
  suffices, since `deg f = 0 < deg g` gives `2 ≤ 4 deg g` and `deg g = 0 < deg f` gives
  `deg f + 2 ≤ 6 deg f`. The sources state both; either weaken, or keep the source form and say
  so.

Smallest fix: `0 < f.natDegree ∨ 0 < g.natDegree` in the first; drop `hf` in the second.

## Small corrections

**C01.** Summary, README.md:15–18: the degree `deg f − deg rᵢ₋₁` of `tᵢ` and the quotient-degree
sum need `deg g ≤ deg f` (stated in 3.2, omitted here). For `f = X`, `g = X³`: `ℓ = 2`, the sum
is `1 + 3 = 4`, the formula gives `1 − 1 + 2 = 2`. README.md:26–28: Mason–Stothers omits
`a + b + c = 0` and coprimality; Davenport omits "coprime and nonconstant".

**C02.** README.md:503–504, "the Bézout matrix at size `n` is invertible over a field exactly
when `f, g` are coprime and one of them has degree `n`": false for `n = 0`, `f = g = 0` (the
empty matrix is invertible, `Res_{0,0}(0, 0) = 1`, and `0, 0` are not coprime). Add `n ≥ 1`.

**C03.** README.md:88–92: the explicit formula is `coeff_interpolate_Ico` with Mathlib's
`Lagrange.coeff_eq_sum` (`Lagrange.lean:489`, at the pin; also `Lagrange.leadingCoeff_basis`,
line 278). Name it instead of describing the leading coefficient of `Lagrange.basis` in words.
The corollary sits in 1.1 and uses 1.2; move it to 1.2.

**C04.** `IsXgcdLength.xgcdRemainder_eq` is `gcd_xgcdRemainder` at `i = ℓ`
(`gcd(r_ℓ, 0) = normalize r_ℓ`), and through `IsXgcdLength.sturmSeq_eq` it is the Tau Ceti
lemma `getLast?_sturmSeq_associated_gcd`
(`TauCeti/Algebra/Polynomial/Sturm/GCD.lean:52`, at the pin), which the README does not name.
Name that lemma in "Not owned" and the Tau Ceti contract; consider a prose corollary instead of
a Lean name. `IsXgcdLength.unique` is "immediate from the definition" by the README's own route.

**C05.** 5.2 has no negative control for coprimality. Over `GF(31)`, `f = X(X + 1)¹¹`,
`g = X¹⁷(X + 1)` have `f³ − g² = X³(X + 1)²((X + 1)³¹ − X³¹) = X³(X + 1)²` of degree `5`, and
`deg f + 2 = 14 > 10` (computed; `gcd(f, g) = X(X + 1)`). In characteristic `0` Lang's form
(p. 195) needs only `f³ ≠ g²`; this example shows that coprimality is needed in characteristic
`p`.

**C06.** README.md:559–560, "When `deg g = deg f`, `f % g` and `cauchyIndex_mod` reduce to
`deg g < deg f`": `Polynomial.cauchyIndex_mod` reduces the numerator, `g % f`, not `f % g`. The
Euclidean step and the Cauchy-index recurrence both hold for `deg g = deg f` (correction `0`),
so the sentence can be deleted.

**C07.** 6.1 has no negative control for `deg g ≤ deg f`: `f = X + 1`, `g = X²` at size `1`
gives the matrix `(f₁ g₀ − f₀ g₁) = (0)` of rank `0`, while `deg f − deg gcd = 1`.

**C08.** `pseudoRemSeq` (owned) has no computed instance and no negative control of its own.
Add: `f = X³ − 1`, `g = X² − 1` over `ℚ` (`p₂ = X − 1`, `p₃ = 0`); an instance over `ℤ`
(`f = X³ + 1`, `g = 2X² + 1`: `p₂ = 4f − 2X g = −2X + 4`); and the control `p_{ℓ+2} = 0` while
`r_{ℓ+2} = r_ℓ ≠ 0`.

**C09.** README.md:637–640, the binomial route: after one step the first polynomial is
`b X^{r−s} − a`, which is not of the form `X^{r′} − a′` over a commutative ring. Say that the
induction runs over the fraction field of `ℤ[a, b]` (dividing by `b`), and that the identity
descends to every ring by `Polynomial.resultant_map_map`; or prove it for `c Xʳ − a`.

**C10.** `signature_bezout_eq_add`: the docstring (Suggested.lean:478) says "when
`deg f - deg g` is odd", the statement and README.md:536 use `deg f + deg g`. Use one.

**C11.** README.md:570–571: give the size (`4`) for the Bézout matrix of `f′, f`.

**C12.** body.md after the fixes: headline and `sorry` counts; the sentence on locators; the
list "where the roadmap goes further" (Neville–Aitken); the Mathlib suppliers
(`Lagrange.interpolate_eq_add_interpolate_erase`, `Lagrange.coeff_eq_sum`,
`EuclideanDomain.xgcdAux`); SplinesAndMultiresolution §1.2 becomes consumed.

**C13.** 4.1–4.3: say that von zur Gathen–Gerhard state §14.6 for monic `f` in characteristic
`0`, and that the condition `char F = 0 ∨ deg f < char F` and `lc(f)` are this roadmap's
(README.md:369, 398 cite the source without this).

## Format notes

**N01.** Several Checks carry more than one fact: README.md:97–98 (four values), 185, 245–246,
284–285, 354–355, 413–414, 651–652 (three discriminants), 653–654.

**N02.** *Needs* lines. 6.1 uses 3.1–3.2 in its route (README.md:514) but lists only
HypergeometricMotives §3.8 and Mathlib. Named but not used by the route:
`Polynomial.natDegree_map_of_leadingCoeff_ne_zero` (2.2),
`Polynomial.resultant_map_of_natDegree_eq` (7.1), `Polynomial.resultant_deriv` (7.2).

**N03.** Passed: lines ≤ 100 in README.md and Suggested.lean; `metadata.toml` has only `topic`;
no broken code span; every Lean-like code span of the README occurs in `Suggested.lean`; no
status words or PR numbers in the README; all six link targets exist on main; no `set_option`,
`lemma`, `letI` or `Prop` stand-in in `Suggested.lean`; definitions are free of `sorryAx`
(`#print axioms` on `bezout`, `dividedDifference`, `pseudoRemSeq`, `squarefreeFactor`,
`yunFactor`).

## Questions

- Q1 (owner). Should Layer 1 keep its own `dividedDifference` over a field (F06), or consume
  SplinesAndMultiresolution §1.1–1.2 and own only Newton's form? The names collide in prose
  (`TauCeti.dividedDifference` and `TauCeti.Lagrange.dividedDifference`).
- Q2 (owner). With F05, should the sequences `xgcdRemainder`, `xgcdCofactorLeft`,
  `xgcdCofactorRight` stay as owned definitions, or should the invariants be stated for
  Mathlib's `EuclideanDomain.xgcdAux`? The index-wise statements (Lemma 3.8, Lemma 3.10) need
  sequences; the bridge of F05 keeps both.
- Q3. The decision of ROADMAP_PLANS §7 (rank and signature here, Bézout matrix copied from
  HypergeometricMotives 3.8) is implemented as decided; nothing to add.

## Source issues

- **S01.** README.md:267–269 cites von zur Gathen–Gerhard, Theorem 3.11, p. 52, for
  `∑ (deg qᵢ + 1) = deg f − deg r_ℓ + ℓ ≤ deg f + deg g + 1`. Theorem 3.11 is an operation count
  ("at most `m + 1` inversions and `2nm + O(n)` additions and multiplications"). The source
  facts are `deg qᵢ = nᵢ₋₁ − nᵢ` and `ℓ ≤ m + 1`, p. 51. Cite p. 51 and present the sum as a
  corollary with its route (it telescopes).
- **S02.** README.md:88–89 cites Mignotte–Ştefănescu (35), p. 50, for the explicit formula
  `∑_j b_j ∏_{l ≠ j} (a_j − a_l)⁻¹`. On the page image, (35) is the Newton basis
  `b₀ = 1, b₁ = X − x₀, …`; §1.7.3 has no explicit formula. Cite Mathlib's `Lagrange.coeff_eq_sum`
  as the route (C03) and drop the locator.
- **S03.** README.md:400–401 cites Lemma 14.22, p. 395, for Yun's invariants. Lemma 14.22 is
  `gcd(g, h − c g′) = ∏_{c_j = c} g_j`; the invariants `vᵢ₊₁ = ∏_{i<j} g_j`,
  `wᵢ₊₁ = ∑_{i<j} (j − i) g_j′ vᵢ₊₁ / g_j` are in the proof of Theorem 14.23, p. 396.
- **S04.** README.md:335–336 cites Theorem 14.20, p. 394, for the definition of the squarefree
  factors. Theorem 14.20 is the squarefree part; the squarefree decomposition, its uniqueness
  and "`gᵢ` is the product of those monic irreducible polynomials that divide `f` exactly `i`
  times" are in the text of p. 395 before Algorithm 14.21.
- **S05.** README.md:82–83 cites von zur Gathen–Gerhard, Exercise 5.11, p. 134, for the
  recursion defining divided differences. The exercise is Newton interpolation by repeated
  division by `x − u₀` (`g(uᵢ) = (vᵢ − v₀)/(uᵢ − u₀)`), not the divided-difference recursion.
  Keep it for Newton's form (README.md:122) only.
- Verified on the text or page image: BPR Notation 9.3 (p. 326), Theorem 9.4 and Lemma 9.5
  (p. 327), Lemma 9.7 (p. 328), Corollaries 9.8, 9.9 and Proposition 9.10 (p. 329), with BPR's
  orientation `(Q(Y)P(X) − Q(X)P(Y))/(X − Y)` equal to the copied matrix; Bourbaki A.IV.10
  Proposition 10; Mishra Theorem 5.2.1 (p. 168); Winkler Theorem 2.2.2 (p. 40) and
  Definition 2.2.1 (p. 41); von zur Gathen–Gerhard Algorithm 3.6 (p. 48), Lemma 3.8 (p. 49),
  p. 51, Lemma 3.10 (p. 52), Algorithms 14.19, 14.21 and Theorem 14.23 (pp. 394–396);
  Mignotte–Ştefănescu (36) and the Remark (p. 51); Prasolov Examples 1.3.10 and 1.3.11 (p. 26),
  p. 135, Theorems 4.3.1–4.3.3 and the Remark (pp. 154–156); Lang Theorem 7.1 (p. 194) and
  p. 195; Cox–Little–O'Shea Proposition 5 (p. 164), Proposition 6 (p. 167), Corollary 7
  (p. 168). Prasolov's printed sign `(−1)ˢ` in Example 1.3.10 is indeed wrong for `r, s` both
  odd under his own Theorem 1.3.1 (`R(x − a, x − b) = a − b`).
- BPR prove Lemma 9.5 by a continuity argument over a real closed field (Proposition 9.6). The
  README's algebraic route over every ordered field differs from the source; it says so
  ("this is algebraic"), and the claim is correct (a totally isotropic subspace of dimension
  `⌊k/2⌋` and the sign of the determinant fix the signature).

## What was checked

- Compilation with `scratch_poly/compile.sh` on a scratch copy: 46 `sorry` warnings, no other
  message; a second copy with `pp.explicit` and `pp.numericTypes` `#check`s of twelve headlines.
  `gcd` elaborates to the normalized gcd of `F[X]` (`Polynomial.instStrongNormalizedGCDMonoid`),
  so it is monic as the Conventions say; all numerals and casts are as intended.
- Verbatim copy: `bezout` equals lines 567–570 of the `Suggested.lean` of HypergeometricMotives
  on `upstream/main`, token for token; the section text of 3.8 has the determinant, symmetry,
  antisymmetry and bilinearity as cited.
- Statements, by hand at degenerate cases (zero polynomial, constants, `g = 0`, `deg f < deg g`,
  `deg f = deg g`, junk indices, `n = 0`, `r = 0` or `s = 0`) and in `python3 -I` (scripts
  `t1.py`, `t2.py`, `t3.py` in
  `/ufs/braams/TauCetiRoadmap/scratch_poly/work/prereview/PolynomialRemainderSequencesAndResultants/`):
  the binomial resultant for `0 ≤ r, s ≤ 5` and Swan's formula for `2 ≤ n ≤ 7` against a
  reimplementation of Mathlib's `sylvester`; the Bézout determinant at formal degrees on 40
  random pairs; all statements of 3.1–3.3 on 285 random pairs over `ℚ` including `deg f < deg g`
  and the junk indices; the Checks of 6.1, 6.2 and 7.1; the pseudo-division Checks by hand.
- Generalizations beyond lean-POLY (non-monic Layer 4, base change of pseudo-division, the
  cofactor gcd, `sturmSeq`, Layer 6, the specialization criterion, the binomial resultant): each
  by a proof sketch and the cases above; none found false.
- Pins: every Mathlib and Tau Ceti name of the README is `#check`ed in the compiled file; the
  cited Tau Ceti paths exist at `2fd255d`; Mathlib's `sturmSeq`, `Polynomial.abc`,
  `Polynomial.flt`, the resultant lemmas and the signature API were read for their hypotheses.
  No post-pin material in the README.
- Owners: keyword search of all READMEs on main; the open pull requests by title, by search of
  their descriptions, and the READMEs of #3365, #3498, #3499, #3337, #3453, #4335, #3510, #986.
  No open pull request states a target of this draft. Not read: the other open READMEs.
- Tau Ceti `origin/main` (`92cc747`): no declaration for the owned targets, as body.md says.
- "Prior formalization": the cited lean-POLY modules and declaration names exist at `ee86ee8`.
- Not checked: the scripts in the draft's `notes/` were not rerun.

## Response to pre-review

:robot: Fix round by Claude Opus 5.5 (Claude Code). Every item was checked before it was applied;
the numbers were recomputed in `notes/checks_named.py`. `Suggested.lean` compiles at the pins with
43 `sorry` warnings and nothing else.

- **F01.** Fixed. Verified (`Res_{0,0} = 1`; CLO (8), p. 167, read). The membership corollary
  assumes that `f` or `g` has positive degree in `x₀`, cites (8), and has a negative control.
- **F02.** Fixed. Verified by unfolding the loop (`pseudoQuo (C c) 0 = C c`). The field corollary
  is for `g ≠ 0`; Conventions give the pseudo-quotient by `0`; a negative control is added.
- **F03.** Fixed. `interpolate_Ico_eq_neville` is removed; the recurrence is consumed as Mathlib's
  `Lagrange.interpolate_eq_add_interpolate_erase` (Needs, contract, `#check`), and the route of
  1.2 starts from it.
- **F04.** Fixed. The route of 5.2 has the descent through `Polynomial.expand_contract`, with a
  Check over `GF(5)`.
- **F05.** Fixed as far as the owner's rule goes. The relation was verified and is proved in
  `Suggested.lean`: `IsXgcdLength.xgcdAux_eq` with `IsXgcdLength.gcdA_eq`, `IsXgcdLength.gcdB_eq`;
  Mathlib's declarations are in 3.1, 3.2, Scope and the contract, with three Checks. Whether
  Layer 3 should be restated for Mathlib's definitions is left to the owner (Q2).
- **F06.** Fixed without deciding Q1. The agreement on distinct real nodes is a prose corollary
  of 1.2 with its route, a Check, a *Needs* entry and a contract; Scope refers to it.
- **F07.** Fixed. No reference to `notes/` remains; each of the thirteen bullets is replaced by
  named instances with their values.
- **F08.** Fixed (S01–S05). S01, S03, S04 were read in the text; S02 on the text layer of the
  scan. Theorem 3.11 and (35) are no longer cited.
- **F09.** Fixed, all three. `map_resultant_eq_zero_iff` and `davenport` take a disjunction
  (`hdeg`), `yun_invariants` has no `f ≠ 0`; routes and Checks cover the new cases.
- **C01, C02, C03, C05–C11, C13.** Fixed as proposed (C08: the instances were computed; C09: the
  route runs over a field with `a, b ≠ 0` and descends by `Polynomial.resultant_map_map`).
- **C04.** Fixed. `IsXgcdLength.xgcdRemainder_eq` and `IsXgcdLength.unique` are proved in
  `Suggested.lean` as API (the first from the admitted `gcd_xgcdRemainder`); Tau Ceti's
  `getLast?_sturmSeq_associated_gcd` is named in 3.3, Scope and the contract.
- **C12.** Fixed: body.md follows the head (43 headlines, 43 `sorry`, 5 proved API statements).
- **N01.** Fixed: the listed Checks are split to one fact per bullet.
- **N02.** Fixed: 6.1 lists 3.1, 3.2; the three unused names are removed from *Needs*, the
  contracts and the `#check` list, and the import `TauCeti.RingTheory.Polynomial.Resultant.Basic`
  with them.
- **Q1, Q2.** Not decided; for the owner.

## Second revision

:robot: Second revision by Claude Opus 5.5 (Claude Code): the owner's decision on Q1 and
conformance with the addendum to the briefs and the lessons of 2026-12-07.

**Layer 1 (Q1, decided by the owner: no owned divided difference).**
- Removed: the definition `dividedDifference`, `dividedDifference_add`, `dividedDifference_smul`
  (linearity is Mathlib's: `Lagrange.interpolate` is a linear map; one sentence in 1.1) and
  `coeff_interpolate_Ico` (vacuous without the definition).
- Layer 1 is "Newton's form of the interpolating polynomial", with one section 1.1; the former
  1.1 and 1.2 are merged and every reference to 1.2 of this roadmap is now to 1.1. The Newton
  coefficient on `a_i, …, a_{i+k}` is the coefficient of `X^k` of
  `Lagrange.interpolate (Finset.Ico i (i + k + 1)) a b`.
- New or renamed targets: `coeff_interpolate_Ico_succ` (the recurrence, a theorem; route through
  `Lagrange.interpolate_eq_add_interpolate_erase` with the degrees checked),
  `interpolate_Ico_sub_C_coeff_mul_nodal` (was `interpolate_sub_nodal_eq`) and
  `interpolate_Ico_eq_sum_C_coeff_mul_nodal` (was
  `interpolate_eq_sum_dividedDifference_mul_nodal`). The last two are stated for nodes
  `a_i, …` with any first index `i` (they were stated on `Finset.range`), so that all three use
  the index sets `Finset.Ico`; `i = 0` gives the former forms by `Finset.range_eq_Ico`.
- Tested with Mathlib's junk conventions in python (`checks_newton.py`): the three statements on
  random distinct rational nodes for `i = 0..3` and `k, n = 0..3` (no failure), the instances in
  the Checks, and negative controls on the nodes `0, 1, 0`, where each of the three statements
  fails. One-tactic probes do not close them.
- Prose corollaries restated for the coefficient (explicit formula, polynomials, identification
  with the divided difference of SplinesAndMultiresolution 1.1 by its 1.2); Scope says that this
  roadmap defines no divided difference; Summary, overview, Conventions, contracts, Prior
  formalization (module paths unchanged), body.md and the working notes follow.
- Dependencies: no other layer of this draft and no statement of the real-root-counting sibling
  draft uses a Layer 1 name; nothing is broken.

**Conformance.**
- House form: `import Mathlib` and `TauCeti.Algebra.Polynomial.Sturm.CauchyIndex.Basic`, the one
  Tau Ceti module a statement uses (`cauchyIndex`); no `module`, `public import`,
  `@[expose] public section`, `set_option`. The four Tau Ceti modules imported only for a
  `#check` are gone. The closing `#check` lines stand after the namespace under a line comment,
  as in the converted lean-COMB drafts: 49 names, none a core type, none twice, none that a
  statement already uses by its full name.
- The five Tau Ceti route tools of modules that are not imported
  (`Polynomial.cauchyIndex_univ_eq_add_cauchyIndex_neg_mod`, `getLast?_sturmSeq_associated_gcd`,
  `Polynomial.discr_map_of_natDegree_eq`, `Polynomial.Monic.prod_roots_eval_derivative`,
  `Polynomial.discr_X_pow_sub_C`) are named, with their paths, in the docstrings of the targets
  whose routes use them, so that every Lean-like code span of the README still occurs in
  `Suggested.lean`; they were checked at the pin in a scratch file. `Polynomial.psc` and
  `Polynomial.subresultant_eq_C_mul_subresultant_mod`, which no route uses, are no longer code
  spans: 3.3 refers to the directory `TauCeti/RingTheory/Polynomial/Subresultant/`.
- One-tactic probes on all 41 `sorry`: `rfl`, `simp`, `decide`, `omega`, `ring1`, `exact?`, and
  `simp` with the owned definitions unfolded. None closes (`exact?` ran out of heartbeats on 18
  statements and found nothing on 23). No statement was proved or removed for this reason.
- The module docstring names 16 headline theorems and calls the other 25 admitted statements
  supporting statements; body.md no longer calls every theorem a headline.
- Search by content. Pinned Tau Ceti (`2fd255d`): no pseudo-division, no remainder or cofactor
  sequences of the extended Euclidean algorithm, no squarefree decomposition, no Yun's algorithm.
  Nearest objects: the predicate `TauCeti.Sturm.IsSignedRemainderSeq`
  (`TauCeti/Algebra/Polynomial/Sturm/SignedRemainders.lean`), a property of a list over an
  ordered field with positive scalings, now named by content in Scope next to 3.3; and
  `Rat.squarefreePart` (rationals, unrelated). Mathlib at the pin: `EuclideanDomain.divRadical`
  with `divRadical_dvd_derivative` (`f / radical f` divides `f′`), now a supplier of 4.2 (Needs,
  contract, `#check`, a prose corollary and a step of the route). Roadmaps on main:
  RealAlgebraicGeometry (signed remainder sequences, subresultants) and ZeroDimensionalIdeals 4.2
  (the radical, with `p / gcd(p, p′)` in a Check) were already named in Scope; no roadmap on
  main states pseudo-division, the Euclidean sequences, the squarefree decomposition or Yun's
  algorithm. Tau Ceti main (`92cc747`): nothing for the new Layer 1 statements.
- No reference to `notes/` or `notes.md` in README.md, Suggested.lean or body.md. Every theorem
  named in the Summary is in `Suggested.lean`. Lines are at most 100 characters.
- Counts: 41 theorems with `sorry` (16 headline, 25 supporting), 5 proved API statements, 12
  owned definitions, 1 verbatim local copy. `Suggested.lean` compiles at the pins with 41
  `sorry` warnings and nothing else.

**For the owner.**
- The adding-a-node theorem and Newton's form are now stated from any first index `i`; say if the
  forms on `Finset.range` are preferred.
- On distinct real nodes `coeff_interpolate_Ico_succ` is the defining recursion of
  SplinesAndMultiresolution 1.1 read through its 1.2; it is kept as a target because it holds
  over every field.
- Tau Ceti names of modules that `Suggested.lean` does not import are given in docstrings, not
  by `#check`; the alternative is to make them prose in the README.
- Q2 of the pre-review (own sequences or Mathlib's `EuclideanDomain.xgcdAux`) is still open.
