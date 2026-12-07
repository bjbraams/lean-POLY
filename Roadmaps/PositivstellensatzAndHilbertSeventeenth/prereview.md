# Pre-review: PositivstellensatzAndHilbertSeventeenth

Independent pre-review of the draft (README.md, Suggested.lean, metadata.toml, body.md) at the
submission pins Mathlib `1b1ccf4`, Tau Ceti `2fd255d`; Tau Ceti main read at `origin/main`
`92cc747` (2026-12-07), roadmaps on main at `upstream/main` `2e1ba61`, the open PR on multivariate
moment problems at head `f5302d6`. Scratch: `scratch_poly/work/prereview/<Name>/`.

## Verdict

CHANGES NEEDED.

## Summary

No Lean-named statement was found false: all 40 were tried at degenerate cases (empty families,
zero variables, the zero ring, `m = 0`, `n = 0`, `d = 0`, `f = 0`, characteristic 2 and 3) and the
generalizations beyond lean-POLY (ring-level Layer 1, minimal primes without noetherian hypothesis,
Pfister's theorem for `trdeg ≤ n`, Cassels' lemma with `m = 0`, the net of conics in every
characteristic, Pólya over real closed fields) each have a proof or a computation behind them.
`Suggested.lean` compiles at the pins with 40 `sorry` warnings and nothing else. The blocking
items are of form and credit: the README refers to `notes/` (owner's rule); two headlines carry a
locator in a paper that is not in `References/`; four of the 40 "headlines" close by one tactic;
`coeff_pos_of_lt` carries a hypothesis its own supplier's route does not use; roundness is
credited to a supplier section that states it for another presentation of Pfister forms; and the
Summary names a result that is not in `Suggested.lean`. No Lean-named target is proved verbatim
on Tau Ceti main (owner's rule (b)): nothing is to be demoted; three post-pin declarations close
to 8.2 are missing from body.md (C12).

## Findings

**F01 (P2). The README refers to `notes/`.** README.md:647 and README.md:784 read
"**Checks** (recomputed in notes/checks.py)." `notes/` and `notes.md` are not filed.
Suggested.lean and body.md do not refer to them. *Fix:* delete both parentheses.

**F02 (P2). Unread locator: Pfister–Scheiderer §2.** The bullets of 7.1 (README.md:598) and 7.2
(README.md:619), the References entry (README.md:1004–1006), and the docstrings in
Suggested.lean:402–403 and 413–414 cite "Pfister–Scheiderer, §2". The paper is not in
`~/lean-POLY/References/` (56 files, none by Pfister or Scheiderer) and not in POLY-bib.md; the
section number could not be checked by anybody. The rule is: never cite an unread locator; a
result resting on an unread source is cited by title only and carries its own route. The route
of 7.1 is also not complete as written: "write `4 p₂ p₄ − p₃² = η² + p₂ ξ²` (the norm form …)"
(README.md:601–602) gives no reason why a nonnegative polynomial is such a norm. It is true and
short: `η² + p₂ξ²` is multiplicative; squares and nonnegative constants are of this form; by 8.2
it remains to treat a monic irreducible quadratic `q`; the discriminant of `q − s p₂` is a
quadratic in `s`, negative at `s = 0` and equal to a square (so `≥ 0`) at `s = 1/lc(p₂)`, so it
has a least root `s₁ ∈ (0, 1/lc(p₂)]`, where `q − s₁ p₂` is a positive semidefinite polynomial of
rank one, that is `η²` with `η` of degree at most 1, and `ξ = √s₁`. (Checked on
`q = t² + 1`, `p₂ = t² + 2`: `s₁ = 1/2`, `η = t/√2`.) *Fix:* drop "§2" everywhere, cite the
paper by title only as the origin of the method, say "route written here" on 7.1 and 7.2, and add
the two sentences above to the route of 7.1. body.md already says the paper is cited by section
"and the route it supports is written out": change "by section" to "by title".

**F03 (P2). Four Lean-named statements close by one tactic or one term.** Probed in a scratch
copy at the pins (`Probe1.lean`–`Probe3.lean`, all accepted):
- `preorderingClosure_le_iff`:
  `simp [preorderingClosure, Subsemiring.closure_le, Set.subset_def, or_imp, forall_and]`;
- `isPreordering_preorderingClosure_iff`:
  `⟨fun h => h.neg_one_notMem, fun h => ⟨fun hx => Subsemiring.subset_closure (Or.inl hx), h⟩⟩`;
- `Ideal.isReal_realRadical`:
  `fun n a h i => Ideal.mem_sInf.2 fun {J} hJ => hJ.2 n a (Ideal.mem_sInf.1 h hJ) i`;
- `Ideal.realRadical_le_iff`:
  `⟨fun h => (le_sInf fun K (hK : I ≤ K ∧ Ideal.IsReal K) => hK.1).trans h, fun h => sInf_le ⟨h, hJ⟩⟩`.

The first conjunct of `map_preorderingClosure_le` is a five-line `Subsemiring.closure_le`
argument (also accepted). The upstream reviewer runs a one-tactic probe on every `sorry` and
does not accept such statements as targets. *Fix:* prove these four in `Suggested.lean` and
describe them in the README as proved API of the definitions (not "Universal property",
"Properness", "Realness", "Minimality" as headline bullets); the counts in body.md and in the
module docstring become 36 admitted headlines and 4 proved lemmas, and "all admitted" goes.

**F04 (P2). `coeff_pos_of_lt` carries `[IsRealClosed R]`, which no route needs, and is routed
through K3BlochGroups §5.8 unnecessarily.** The statement (Suggested.lean:475–481) is that of
NonnegativePolynomialsAndSumsOfSquares §4.1 with `R` for `ℝ` (same Lean name there). The route of
that §4.1 uses only ordered-field arithmetic: the point `x = β/(N + d)` of the simplex, the
multinomial theorem, Vandermonde's identity and `∏_{j<d}(1 − jt) ≥ 1 − t d(d−1)/2`. It therefore
proves the statement over every linearly ordered field, and the transfer of README.md:775–778 is
not needed. A hypothesis that the route does not use is a finding. The README's control "over
`ℚ`, `(x² − 2y²)²`" (README.md:795) concerns the second statement only; for the first one over
`ℚ` there is no `λ > 0`, so nothing fails. *Fix:* state `coeff_pos_of_lt` for
`[Field R] [LinearOrder R] [IsStrictOrderedRing R]`, give as route "the argument of
NonnegativePolynomialsAndSumsOfSquares §4.1 verbatim, which uses no completeness", keep
`[IsRealClosed R] [Archimedean R]` and K3BlochGroups §5.8 for `coeff_pos_of_forall_pos`, and add
the Check "over `ℚ` the bound applies to `x² − xy + y²`". (Whether the statement should instead
be generalized in its owner is Q1.)

**F05 (P2). Roundness is credited to a supplier section that states it for another form.**
5.2 (README.md:451, 463, 470–473) and the contract (README.md:904) take "roundness of Pfister
forms" from QuadraticFormInvariantsPartII §1.4. That section states
`quadraticPfister_smul_equivalent_of_represents` for `quadraticPfister a a₀`, a form of dimension
`2^{m+1}` on `Fin (2ᵐ) × Fin 2 → F`; its own Check says it "is never the one-dimensional `⟨1⟩`".
The target here is the diagonal form with the weights of `TauCeti.pfisterForm a`. The bridge is
QuadraticFormInvariantsPartII §1.1 ("with `2` invertible and `1 − 4a₀ ≠ 0`,
`quadraticPfister a a₀ ≅ ⟨⟨a₁, …, aₘ, 1 − 4a₀⟩⟩`"), which no `*Needs:*` line and no contract
names, and the 0-fold form `⟨1⟩` needs its own (trivial) remark. *Fix:* add §1.1 to the
`*Needs:*` line of 5.2 and to the contract, with one sentence: "for `n ≥ 1` the diagonal form is
`quadraticPfister (a₁, …, aₙ₋₁) ((1 − aₙ)/4)` by §1.1, `2` being invertible in characteristic 0;
for `n = 0` the form is `⟨1⟩`, which is round". The corollary "the product of two sums of `2^m`
squares in a field" (README.md:462–463) then holds by this route only when `2` is invertible;
say "in a field with `2 ≠ 0`" as Bochnak–Coste–Roy do (p. 114: "F will denote a field of
characteristic ≠ 2"), or add that in characteristic 2 a sum of squares is a square.

**F06 (P2). A result named in the Summary is not in `Suggested.lean`.** README.md:19–21 states
"so that `n + 1 ≤ p(R(x₁, …, xₙ)) ≤ 2ⁿ` for the Pythagoras number". It is statable at the pins
with `pythagorasNumber` and is a prose corollary in 5.3 (README.md:498–500), deduced from two
headlines, 4.1 and the transcendence degree of `R(x₁, …, xₙ)`. The upstream reviewer asked three
times in the last round for "state it or take it out of the Summary". *Fix:* either add
`theorem pythagorasNumber_fractionRing_mem_Icc` (both bounds as a conjunction, admitted; it is
not one step: it needs `Algebra.trdeg R (FractionRing (MvPolynomial (Fin n) R)) = n`), or reduce
the Summary bullet to the two theorems it follows from.

## Small corrections

**C01.** README.md:680–681: "Prasolov's proof (§7.1.3, pp. 253–258)". §7.1.3 is "The inequality
between the arithmetic and geometric means" (p. 251); Hilbert's theorem is §7.1.4, "Hilbert's
theorem on non-negative polynomials `p₄(x, y)`", pp. 253–258. Write §7.1.4.

**C02.** README.md:471–472 and 992: "Lemmas 6.4.14 and 6.4.15, p. 119". Lemma 6.4.14 is stated
on p. 118 (proof p. 119); Lemma 6.4.15 is on p. 119. Write "pp. 118–119".

**C03.** `forall_isSumSq_of_nonneg_iff` (Suggested.lean:451): `hn : 1 ≤ n` is not needed. For
`n = 0` and `d ≥ 2` the only form is `0`, the left side holds and `n ≤ 2` holds. Drop `hn`, or
keep it with the Check "`n = 0`: both sides hold".

**C04.** 8.1 route (README.md:721–725): "A sum of squares of forms of degree `d/2` is a sum of at
most `N` squares". The Lean statement has `IsSumSq f` with arbitrary polynomial summands. Add the
step that over `R` the summands of a form of degree `d` are forms of degree `d/2` (the components
of lowest and of highest degree of `∑ gᵢ²` are sums of squares and cannot cancel, `R` being
formally real); §1.2 of the supplier is over `ℝ` only.

**C05.** README.md:791–794: "has a coefficient at most `−1` for every `N` (verified for
`N ≤ 60`)". This holds for every `N` with a one-line reason: the coefficients of
`(x + y)^N (x − y)²` are integers with sum `0` (value at `(1, 1)`) and the coefficient of
`x^{N+2}` is `1`. Replace the parenthesis. (Recomputed: minima `−2, −1, −2, −2, −4, −5, −10, …`;
true for `N < 200`.)

**C06. `*Needs:*` lines.** 5.1 and 7.3 have none (5.1 uses `Nat.sum_four_squares` for its
corollary; 7.3 uses nothing external: say so). 2.1 uses 1.2 (the ordering of the fraction field
of `R[x]/supp P`) and, by the contract, `RingHom.strictMono_of_isRealClosed`; neither is on its
line, and the latter is on no `*Needs:*` line at all although the contract assigns it to 2.1 and
4.2. 4.1: the second corollary uses 2.2. 5.3: the route uses "isotropic ⇒ universal"
(QuadraticFormInvariants Layer 1, assigned to 5.3 in the contract) and the last corollary uses
4.1 and 5.2. 6.1: the copied definition and the notion of quadratic module are §1.1 of the
supplier. 8.3: the embedding of an Archimedean field in `ℝ`
(`ConditionallyCompleteLinearOrderedField.inducedOrderRingHom`, assigned to 4.3 only). The
contract lists §2.1 of NonnegativePolynomialsAndSumsOfSquares for 8.2, whose `*Needs:*` line
does not consume it (the route there is independent): drop it from the contract or say "compared
with". `AddSubmonoid.support` is in the contract and on no `*Needs:*` line.

**C07.** Module docstring (Suggested.lean:33–51): the list of prose targets omits the corollary
of 5.2 (products of sums of `2^m` squares). The docstring of `mem_preorderingClosure_iff`
(Suggested.lean:109–110) cites "Marshall, §2.1, p. 21" for the finite formula; the README bullet
cites only Prestel–Delzell, and Marshall's formula for `T_S` is on p. 25 (§2.2). Make them agree.

**C08. Pinned tools that the routes use and do not name.**
- Mathlib `Subsemiring.IsPreordering.isOrdering_iff`
  (Mathlib/Algebra/Order/Ring/Ordering/Basic.lean:46 at `1b1ccf4`):
  `P.IsOrdering ↔ ∀ a b, -(a * b) ∈ P → a ∈ P ∨ b ∈ P`, for a preordering of a commutative ring.
  This is the prime-cone criterion that the route of 1.2 proves by hand ("Hence `P ∪ −P = A` …
  and the support is prime"). Name it and `#check` it.
- Tau Ceti `Polynomial.natDegree_le_two_of_irreducible`
  (TauCeti/FieldTheory/RealClosure/AlgebraicClosed.lean:87 at `2fd255d`) is the degree bound that
  8.2 derives from QuadraticExtension.lean. Cite that file for 8.2.
- 4.1: "`h` cannot vanish on a box" is `MvPolynomial.funext_set`
  (Mathlib/Algebra/MvPolynomial/Funext.lean:57), not `MvPolynomial.funext`, which needs all
  points.

**C09.** README.md:832–835, the Scope bullet "GAPS entries of lean-POLY covered: 15.2 … Entry
15.9 (Putinar) is not covered": project bookkeeping, of no use to a reader of the roadmap. Move
it to body.md (*Prior formalization*).

**C10.** *Prior formalization*, README.md:963–964: "… Schmüdgen's theorem and Pólya's theorem
over `ℝ` (6.1, 6.2)". Pólya is 8.3, and lean-POLY (`POLY.MvPolynomial.polya`,
POLY/Positivity/Archimedean.lean:634 at `ee86ee8`) proves the existence of `N` over `ℝ` only,
without the bound. Write "(6.1, 6.2; the existence form of 8.3 over `ℝ`)", and add to body.md's
"Not there": the Powers–Reznick bound and Pólya over real closed fields.

**C11.** 5.2 route (README.md:466–470): "The field `F(i)` has transcendence degree at most `n`
over … `R(i)`" does not cover `i ∈ F`; Bochnak–Coste–Roy treat it apart (p. 120, "If
`F = F(i)`, then `φ` represents `b` over `F`"). Add the clause. "At most `n`" uses the
monotonicity of `C_i` (§5.1 of the supplier): say so, since §5.6 is stated for transcendence
degree exactly `t`.

**C12. body.md.** (i) "Related Tau Ceti work after the pin" omits the three declarations of main
closest to a target: `Polynomial.exists_eq_sq_add_sq_of_nonneg`
(TauCeti/Analysis/Polynomial/SumTwoSquares.lean; over `ℝ`, with degree bounds: the forward half of
`Polynomial.forall_nonneg_iff_exists_eq_sq_add_sq` at `R = ℝ`), and
`Polynomial.even_rootMultiplicity_of_forall_eval_nonneg`,
`Polynomial.sq_dvd_of_forall_eval_nonneg_of_isRoot`
(TauCeti/Algebra/Polynomial/Eval/OneSided.lean:448, 467; over every linearly ordered field: one
implication of `Polynomial.forall_nonneg_iff_even_rootMultiplicity`). None is at the pin
(`git grep` at `2fd255d` empty; SumTwoSquares.lean absent). (ii) "Every locator in the four books
was checked against the printed page": true again only after C01–C02. (iii) Counts after F03 and
F06. (iv) Ownership: one sentence that Layer 8 at `R = ℝ` contains statements of
NonnegativePolynomialsAndSumsOfSquares §2.1, §3.4 and §4.1 (see Q1).

**C13.** `[Finite σ]` in Layers 2 and 4 (2.1, 2.2, 4.1–4.3) is not needed: finitely many
polynomials involve finitely many variables, and the homomorphism that sends the other variables
to `0` fixes the families and maps `T(f)`, the monoid and the ideal into themselves. It is needed
in 3.3 (Hilbert's basis theorem). Either drop it there or add to *Conventions* "finiteness of `σ`
is the sources' setting; in Layers 2 and 4 it can be removed by this reduction".

## Format notes

**N01.** House form of `Suggested.lean`. ROADMAP-LESSONS.md (round 2026-12-07) asks for
`import Mathlib` first, then the `TauCeti.*` modules used, no `module` / `public import` /
`@[expose] public section`, no Tau Ceti import only for a `#check`, and no closing catalogue of
`#check` lines. The draft follows brief-draft.md instead: `module` header (lines 1–25, 68),
five of six Tau Ceti imports used only by `#check` (only
`TauCeti.LinearAlgebra.QuadraticForm.Witt.Pfister.Basic` enters a statement), and a closing
section "## Supplier contracts" of 30 `#check` lines (494–525) under a header without a
declaration. The two documents disagree; see Q2.

**N02.** Lines over 100 characters: README.md:924, 926, 927, 928 (link definitions, 104–119
characters; the URLs alone exceed the limit). No other line.

**N03.** Layer 7 uses 8.2 and 8.1 uses 7.4: no cycle between targets, and README.md:586–587 and
701 say so, but the layers refer to each other. 8.2 is not a transfer statement and consumes
nothing of Layer 8; moving it before Layer 7 removes the forward reference.

**N04.** Suggested.lean:421: `omit [LinearOrder R] [IsStrictOrderedRing R] [IsRealClosed R] in`
before 7.3, whose statement does not mention `R`. Move the theorem out of the `Quartic` section
variables instead.

**N05.** `exists_eq_sum_sq_of_isSumSq_of_trdeg_le` is the instance `a = (−1, …, −1)` of
`exists_sum_pfisterForm_mul_sq_eq_of_isSumSq` (one lemma on the weights away:
`simpa` does not close it at the pin). It is Pfister's bound and deserves its name; the README
says "this is the case `a₁ = ⋯ = aₙ = −1`", which the reviewer may read as "one-step corollary".

**N06.** Names: `map_preorderingClosure_le` states an inclusion and an equality (two lemmas,
`…_le` and `map_preorderingClosure` under surjectivity, would follow Mathlib);
`coeff_pos_of_lt` is also the Lean name of §4.1 of NonnegativePolynomialsAndSumsOfSquares.

**N07.** The two Tau Ceti modules cited by path only exist at `2fd255d` with the cited content:
TauCeti/Algebra/Order/Ring/Ordering/Map.lean has `Subsemiring.IsOrdering.comap` (line 64) and
`Subsemiring.IsPreordering.comap` (line 43), the pullback along a ring homomorphism of
commutative rings; TauCeti/FieldTheory/RealClosure/QuadraticExtension.lean has
`TauCeti.RealClosure.isAlgClosed_of_isQuadraticExtension` (line 63). All nine Tau Ceti paths of
the contract exist at the pin, and every Tau Ceti and Mathlib name in a code span resolves there.

**N08.** metadata.toml has only `topic = "math.AG"`. No table, no TeX, no PR number, no status
word, no code span broken across lines in the README; every Lean-like code span occurs in
`Suggested.lean`; all 45 declarations and all 30 `#check` names occur in the README. body.md:
title line in the agreed form; depends-on names only the one consumed open PR.

## Questions

**Q1.** Layer 8 at `R = ℝ` contains three statements owned on main by
NonnegativePolynomialsAndSumsOfSquares (§2.1 without the degree bounds, §4.1 verbatim, and the
negative half §3.4 inside 8.1). The owner's decision is that the `ℝ` forms stay there and the
real closed forms are here; the upstream reviewer may still count "the same result in another
form". After F04 the first Pólya statement is not a transfer corollary at all. Should §4.1 (and
§2.1) rather be generalized in their owner, leaving here only 8.1 and the Archimedean form?

**Q2.** Which form of `Suggested.lean` is to be filed: that of brief-draft.md (as in the two
roadmaps of the sibling family filed on 2026-12-07) or that of ROADMAP-LESSONS.md of the same
day (N01)?

**Q3.** The open PR RingsOfContinuousFunctions (another author) defines `IsRealIdeal` for ideals
of `C(X, ℝ)` in the sense of Gillman and Jerison (residue field `ℝ`), a different notion from
`Ideal.IsReal` here (every maximal ideal of `C(X, ℝ)` is real in the present sense). Should
body.md name it as a neighbour?

**Q4.** ROADMAP_PLANS.md says this roadmap uses the sibling draft on uniform quantifier
elimination; the draft uses RealSurfacePeriodIndex §0.5a and K3BlochGroups §5.8 instead, and
describes the sibling by content in *Scope*. Is that the intended final form, or are the
`*Needs:*` lines to change when the sibling is filed?

**Q5.** The *Beyond* section of the open PR on multivariate moment problems lists Schmüdgen's
Positivstellensatz and says the Krivine–Stengle theorem is cited, not proved. Its description
should name this roadmap once this one is filed.

## Source issues

- Pfister–Scheiderer (J. Algebra 371, 2012): not available; "§2" not verifiable (F02).
- Prasolov: section number wrong (C01). Bochnak–Coste–Roy: page of Lemma 6.4.14 (C02).
- Bochnak–Coste–Roy, Definition 6.4.10 (p. 117): the displayed formula is lost in the text
  layer; the convention `⟨⟨a⟩⟩ = ⟨1, a⟩` was confirmed from the proof of Theorem 6.4.18 ("for
  `a₁ = ⋯ = aₙ = 1`") and Corollary 6.4.13.
- Verified in the PDF text, number, printed page and content. Bochnak–Coste–Roy: Proposition
  4.1.1 (pp. 83–84), Definition 4.1.3, Theorem 4.1.4, Lemmas 4.1.5 (noetherian for minimal
  primes) and 4.1.6 (p. 84), Proposition 4.1.7 (p. 85), Corollary 4.1.8 (p. 86), Definition 4.2.1
  and Example 4.2.2 d) (p. 86), Definition 4.3.1 (p. 88), Example 4.3.3 c) (p. 89), Proposition
  4.3.4, Lemma 4.3.5, Theorem 4.3.7 (p. 89; (ii) ⇒ (iii) on p. 90), Proposition 4.4.1 (p. 91),
  Theorem 4.4.2 and Corollary 4.4.3 (i)–(iii) (p. 92), Theorem 6.1.1 (p. 103; one implication
  only, the converse is the README's), Remark 6.1.2, Theorem 6.1.3, Lemma 6.1.4, Corollary 6.1.6
  (p. 104), Example 6.1.7 a) (p. 105), Remark 6.1.10 (p. 106), Proposition 6.3.4 (p. 112),
  Proposition 6.3.6 with the form for `(4, 4)` (p. 113), Theorem 6.3.7, Definition 6.4.1, Example
  6.4.2 (p. 114), Proposition 6.4.7 (pp. 116–117; there for `n > 1` squares and characteristic
  ≠ 2), Corollary 6.4.8 (p. 117), Corollary 6.4.13 (p. 118), Theorem 6.4.17 (p. 120;
  transcendence degree exactly `n`), Theorem 6.4.18, Corollary 6.4.19, Remark 6.4.20 (p. 121).
  Marshall: §2.1 (p. 21), 2.2.1 (1)–(4) (p. 25), 2.2.2 (v), (vi) (p. 26), 5.4.4 (p. 79), 6.1.1
  (p. 87, proof to p. 88), 6.1.2 and the note (p. 88). Prestel–Delzell: 4.2.9–4.2.12 (p. 90).
  Prasolov: §7.1.1 (p. 243), Theorem 7.1.6 (p. 251), Theorem 7.1.8 (p. 253), Lemma 7.1.10 and
  proof (pp. 256–258, over `ℂ`), Theorem 7.3.4 (p. 275).

## What was checked

- **Compilation.** `scratch_poly/compile.sh` on `Suggested.lean`: 40 `sorry` warnings, no other
  message. A copy with `set_option pp.numericTypes true` and `#check` of eleven statements:
  `↑d * (↑d - (1 : R)) / (2 : R) * L` in 8.3 (no truncated subtraction), `(0 : ↥K) < c i` in 4.2,
  `f ^ ((2 : ℕ) * m)`, `(2 : F) ≠ (0 : F)`, `Algebra.trdeg R F ≤ ↑n`; no `∃ x > 0` binder and no
  big operator followed by `+ - *` outside parentheses. Definitions have bodies; no `Prop`
  stand-in; no `set_option`; `theorem` throughout. One-tactic probes: F03.
- **Statements, both ways against the README**, all 40. Degenerate cases computed or argued:
  empty families in 1.1–2.2 (`T(∅)` = sums of squares; all families and `σ` empty in 2.1: both
  sides false); the zero ring in 1.2, 1.3, 3.1, 5.1; `f = 0` and `m = 0` in 2.2; `I = ⊤` and no
  real prime in 3.2 (`sInf ∅ = ⊤`); `m = 0` and `𝔽₃` in Cassels' lemma; `n = 0, 1` in the lower
  bound; `p(F) = ⊤` in `pythagorasNumber_add_le`; `i ∈ F` and `b = 0` in 5.2; zero variables
  and empty `K(g)` in Layer 6; `p₂ = 0`, constant `p₂` and `p₂` with a double root in 7.1;
  `n = 0`, `d = 0`, odd `d` in 8.1; `n = 0`, `d = 0`, `f = 0` in 8.3. Identities of the Checks
  recomputed by hand or in Python (`polya.py`: least `N` is 9 and 39, bounds 10 and 40).
- **Generalizations beyond lean-POLY.** 7.3 in characteristic `p`: the Hilbert series
  `(1 + t)³` of a complete intersection of three conics has no term in degree 4, in every
  characteristic; and `net_charp.py` compared, for 400 random triples over `𝔽₂` and 60 over `𝔽₃`,
  "rank 15" with "no common zero over `𝔽_{p^k}`, `k ≤ 4`": no disagreement. Minimal primes without
  noetherian hypothesis, the real primes of 3.2 (Bochnak–Coste–Roy's own argument, p. 85),
  Cassels' lemma, Pfister's theorem for `trdeg ≤ n`, 4.2 for a real closed `R` that is not
  algebraic over `K`, 8.3: argued; no gap except C11.
- **Transfer steps.** K3BlochGroups §5.8 on main states: any two real closed ordered fields
  satisfy the same sentences of ordered rings with rational constants, and every ordered-field
  embedding between real closed fields is elementary, with parameters. The sentence of 7.4
  ("for all 15 coefficients: if the form is positive off the origin, there are 18 coefficients
  with the 15 coefficient identities") has no parameters and integer constants; `ℝ` and `R` carry
  the hypotheses (`IsRealClosed ℝ` is a Mathlib instance at the pin). 8.1 and the second statement
  of 8.3 likewise (the latter uses the elementary embedding `R → ℝ`). The contract in the README
  matches §5.8.
- **Local copy.** `IsArchimedeanCone` against the open PR's `Suggested.lean` at head `f5302d6`
  (lines 42, 58–61): variables `{A : Type*} [CommRing A] [Algebra ℝ A]` and the body
  `∀ a : A, ∃ c : ℝ, algebraMap ℝ A c - a ∈ Q` are identical; the docstring differs only by the
  attribution prefix. Its §1.2 (`isArchimedeanCone_iff`, for quadratic modules) and §3.2
  (`mem_of_forall_charactersOn_pos`, for quadratic modules or preprimes) exist with the content
  the README uses; §3.3 owns Putinar; its *Beyond* lists Schmüdgen's theorem.
- **Suppliers on main.** RealSurfacePeriodIndex §0.5a (statement as in the contract), §0.7;
  QuadraticFormInvariantsPartII §1.1, §1.4 (F05), §2.2, §5.1, §5.6, §6.0 (extension of
  order-preserving embeddings; the algebraic elements of a real closed extension form a real
  closure); QuadraticFormInvariants Layer 1 (isotropic regular forms are universal);
  NonnegativePolynomialsAndSumsOfSquares §1.3, §2.1, §2.2, §3.4, §4.1 and its Scope (ternary
  quartics, Artin, the Positivstellensätze and Pfister's bound are excluded there);
  Completed/RealAlgebraicGeometry (Positivstellensätze excluded).
- **Owners.** Keyword search of roadmaps on main (Positivstellensatz, real Nullstellensatz, real
  radical, Hilbert 17, ternary quartic, Pythagoras number, Artin–Lang, Cassels–Pfister,
  Schmüdgen, Wörmann, prime cone, Krivine, Stengle) and of the 383 open PR titles: no other
  owner. PadicallyClosedFields states the `p`-adic analogues.
- **Tau Ceti main (owner's rule (b)).** Searched `origin/main` by name and by content for every
  headline (`Positivstellensatz`, `realRadical`, `IsReal`, `pythagoras`, `IsSumSq` with
  `FractionRing`/`RatFunc`/`trdeg`/`pfister`, `IsOrdering ↔`, `exists_le_isOrdering`,
  `closure ({x | IsSquare x}`, `IsHomogeneous 4`, `Even (… rootMultiplicity`, Archimedean cones,
  Pólya, Schmüdgen, Cassels, Tsen–Lang, the files under `Ordering/`, `RealClosure/`,
  `Polynomial/RealClosed/`). No headline is proved verbatim. `exists_le_isOrdering` is still for
  fields on main. Nearest: the three declarations of C12. The README names nothing after the pin;
  the five post-pin items of body.md exist on main under the names given
  (`ArtinSchreier.lean` and `Relative.lean` are absent at the pin).
- **Prior formalization.** All 19 cited files exist at lean-POLY `ee86ee8` (= HEAD) and contain
  no `sorry`; `pythagorasNumber : ℕ` (Artin.lean:125), `[CharZero K]` in QuadricNet.lean,
  `tfae_nonneg` and `psdForms_eq_sosForms_iff` over real closed `R`, `polya` over `ℝ` (C10).
- **Form.** Line lengths, code spans, status words, PR numbers, tables, `*Needs:*` lines against
  contracts (C06), Checks (every owned definition has at least four, one a negative control),
  module docstring against README (C07), body.md against the head (C12).

## Response to pre-review

Fix round FIX-D, 2026-12-07. Every item was verified before it was applied. `Suggested.lean`
compiles at the pins (`scratch_poly/compile.sh`) with 34 `sorry` warnings and no other warning or
error; 8 statements are proved. Scratch: `scratch_poly/work/<Name>/fix/` (probe, `pp.numericTypes`
copy, `checks_fix.py`).

- **F01** fixed: both parentheses deleted; no filed file refers to `notes/`.
- **F02** fixed: no locator in the paper of Pfister and Scheiderer is cited anywhere; it is
  cited by title, as the origin of the method of 7.1 and 7.2. The route of 7.1 is self-contained:
  the three cases of `p₂`, the norm form (multiplicativity, reduction to a monic irreducible
  quadratic by 8.2, the least root of the discriminant of `q − s p₂`), the divisibility by `p₂`
  and explicit `h₁`, `h₂`; the identities were checked symbolically. The sentence of 7.4 that
  called that paper's proof a variant is removed. body.md says "by title".
- **F03** fixed: the four statements are proved (the reviewer's proofs compile). In addition
  `map_preorderingClosure_le` is split (N06) into the inclusion and `map_preorderingClosure`
  (surjective case), both proved, and Pfister's bound is proved from the theorem of 5.2 with the
  new lemma `pfisterForm_neg_one` (N05). A probe (`rfl`, `simp`, `decide`, `omega`, `ring`,
  `tauto`, `exact?`) on each of the 34 remaining `sorry`s closes none. The README lists the
  eight proved statements under *Conventions* and marks them "Proved API" in 1.1, 3.2 and 5.2;
  the module docstring names the 24 headline theorems.
- **F04** fixed: verified that the route of NonnegativePolynomialsAndSumsOfSquares §4.1 uses
  only ordered-field arithmetic. `coeff_pos_of_lt` is stated over every ordered field, the
  transfer route is dropped, and the Check over `ℚ` (`x² − xy + y²`, `N > 2`) is added.
  `coeff_pos_of_forall_pos` keeps its hypotheses and K3BlochGroups §5.8.
- **F05** fixed: §1.1 of QuadraticFormInvariantsPartII is on the `*Needs:*` line of 5.2, in the
  route (with the case `n = 0`) and in the contract; the corollary on products says `2 ≠ 0` for
  the roundness argument and treats characteristic `2` apart.
- **F06** fixed by taking the bound out of the Summary (it stays a prose corollary in 5.3).
- **C01**, **C02** fixed (read in the PDF text: §7.1.4 on p. 253; Lemma 6.4.14 on p. 118).
- **C03** fixed: `hn` dropped; Check for `n = 0` added.
- **C04**, **C05** fixed as proposed.
- **C06** fixed: `*Needs:*` lines of 1.2, 2.1, 4.1, 4.2, 5.1, 5.3, 6.1, 7.3, 8.2, 8.3 and the
  contracts now agree; §2.1 of NonnegativePolynomialsAndSumsOfSquares is "not consumed". The sign
  lemma was removed from the line of 7.1, whose route does not use it.
- **C07** fixed. Marshall defines `T_S`, with the finite formula, in §2.1 on p. 24 (not p. 21,
  which has the definition of a preordering, and not p. 25); README and docstrings cite p. 24.
- **C08** fixed: the three tools exist at the pins and are named; the route of 1.2 now ends with
  Mathlib's criterion.
- **C09**, **C10**, **C11**, **C12** fixed (the three declarations of C12 (i) were found on
  Tau Ceti main `92cc747`; each is a special case or one implication, so nothing is demoted).
- **C13** fixed by dropping `[Finite σ]` in Layers 2 and 4, with the reduction in *Conventions*.
- **N01** fixed, by the owner's decision on Q2: `import Mathlib` and the one Tau Ceti module that
  a statement uses; no `module` header; no closing catalogue. Eight Mathlib route lemmas are
  checked by `#check` next to their statements; Tau Ceti lemmas that occur in no statement are
  named with their files in docstrings (no import only for a `#check`); core types are not
  checked.
- **N02** fixed: relative links to the roadmaps on main, as in the sibling family.
- **N03** not changed: there is no cycle, both layers say so, and moving 8.2 would renumber a
  layer whose content the owner assigned as it is.
- **N04** fixed (7.3 is in its own section). **N05**, **N06**: see F03; the name
  `coeff_pos_of_lt` is kept (Q1).
- **N07**, **N08**: no action; the span rule holds for the new file (all code spans of the README
  that are Lean names occur in `Suggested.lean`).
- Owned definitions were searched by content at the Tau Ceti pin and in the roadmaps on main
  (generated cone: closure of squares and a family; real ideals; real radical; Pythagoras
  number): no other owner.
- **Q1, Q3, Q4, Q5**: not decided; the draft is unchanged on them. **Q2**: decided by the owner
  (N01).

## Third revision

Owner decisions on Q1 and Q3, 2026-12-07. `Suggested.lean` compiles at the pins
(`scratch_poly/compile.sh`) with 33 `sorry` warnings and no other warning or error; 8 statements
are proved. Scratch: `scratch_poly/work/<Name>/owner/` (copies of the files before the round,
`polya.py`, `compile.out`).

- **Q1** decided: Pólya's theorem with the Powers–Reznick bound, `coeff_pos_of_lt`, stated over
  every ordered field after F04, strictly generalizes NonnegativePolynomialsAndSumsOfSquares
  §4.1 under the same name and is not a transfer corollary. It is removed as a Lean-named
  target: the section `PolyaBound` of `Suggested.lean` is deleted, and the README has no bullet,
  route or Check for it. The generalization is recorded in body.md as a proposed edit to §4.1
  for its owner, with the statement that was here, verbatim, its hypotheses and the reason why
  the proof needs neither `ℝ` nor real closedness.
- Layer 8 keeps 8.1 (`forall_isSumSq_of_nonneg_iff`), 8.2 (the two statements on one variable,
  which 7.1 and 8.1 use) and 8.3, now "Pólya's theorem over Archimedean real closed fields" with
  the one statement `coeff_pos_of_forall_pos`. Its statement is unchanged. Its route consumes
  §4.1 over `ℝ` (no longer "the first statement"): embedding in `ℝ`, K3BlochGroups §5.8 for the
  positivity on the real simplex, a minimum `λ` and a bound `L`, then §4.1. The numbering of
  Layer 8 is unchanged, so no cross-reference moved.
- Places updated in the README: the last bullet of the Summary and the layer overview; the
  introduction of Layer 8; the heading, `*Needs:*` line (§4.1, not "the route of §4.1"), bullet,
  route and Checks of 8.3; *Scope* (one sentence: the theorem with the bound is §4.1 of that
  roadmap and is not a target here); the contract of NonnegativePolynomialsAndSumsOfSquares,
  which now carries the hypotheses of §4.1. The contracts of Mathlib and of K3BlochGroups still
  name 8.3, correctly.
- Checks of 8.3: the three Checks that tested the bound (`N = 10`, `40`; `0 < λ N` at `d = 0`;
  the hypothesis on `N` at `n = 0`) are replaced by Checks of the remaining statement: least
  `N = 9`, `39` for `ε = 1/10`, `1/40`; least `N = 3` for `x² − xy + y²` with both expansions;
  `d = 0`, `n ≥ 1` (`N = 0`); `n = 0` (empty simplex, a negative constant allowed, `N = 1`). The
  two negative controls stay. Numbers recomputed (`polya.py`).
- Module docstring: 23 headline theorems; Pólya's theorem is named with
  `coeff_pos_of_forall_pos` only. The docstring of that theorem names §4.1.
- **Q3** decided: body.md names RingsOfContinuousFunctions as a neighbour, in one sentence on
  the two notions of a real ideal, after the open PRs; no depends-on line. The README does not
  name it.
- Counts (body.md, notes.md): 41 Lean-named theorems, 33 admitted (23 headline, 10 supporting),
  8 proved; 4 owned definitions and 1 local copy; 8 `#check` lines. notes.md was recounted
  throughout (it had the 40 `sorry` of the first draft).
- Form: no line over 100 characters in README.md and `Suggested.lean`; every Lean-like code span
  of the README occurs in `Suggested.lean` (`coeff_pos_of_lt` occurs in neither); no reference
  to a removed statement remains.
- **Q4, Q5**: not decided; unchanged.

