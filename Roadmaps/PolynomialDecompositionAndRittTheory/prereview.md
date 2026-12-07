Pre-review of the draft `PolynomialDecompositionAndRittTheory` (README.md, Suggested.lean,
metadata.toml, body.md), 2026-12-07. Pins: Mathlib `1b1ccf4`, Tau Ceti `2fd255d`; roadmap main as
fetched (`aad422fad`); Tau Ceti main as fetched (`92cc74725f2`). Tag PR-L.

Verdict: CHANGES NEEDED

**Summary.** No false statement was found: all 48 Lean-named theorems were tried at degenerate
cases by hand and the nontrivial ones by exact computation, and every locator into a local PDF
was read. Changes are needed for four reasons, all P2. `Suggested.lean` is not in the house form
of the Addendum (module keywords, a closing `#check` catalogue of 40 lines, nine Tau Ceti imports
of which none is used by a declaration). Two Lean-named targets are not targets at the pin
(`dickson_one_one_comp_two_mul_X` is two rewrites with Mathlib lemmas; `comp_right_cancel` is three
lines from `Polynomial.comp_eq_zero_iff`), and `ritt_second` is a term from three other targets.
One step of the route of 5.2 is not the cited argument and does not work as written. There are 16
small corrections, 5 format notes and 4 questions for the owner.

## Findings

1. **F01** (P2) `Suggested.lean` is not in the house form; its Tau Ceti imports serve only `#check`

   Suggested.lean:1–27 opens with `module` and `public import` of individual Mathlib modules,
   line 54 is `@[expose] public section`, and lines 624–664 are a closing catalogue "Supplier
   declarations named in the README" (announced in the docstring, lines 45–46). The Addendum
   requires first line `import Mathlib`, then the Tau Ceti modules used, no `module` /
   `public import` / `@[expose] public section`, a short `#check` block only for declarations
   whose exact form a statement or route depends on, and no Tau Ceti import that is there only
   for a `#check`. No declaration of the file uses any of the nine imported Tau Ceti modules
   (`TauCeti.Algebra.Polynomial.Decomposition`, `TauCeti.Algebra.Polynomial.Dickson`,
   `TauCeti.RingTheory.Polynomial.Dickson`, `TauCeti.FieldTheory.RatFunc.Substitution`,
   `TauCeti.FieldTheory.GaloisGroups.Blocks`, `...MultipleTransitivity`, and the three
   `FunctionField` modules): they are reached only by the `#check` lines.

   Evidence that the change is safe: the file with `import Mathlib`, the module keywords removed
   and `public section` deleted compiles at the pins with the same 47 `sorry` warnings and
   nothing else (scratch `Probe1.lean`, `probe1.log`).

   Smallest fix: house header; drop the Tau Ceti imports and name those suppliers in prose (README
   contracts and docstrings); keep at most a short `--`-commented `#check` block of Mathlib names
   whose form the statements depend on (`RatFunc.Luroth.eq_adjoin_generator`,
   `RatFunc.finrank_eq_max_natDegree`, `Polynomial.dickson_one_one_eq_chebyshev_C`,
   `Polynomial.Chebyshev.C_comp_two_mul_X`, `Polynomial.comp_eq_zero_iff`). Then recheck the rule
   "every README Lean-like code span occurs in Suggested.lean" for the Tau Ceti names (they must
   become prose with a path), and rewrite body.md's Compilation paragraph ("imports individual
   Mathlib modules and the Tau Ceti modules for …").

2. **F02** (P2) `dickson_one_one_comp_two_mul_X` is Mathlib at the pin; `comp_right_cancel` is a
   three-line corollary; `ritt_second` is a term from other targets

   (a) Suggested.lean:248 (README 4.1, line 277; Scope, line 789; body.md summary "`Dₙ(2x, 1) =
   2Tₙ(x)` over every commutative ring"). At the pin
   `rw [dickson_one_one_eq_chebyshev_C, Chebyshev.C_comp_two_mul_X]` closes it
   (Mathlib/RingTheory/Polynomial/Dickson.lean:142, Mathlib/RingTheory/Polynomial/Chebyshev.lean:576;
   compiled in scratch `Probe3.lean`; lean-POLY proves it the same way,
   POLY/Composition/Dickson.lean:234–236). The README route ("both sides satisfy the recurrence …
   avoids `[Invertible 2]`") overlooks `Chebyshev.C`. By the no-duplication rule it is not a
   target: prove it in the file as API or drop it, and remove the ownership claim from Scope and
   body.md.

   (b) Suggested.lean:94 `comp_right_cancel`: Mathlib has `Polynomial.comp_eq_zero_iff`; the proof
   is `rcases comp_eq_zero_iff.mp (show (p - q).comp h = 0 by rw [sub_comp, hpq, sub_self])`,
   then `sub_eq_zero.mp` in the first case and `natDegree_C` against `hh` in the second (compiled
   in `Probe3.lean`). The README route (line 105 ff.) uses the degree product instead and the
   Mathlib contract does not list `comp_eq_zero_iff`. Prove it (proved API), list the lemma.

   (c) Suggested.lean:333 `ritt_second` elaborates as a term from `isRittSolution_of_map`,
   `IsRittSolution.of_comp_eq_of_isAlgClosed` and `IsRittSolution.comp_eq` with
   `AlgebraicClosure F` (compiled in `Probe3.lean`). Prove it in the file; it stays a headline.

   The one-tactic probes otherwise found nothing: no `sorry` closes by `rfl`, `simp`, `decide`,
   `omega` or `ring1` (`Probe1`), and `exact?` gave no hit (`Probe2`; about 15 statements ran
   into the heartbeat limit and are inconclusive). After (a)–(c) the counts of body.md (48 / 47)
   and of the docstring change.

3. **F03** (P2) Route of 5.2: "the normal form for `(G, A)` follows by right cancellation (1.1)
   and rigidity (4.3)" is not Schinzel's step and does not follow

   README line 426, in a route announced as Schinzel's. After Lemmas 12–20 give normal forms for
   `H`, `B` and a pair `(G*, A*)` with `G* ∘ A* = H ∘ B`, one must pass from `G ∘ A = G* ∘ A*` to
   the quadruple. Right cancellation cancels a common right factor; here neither the left nor the
   right factors agree. Schinzel (proof of Theorem 8, pp. 49–50) argues that `k(A, B) = k(t) =
   k(A*, B*)`, so the two parametrizations of the curve `G(y) = H(x)` differ by a Möbius map, which
   is linear because `A` is a polynomial; lean-POLY isolates exactly this as
   `exists_linear_of_comp_eq_of_comp_eq` (POLY/Composition/RittWildDickson.lean:52, hypotheses
   `B′ ≠ 0`, coprime degrees, `deg G = deg B`). Smallest fix: replace the sentence by this step
   (uniqueness of the parametrization: irreducibility of `G(y) − H(x)` from 5.1 and Lüroth,
   `F(A, B) = F(x)`), with the locator pp. 49–50, and add 2.1 to the *Needs* line.

## Small corrections (non-blocking)

1. **C01** Redundant hypotheses in `engstrom` (Suggested.lean:184–187): `hG`, `hH` and
   `0 < P.natDegree` follow from the hypothesis on `P` (a constant `P` cannot be `A ∘ G` with the
   stated degree relation). Drop them or say why they are kept.

2. **C02** `mem_adjoin_polynomial_iff` (Suggested.lean:138): `hf : 0 < f.natDegree` is not needed;
   for constant `f` both sides say that `p` is constant. Drop it or name it as a convenience.

3. **C03** `isRittSolution_of_map` (Suggested.lean:307): the hypothesis `h : G.comp A = H.comp B`
   follows from the mapped solution (`IsRittSolution.comp_eq` and injectivity of `Polynomial.map`),
   and `[IsAlgClosed L]` is removable (embed `L` in its algebraic closure). Likewise
   `exists_eq_dickson_of_sub_C_mul_sub_C_eq` (line 262) holds without `[IsAlgClosed F]`: the sign
   `ε = ±1` lies in `F`.

4. **C04** `ritt_second_counterexample` (Suggested.lean:341): `hp : p.Prime` follows from
   `[CharP F p]` and `5 ≤ p` over a field. `kozenLandau_eq_some_iff` (line 614): `hf : f.Monic` is
   implied on both sides (`IsNormalDecomposition` makes `f` monic; lean-POLY carries it too).

5. **C05** Sharpness route of 5.2 (README lines 429–433): "comparing the coefficients of
   `x^(p−3)`, `x^(p−5)`" fails for `p = 5`, where `x^(p−5)` is the constant term and is absorbed
   by `c`. Correct argument: the coefficient of `x^(p−2)` forces the translation to vanish
   (`p − 1 ≠ 0` in `F`), and then `λ D_{p−1}(αx, a)` is even, so it has no term in `x`. The
   statement is right: brute force over `𝔽₅`, `𝔽₇` finds no representation of either form.

6. **C06** README line 502: "the case `F = K`, `φ = id`, which is Prasolov's statement". Prasolov
   Theorem 3.4.4 (p. 103) has no hypothesis `deg ≥ 2` and no sign condition; its second form is
   "`±T_m` and `±T_n`". The printed statement fails for commuting translations and for
   `(T₂, −T₂)` (the README's own Check). Say that the roadmap adds the degree hypothesis and the
   condition `σ^(n−1) = τ^(m−1)`.

7. **C07** Fried (README line 672, Suggested.lean `fried`): Schinzel's Theorem 10 (p. 52) is for
   `f` tame in the sense of his Definition 4; the roadmap states the sufficient condition
   `char F = 0` or `char F > n`. Say so in the bullet (the source's hypothesis is weaker).

8. **C08** Rigidity (README line 315): Lemma 5 is stated on p. 28 and proved on pp. 28–29; the
   roadmap's conclusion `c = aⁿ` in every case is a regrouping of the printed conclusion (true:
   brute force over `𝔽₇`, `𝔽₁₁`, `n = 2..6`, no violation). Say "in the form".

9. **C09** README lines 221–224, Schinzel's Example 3 (p. 21): the print reads
   `α² − α + 1 = 0`, `α ∈ 𝔽₄`; both the relation and the field are wrong (over `𝔽₄` the composite
   has coefficients `(1, 0, 1)`, not `x⁴ + x² + x`; the correct data are `c³ + c + 1 = 0` in
   `𝔽₈`). The README corrects the field only; record the relation as a second misprint.

10. **C10** Check of 6.1 `Tₚ = x^p` over `𝔽ₚ` credited to Prasolov: the Corollary of Theorem 3.4.2
    (p. 102) prints `T_p ≡ T_1 (mod p)`; `x^p` is the intermediate congruence of its proof. Cite it
    as such.

11. **C11** Scope does not name pinned neighbours found by content:
    `TauCeti/GroupTheory/Perm/Jordan.lean` and `TauCeti/GroupTheory/Perm/MultipleTransitivity.lean`
    (primitive groups containing a cycle; relevant to 7.3),
    `TauCeti/Algebra/Polynomial/CriticalValues.lean` (`Polynomial.criticalValues`; relevant to
    "two critical values" in 7.2) and `TauCeti/FieldTheory/RatFunc/Transcendental.lean` (lines 292,
    322: the polynomial `q.map (algebraMap k (RatFunc k)) - C RatFunc.X`, its separability and
    finite-dimensionality: the content of `monodromyPoly` and of the prose corollary of 7.2). Use
    or delimit them.

12. **C12** `nextCoeff_comp` (Suggested.lean:104) drops lean-POLY's hypothesis `1 ≤ A.natDegree`
    (POLY/Composition/CommutingCenter.lean:67). The general form is true (300 random pairs with
    `deg A = 0`, no failure: both sides vanish); the README should say the case is included.

13. **C13** body.md, "Related Tau Ceti work after the pin": on Tau Ceti main the module
    `TauCeti/Algebra/Polynomial/Dickson.lean` no longer exists and the evaluation lemma is
    `Polynomial.dickson_one_eval_add` in `TauCeti/RingTheory/Polynomial/Dickson.lean`. The body
    cites the pinned path as a supplier and says nothing of the move. The rest of the paragraph
    agrees with a search of main (no decomposition, Ritt, Schur or Burnside-prime-degree module).

14. **C14** "Prior formalization" (README line 893, body.md): "proves without `sorry` the whole
    roadmap in other forms" overstates. Not in lean-POLY under any form found:
    `irreducible_map_C_sub_C`, `eq_of_comp_comm_of_natDegree_eq_two`, `indecomposable_comp_iff`,
    the reverse directions of the two monodromy criteria and of `ritt_commuting_map`; in a
    narrower form: `eq_of_dickson_one_one_comp_add_C_eq`, `exists_eq_dickson_of_sub_C_mul_sub_C_eq`,
    `exists_X_mul_sq_eq_dickson` (POLY: separable, positive degree), `isRittSolution_of_map`
    (POLY: two special cases), `exists_dickson_of_rootMultiplicity` (POLY: `char = 0` or `> n`;
    the roadmap has Schinzel's hypotheses, Lemma 3, p. 54). All were checked here by hand or
    computation (Pell: `d = 0..7`, both orderings; quadratic commutant: at most one commuting
    polynomial of each degree 1..3 for every quadratic over `𝔽₃`, `𝔽₅`, `𝔽₇`, and four quadratics
    commuting with `x²` over `𝔽₂`, so `2 ≠ 0` is needed). Say "most of".

15. **C15** body.md and the docstring call all 48 theorems "headlines" ("48 Lean-named headline
    theorems", "47 of its 48 headline theorems", Suggested.lean:33). The Addendum forbids this:
    `natDegree_compList`, `comp_right_cancel`, `nextCoeff_comp`, `separatedDifference_comp`,
    `powRootApprox_spec` and the like are API.

16. **C16** README contract "From Mathlib" lacks `Polynomial.comp_eq_zero_iff`,
    `Polynomial.dickson_one_one_eq_chebyshev_C` and `Polynomial.Chebyshev.C_comp_two_mul_X` (see
    F02).

## Format notes (non-blocking)

1. **N01** Checks that name no concrete instance and value (Addendum: "Checks name their concrete
   instance and value in the README itself"): README lines 112 ("200 random lists"), 118 ("300
   random pairs"), 386 ("50 random `P`"), 561, 563, 731, 769, and the "(brute force)" clauses at
   117, 171, 222, 256, 481. Replace each by one explicit instance with its value.

2. **N02** Checks per owned definition: `RittMove` has two bullets, the first with two facts
   (lines 251–252); `IsConjugate` and `IsCompleteDecomposition` have no Check that names them with
   an instance and a negative control; the `monodromyPoly` Checks (lines 619–627) are qualitative.
   Several bullets carry two facts (lines 112–113, 116–117).

3. **N03** *Needs* lines: 5.2 uses 2.1 after F03; 7.4 uses Lemma 2 (p. 53) and 3.1; check each
   route against its *Needs* line once the routes are final.

4. **N04** body.md has 23 lines over 100 characters. Filed bodies of the sibling family are
   unwrapped too, so this is only to be confirmed against the owner's convention.

5. **N05** README lines ≤ 100, no odd backtick count on any line, no TeX, no status words, no PR
   numbers, no reference to notes: nothing to report. `metadata.toml` is `topic = "math.AC"` only.

## Questions for the owner

- ArithmeticDynamics §6.25 on main says that the polynomial decomposition and exceptional-factor
  classification of Bilu–Tichy §§4–9 is "owned here", and §6.23 needs "the polynomial-decomposition
  construction in this layer". Is the border with Layers 1–5 of this draft (Ritt's two theorems
  owned here, the Bilu–Tichy standard pairs there) acceptable to that roadmap's owner as Scope
  states it?
- No roadmap on main (933 directories) and none of the 386 open PRs owns Schur's theorem on a
  regular cyclic subgroup or Burnside's theorem in prime degree, so by the family plan they stay
  here. Should Burnside's conclusion use the affine group of PrimitiveGroupSocles (Layer 3) or the
  pinned `TauCeti/GroupTheory/SpecificGroups/Affine` instead of an explicit `e : α ≃ ZMod p`?
- Should `monodromyPoly` reuse the form of `TauCeti/FieldTheory/RatFunc/Transcendental.lean`
  (C11) instead of a new definition?
- Zannier's normal forms: the draft follows Schinzel's exposition and gives Zannier no locator
  (correct, the paper is not in References). Is the credit line sufficient?

## Source issues

- Schinzel, Example 3, p. 21: misprint in both the relation and the field (C09).
- Prasolov, Theorem 3.4.4, p. 103: no degree hypothesis and no sign condition (C06).
- Schinzel's own counterexample to Theorem 8 without the derivative hypothesis is Example 1, p. 50
  (`x^π ∘ (x^r + a)`); the draft uses its own example, which is fine but should not be read as the
  source's.

## What was checked

- Compilation at the pins with `scratch_poly/compile.sh`: 47 `sorry` warnings only; with
  `pp.numericTypes`: all casts in the intended types, no `ℕ`-typed `∃ x > 0`, big operators
  correctly delimited. Definitions have real bodies; no `Prop`-field stand-ins.
- One-tactic probes on every `sorry` (`rfl`, `simp`, `decide`, `omega`, `ring1`, `exact?`), and
  three direct proofs (F02).
- All 48 statements at degenerate cases (degree 0, 1, 2; zero and constant polynomials; trivial
  ring; `r = 0`, `r = 1`; `n = 0`; characteristics 2, 3, 5, 7; `p = 2` and card ≤ 1 in the group
  statements). Exact computation: `kozenLandau` in the literal Lean form (Exercise 20.3(v) both
  answers, the `𝔽₂` control, `r = 1`, `x⁴ + x`); Pell; rigidity; the counterexample of 5.2;
  quadratic commutants; `n = 7` over `𝔽₇`; the groups `⟨c, s⟩`: 3, 5, 9, 8 groups in `S₄`, `S₅`,
  `S₆`, `S₇`, every primitive one of composite degree doubly transitive, every one of prime degree
  doubly transitive or affine (scratch `chk1.py`–`chk4.py`, `chk3.out`).
- Locators, each read in the PDF: Schinzel §1.2–§1.5 and Appendix C (Theorems 4–8, 10, Lemmas,
  Examples, Corollaries as cited, pp. 16–57, 496); Rivlin Theorems 4.1–4.4, pp. 193–197; Prasolov
  3.4.2–3.4.4, pp. 102–103; Lidl–Niederreiter (7.6), (7.7), p. 355, Theorem 7.16, p. 356; von zur
  Gathen–Gerhard p. 576, Notes 20.1 p. 580, Exercise 20.3 p. 581, Algorithm 20.4 pp. 581–582.
  Deviations are C06–C10. Zannier, Dorey–Whaples, Müller, Zieve, Wielandt carry no locator.
- Owners: roadmaps on main by keyword and content; 386 open PRs by title and body (GitHub API);
  ArithmeticDynamics §§6.23, 6.25, AlgebraicCurves §§7.2, 7.4, PrimitiveGroupSocles §5,
  CurvesOverFiniteFields §1.4, BelyiMaps, ClassicalArithmeticCompletion exist with the cited
  content. Every Tau Ceti and Mathlib name and path cited exists at the pins. Tau Ceti main
  searched for duplicates of the targets (C13).

**Not verified.** The `exact?` probe timed out on about 15 statements. Sources without a local
PDF were not read. The routes of Layers 5 and 7 were read against Schinzel but not re-derived in
full.

## Response to pre-review

Each item was verified against the sources, the pins and lean-POLY before it was acted on.

- **F01** fixed. `Suggested.lean` begins with `import Mathlib`, has no `module`, `public import`
  or `@[expose] public section`, and imports no Tau Ceti module (no declaration uses one). The
  Tau Ceti suppliers are named with their paths in the module docstring and the README; the
  closing `#check` block, under a plain `--` comment, pins eight Mathlib lemmas of the routes.
- **F02** fixed. `comp_right_cancel` and `dickson_one_one_comp_two_mul_X` are proved (API, with
  `natDegree_compList`). `ritt_second` is proved in the file from `IsRittSolution.comp_eq`,
  `IsRittSolution.of_comp_eq_of_isAlgClosed` and `isRittSolution_of_map`, and the README and the
  docstring say so. The module docstring names 16 headline theorems and no longer calls every
  theorem a headline. The one-tactic probe was rerun on every remaining `sorry`: `rfl`, `simp`,
  `decide`, `omega` and `ring1` close none; `exact?` closes none and reached its heartbeat limit
  on 12.
- **F03** fixed. The route of 5.2 is Schinzel's Lemmas 7–20 and proof of Theorem 8 carried out
  on the parametrization `t ↦ (B(t), A(t))`, as lean-POLY does: derivatives, fibres (through
  5.1 and the resultant), a fibre with one point, the count of the roots of `B′`, the
  exceptional shape, a power fibre, and the uniqueness of the parametrization. Every step is
  owned by Mathlib, by a section of this roadmap or by ArithmeticDynamics §6.25; no step uses
  the function-field genus theory, which Scope names as the source's language only.
- **C01** fixed: `engstrom` drops the hypotheses that the existence of `P` with `deg P ≠ 0` in
  `F` implies (checked for constant `G`).
- **C02** fixed: `mem_adjoin_polynomial_iff` holds for constant `f` too.
- **C03** fixed: `isRittSolution_of_map` is stated for any field homomorphism, without
  `IsAlgClosed L` and without the equation (it follows from the normal form); the Pell equation
  is stated over any field with `2 ≠ 0` (checked over `𝔽₃`, `𝔽₅`, `𝔽₇`).
- **C04** fixed: `kozenLandau_eq_some_iff` drops `f.Monic` (both sides force it; non-monic
  control added) and `ritt_second_counterexample` drops `p.Prime` (implied by `CharP F p`).
- **C05** fixed: the sharpness route compares the coefficient of `x^(p−2)` and uses the evenness
  of the Dickson polynomial of even degree; checked for `p = 5, 7`, with `p = 3` as control.
- **C06** fixed, with a nuance: the printed theorem is the forward direction only, so
  `(T₂, −T₂)` is not a counterexample to it; the README now says which hypotheses it adds.
- **C07** fixed: the source's hypothesis is tameness (Definition 4); the roadmap uses the
  sufficient condition of Corollary 1.
- **C08**, **C09**, **C10** fixed: locators and the two misprints of Example 3, stated as source
  corrections.
- **C11** fixed: Scope names the pinned neighbours (critical values, `f(Y) − t` over `F(t)`, the
  one-dimensional affine group, Jordan's theorem, long cycles) and FiniteTwoTransitiveGroups.
- **C12** fixed: the docstring and the README say that constant `A` is included.
- **C13** fixed in body.md.
- **C14** fixed: "most of the roadmap", with the list of what lean-POLY lacks or has narrower.
- **C15** fixed: 48 theorems, 44 admitted targets, 16 headlines, 4 proved.
- **C16** fixed: the Mathlib contract lists the lemmas the proofs and routes use.
- **N01**, **N02**, **N03** fixed: each Check names its instance and value; `RittMove`,
  `IsConjugate`, `IsCompleteDecomposition` and `monodromyPoly` have instance Checks with a
  negative control; *Needs* lines follow the final routes.
- **N04** not changed: body.md is unwrapped, as the filed bodies of the sibling family are.
- **N05** nothing to do. The README spans `IntermediateField.adjoin`, `Polynomial.Chebyshev.T`,
  `Polynomial.divByMonic`, `Polynomial.modByMonic` and `Polynomial.reverse` name Mathlib
  definitions that the statements use through `open Polynomial` or notation; they are not
  pinned again.
- **Source issues**: the sharpness bullet says that its example is the roadmap's and cites
  Schinzel's Example 1, p. 50.
- **Questions for the owner**: not decided, draft unchanged: the border with ArithmeticDynamics
  §§6.23, 6.25; the form of Burnside's conclusion (the pinned module is
  `TauCeti/GroupTheory/SpecificGroups/Affine/Basic.lean`); `monodromyPoly` against the form in
  `TauCeti/FieldTheory/RatFunc/Transcendental.lean`; the credit line for Zannier.

## Verification of dropped hypotheses

The six statements of C01–C04 whose hypotheses are weaker than those of the lean-POLY
declarations were checked independently. Each statement, copied verbatim from `Suggested.lean`
(`stmtdiff.py` compares the texts; `defdiff.py` compares the five owned definitions involved,
`IsRittSolution`, `IsNormalDecomposition`, `adicDigit`, `powRootApprox`, `kozenLandau`, with
lean-POLY's: identical), is proved in Lean in the lean-POLY environment from the lean-POLY
theorems, without `sorry`; `#print axioms` gives `propext`, `Classical.choice`, `Quot.sound` for
all six. The files are `Reduce.lean` and `Pell.lean` in
`/ufs/braams/TauCetiRoadmap/scratch_poly/work/PolynomialDecompositionAndRittTheory/verify/`,
checked with `lake env lean` from `~/lean-POLY` (nothing built, nothing written there). All six
drops are justified; no hypothesis is restored, and `Suggested.lean`, `README.md` and `body.md`
are unchanged.

- **`engstrom`** (`POLY.RatFunc.engstrom`). Dropped: `0 < G.natDegree`, `0 < H.natDegree` and
  `0 < P.natDegree`. Derivation: `(P.natDegree : F) ≠ 0` gives `P.natDegree ≠ 0`, since the cast
  of `0` is `0`; if `G.natDegree = 0` then `F(G) = ⊥` (`IntermediateField.adjoin_simple_eq_bot_iff`
  with `POLY.RatFunc.mem_bot_iff_natDegree_eq_zero`), so `P ∈ F(G)` makes `P` constant, a
  contradiction; the same for `H`. This covers `G = 0`. Verdict: justified (Lean reduction).
- **`mem_adjoin_polynomial_iff`** (`POLY.RatFunc.mem_adjoin_polynomial_iff`). Dropped:
  `0 < f.natDegree`. Derivation for `f = C c` (including `f = 0`): `F(f) = ⊥`, so the left side
  says `p.natDegree = 0`; on the right `g.comp (C c) = C (g.eval c)` is constant, and a constant
  `p = C a` is `(C a).comp f`. Verdict: justified (Lean reduction).
- **`isRittSolution_of_map`** (`POLY.Polynomial.isRittSolution_of_map_of_X_pow` and
  `POLY.Polynomial.isRittSolution_of_map_of_dickson`, assembled in
  `POLY.Polynomial.IsRittSolution.of_comp_eq` for `L = AlgebraicClosure F`). Dropped: the
  equation `G.comp A = H.comp B` and algebraic closedness of `L`. Derivation: the hypothesis over
  `L` gives the mapped equation by `POLY.Polynomial.IsRittSolution.comp_eq`, and
  `Polynomial.map_injective` for the field homomorphism `φ` gives it over `F`; the two descent
  lemmas of lean-POLY are stated for every field homomorphism and use nothing else of `L`; their
  side conditions `0 < m`, `3 ≤ m`, `1 ≤ n` follow from `1 < n < m`. The hypotheses `hcop`, `hG`,
  `hA`, `hH` are not used. Verdict: justified (Lean reduction).
- **The Pell lemma `exists_eq_dickson_of_sub_C_mul_sub_C_eq`**
  (`POLY.Polynomial.eq_C_mul_dickson_of_sq_sub_mul_sq`, which has `IsAlgClosed`, `n ≠ 0`,
  `P.natDegree = n` and `R.natDegree ≤ n - 1`). Dropped: algebraic closedness. Derivation: for
  `Q.natDegree = 0` the left side is constant and the right side is `0` or of degree at least
  `2`, so `S = 0` and `Q` is `C q₁` or `C q₂`; `D₀ = 2` gives the formula with `ε = 1` or
  `ε = -1`, over every field. For `Q.natDegree = n ≠ 0`, with `d = (q₁ - q₂)/2`,
  `l = (ξ₁ - ξ₂)/4`, `c`, `b` the two means and `q = l x + b`, the polynomials
  `P = (2/d) (Q - c) ∘ q` and `R = (2l/d) S ∘ q` satisfy `P² - (x² - 4) R² = 4` with
  `deg P = n` and `deg R = n - 1` (degrees of the hypothesis), so over `AlgebraicClosure F` the
  lean-POLY lemma gives `P = ε Dₙ` with `ε² = 1`, hence `ε = ±1`, which lies in `F`; both sides
  of the conclusion are images of polynomials over `F` (`Polynomial.map_dickson`), and
  `Polynomial.map_injective` descends the identity. No condition on `char F` and `n` enters.
  Computation (`pell.py`, exhaustive over all `Q` of degree at most the bound and all
  `q₁ ≠ q₂`, `ξ₁ ≠ ξ₂` for which the quotient is a square): `𝔽₃` to degree 6 (504 instances),
  `𝔽₅` to degree 5 (4800), `𝔽₇` to degree 4 (17640), `𝔽₉` to degree 3 (41472), `𝔽₂₅` to
  degree 2 (2160000); no failure, with the degrees `3` over `𝔽₃`, `𝔽₉` and `5` over `𝔽₅`
  divisible by the characteristic and the constant case included. Verdict: justified (Lean
  reduction, and computation).
- **`kozenLandau_eq_some_iff`** (`POLY.Polynomial.kozenLandau_eq_some_iff`). Dropped:
  `f.Monic`. Derivation: the forward direction never used it
  (`POLY.Polynomial.isNormalDecomposition_of_kozenLandau_eq_some`, by unfolding the `if`). For
  the reverse direction a normal decomposition makes `f` monic: over the zero ring every
  polynomial is monic; over a nontrivial ring `h` is nonconstant
  (`POLY.Polynomial.IsNormalDecomposition.one_le_natDegree`: a monic constant is `1`, and
  `h(0) = 0`), so `Polynomial.Monic.comp` applies. For non-monic `f` both sides are false,
  whatever the junk values of the division and of `Ring.inverse`. Verdict: justified (Lean
  reduction).
- **`ritt_second_counterexample`** (`POLY.Polynomial.ritt_second_counterexample`). Dropped:
  `p.Prime`. Derivation: `CharP.char_is_prime_or_zero F p` for the field `F`, and `5 ≤ p`
  excludes `p = 0`. Verdict: justified (Lean reduction).

For the five statements other than the Pell lemma no separate search by computation was run: the
Lean reductions are complete proofs, and in each case the content of the dropped hypothesis is a
degenerate case decided by the derivation above. `Suggested.lean` was recompiled unchanged at the
roadmap pins: 44 `sorry` warnings, no other warning, no error, no line over 100 characters.

## Sync with POLY

The draft was compared, statement by statement, with `POLY/Composition` of lean-POLY at commit
`41d413c` (the same files at `be3d095`).

- **Changed statement.** `isRittSolution_of_map`: the hypotheses `hcop`, `hG`, `hA`, `hH` are
  dropped, as in `POLY.Polynomial.isRittSolution_of_map`; the proof of `ritt_second` in
  `Suggested.lean` is adjusted. README 5.1: the bullet states the remaining hypotheses and says
  what is not assumed; the route says that coprimality does not enter and that the statement
  goes beyond the source there; a Check at the non-coprime degrees `m = 4`, `n = 2` is added
  (`notes/check_sync.py`). The hypothesis `hB` is kept, in agreement with lean-POLY, although a
  normal form of the images with `G′ ≠ 0` gives `deg B = m` as well.
- **Already in step.** `mem_adjoin_polynomial_iff`, `engstrom`,
  `exists_eq_dickson_of_sub_C_mul_sub_C_eq`, `ritt_second_counterexample` and
  `kozenLandau_eq_some_iff` had the weaker hypotheses before; lean-POLY now has the same
  statements. The route of the Pell equation names the base change to `AlgebraicClosure F` with
  `Polynomial.map_dickson`; `AlgebraicClosure` is added to the *Needs* lines of 4.3 and 5.2 and
  to the Mathlib contracts.
- **Sentences about lean-POLY.** *Prior formalization* cites `41d413c`. Removed from the list
  of narrower forms: Engstrom's theorem, membership, correctness of the procedure, the Pell
  equation and descent, which lean-POLY has as stated here. Added to it, because the earlier
  text was incomplete or wrong: the cycle at infinity (algebraically closed field, stated by
  powers of one element), the prime-degree case (with the fixed-point hypothesis) and
  normalization (lean-POLY has it for monic `f`; the file list said it was absent). `body.md`
  follows.
- **Remaining differences**, all with the draft more general than lean-POLY or absent from it:
  linear invariance (iff), the next coefficient (constant `A`), rigidity, the
  characteristic-`2` identity, the cycle at infinity, the two monodromy criteria (iff), two
  critical values, the prime-degree case, Ritt's classification (iff), Schur and Burnside
  (any finite set), normalization (non-monic `f`), the irreducibility of `G(y) − H(x)` and the
  quadratic uniqueness.
- **Probe and compilation.** On the changed statement none of `rfl`, `simp`, `decide`, `omega`,
  `ring1`, `exact?`, `simp_all`, `aesop` closes the goal. `Suggested.lean` compiles at the
  roadmap pins: 44 `sorry` warnings, no other warning, no error; no line over 100 characters.
  Counts unchanged: 48 theorems, 44 admitted, 3 proved API, `ritt_second` assembled, 16 owned
  definitions, 8 `#check` lines.

