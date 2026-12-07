# Pre-review: UniformQuantifierEliminationForRealClosedFields (PR-C)

Independent pre-review of the draft (README.md, Suggested.lean, metadata.toml, body.md) at the
submission pins Mathlib `1b1ccf4`, Tau Ceti `2fd255d`; roadmap main as fetched (`0a366a04c`),
384 open pull requests, Tau Ceti main `92cc7472`.

## Verdict

CHANGES NEEDED.

## Summary

No false or vacuous statement was found: all 45 admitted theorems and the instance were tried at
degenerate cases, and 1.1, 1.2 and 3.1 were tested numerically. `Suggested.lean` compiles at the
pins with 45 `sorry` warnings and nothing else. All source locators were read in the PDFs; one
is wrong (C04). Three things need repair before filing. The boundary with K3BlochGroups §5.8,
which the owner decided to keep, is drawn in *Scope* but not in the sections that touch it, and
one sentence of 5.4 claims the uniform first-order theorem as a consequence (F01). The route of
6.1 and 6.2 passes through `ULift` and needs two facts that neither pin has and that the roadmap
does not own (F02). Two targets have a counterpart over one field at the pin that the sections do
not name (F03).

## Findings

### F01 (P2). The boundary with K3BlochGroups §5.8 is not drawn where the text crosses it

K3BlochGroups §5.8 on main (README line 1934) owns quantifier elimination for the first-order
theory of real closed ordered fields, completeness (same sentences with rational constants) and
model completeness (every ordered-field embedding is elementary, with parameters). The *Scope*
bullet (README 652–659) describes this correctly. The following places do not agree with it.

- README 491–494 (5.4): "the uniform form is 4.2 together with Tau Ceti's translations between
  quantifier-free formulas and sign conditions". The uniform form of the two preceding sentences
  is first-order quantifier elimination for the theory, which is the theorem §5.8 owns. The
  section does not name K3BlochGroups at all.
- README 43 and 656–657: "No first-order formula is stated here" and "This roadmap states no
  first-order formula". Section 5.4 states, in prose, that definable sets are semialgebraic and
  that every formula with parameters is equivalent to a quantifier-free one. The sentence is true
  of `Suggested.lean` only.
- README 657–658: "Its 4.2, 6.1 and 6.2 are the polynomial forms of the same results". 4.2 is
  equivalent to quantifier elimination. 6.1 and 6.2 are not equivalent forms: they are the cases
  of model completeness and completeness for existential formulas `∃ y, Φ(sign p(y))`.
- README 508–513 and 537–539: 6.1 and 6.2 cite as their sources Bochnak–Coste–Roy Proposition
  5.2.3 (p. 99), Basu–Pollack–Roy Theorem 2.80 and Theorem 2.81 (p. 70). All three are statements
  about arbitrary first-order sentences (read on the pages), that is, the theorems of §5.8. The
  sections do not say that the targets are their existential cases and do not name §5.8.
- README 43–45 (Summary) lists completeness and model completeness for §5.8 but not quantifier
  elimination.
- README 645–646 (*Downstream consumers*): "RealSurfacePeriodIndex §0.5a ... its transfer step is
  6.1". Step 3 of that section cites K3BlochGroups §5.8 for the transfer (its README line 196),
  as README 659 itself says. It is not a consumer of 6.1. body.md repeats the claim.

Smallest fix. In 5.4 replace the last sentence of the first paragraph by a sentence naming
K3BlochGroups §5.8 as the owner of quantifier elimination for the theory, and say that 4.2 is its
polynomial form. In 6.1 and 6.2 write "the case of existential formulas of" before the three
first-order locators, and add one sentence each naming §5.8 as the owner of the full statement.
In the Summary and *Scope* write "no target with a Lean name is a first-order statement; 5.4
records the fixed-field consequences in prose", list quantifier elimination with completeness and
model completeness, and replace "polynomial forms of the same results" by the exact relation.
Move RealSurfacePeriodIndex from *Downstream consumers* to a remark that its step 3 has the
content of 6.1 and cites §5.8. In body.md add one sentence saying why both stay: the algebraic
route gives the instance and the extension of sets, and 6.1–6.2 are needed by 6.3–6.4.

### F02 (P2). The route of 6.1 and 6.2 rests on two facts about `ULift` that have no owner

README 523–524 and 543: "pass to `ULift` of both fields into a common universe; `ULift` of an
ordered real closed field is again one". At the pins `Field (ULift R)` and `LinearOrder (ULift R)`
exist, but `IsStrictOrderedRing (ULift R)` and `IsRealClosed (ULift R)` do not: `#synth` fails for
both in `scratch_poly/work/prereview/<Name>/V.lean`, and `grep` finds neither in Mathlib
`1b1ccf4` nor in Tau Ceti `2fd255d`. lean-POLY proves both as private lemmas
(POLY/Semialgebraic/UniformQE.lean 183–200). 6.3 and 6.4 depend on 6.1, so the whole of Layer 6
passes through this step.

Smallest fix. Own the step: a prose target in 6.1 with its route (the order through
`ULift.down`; real closedness transported along `ULift.ringEquiv`, squares and odd-degree roots),
or two short lemmas with Lean names. Add `ULift.ringEquiv` to the Mathlib contract.

### F03 (P2). Two targets have a fixed-field counterpart at the pin that the sections do not name

- 5.3. `TauCeti.IsSemialgebraic.closure`, `.interior` and `.frontier` exist at the pin for `ℝ`
  (TauCeti/Geometry/RealAlgebraic/Semialgebraic/Topology.lean 139, 179, 185, `[Finite σ]`,
  through `HasSemialgebraicProjections ℝ`). README 456–469 states closure over every ordered real
  closed field without naming them, and the Summary (line 32) lists "closures" as a result of this
  roadmap. The new content is the order topology in place of the metric of `ℝ`.
- 3.2. `TauCeti.isSemialgebraic_setOf_tarskiQuery_map_eval` (Thom.lean 226) is the statement of
  `isUniformlySemialgebraic_tarskiQuery_map` over one real closed field with coefficients in that
  field. The supplier contract (README 708–710) says "compared in 3.2", but 3.2 (319–340) does
  not mention it, and no `*Needs:*` line names it.

Smallest fix. One sentence in 5.3 and one in 3.2 naming the pinned declaration, its setting and
what the target adds (every ordered real closed field; integer coefficients and one description
for all fields). Add the Topology.lean names to the contract and to the `#check` list.

## Small corrections

- **C01.** `semialgebraicExtension_comp` (Suggested.lean 489–493) carries `hs : IsSemialgebraic s`;
  the README bullet (576–577) has no hypothesis. The hypothesis is not needed: for `s` not
  semialgebraic both sides are empty, since the extension of `∅` is `∅`. Drop `hs`.
- **C02.** `tarskiQuery_map_eq_of_monic` (Suggested.lean 290–297). The `.reductum (e + 1)` is
  redundant: `Polynomial.signedPsc_map_map` has no degree hypothesis, so the two lists agree
  after `f` (proved in V.lean, first example). README 306–308 says the lemma applies "on the
  stratum where the formal degrees are the actual ones", which is not a hypothesis of the lemma.
  Drop the reductum or say why it is kept. README 296–299 omits that `R` is real closed, which
  the Lean statement assumes.
- **C03.** README 127–134 (route of 1.2) describes the sample points as "a point between
  consecutive roots" and invokes Rolle's theorem, which has no supplier in `*Needs:*`. At the pin
  `Polynomial.signSamples p` is the roots of `p`, the roots of `p′` and the two points
  `±(Σ|r| + 1)` (Sampling.lean 40–42), so the sampling theorem already gives a root of `C` or of
  `C′`; no Rolle step remains. Rewrite the route to the pinned definition.
- **C04.** README 489–490: images of semialgebraic sets under semialgebraic maps are cited to
  Basu–Pollack–Roy, Corollary 2.78, p. 70. That corollary says a set defined by a formula is
  semialgebraic. The image statement is Proposition 2.83, p. 71. Correct also in References.
- **C05.** README 18: "The route follows Basu–Pollack–Roy §2.4–2.5". The proof of Theorem 2.76
  there (pp. 68–69) uses trees of signed pseudo-remainder sequences; the route here uses signed
  subresultant coefficients after a monic reduction. Say that the route differs and name its key
  step. Lemma 2.75 (p. 67) is stated for strict sign conditions with `C` the product of all
  members; 1.2 treats every sign condition with the product of the nonzero members. Write
  "adapted from" at README 121 and in the Summary (line 20).
- **C06.** `MvPolynomial.exists_aeval_sumElim_eq` (Suggested.lean 369) is stated for a field `R`;
  it holds for every commutative ring, as README 412–415 suggests. Give it its own
  `[CommRing R]` binder.
- **C07.** README 140, 199, 336, 368 and 593 refer to `notes/check_*.py`. No roadmap directory
  on main has a `notes/` folder, and the COMB drafts do not refer to one. Remove the file
  references or confirm that `notes/` is filed (Q4).
- **C08.** body.md, Prior formalization: "Layers 1–2, 3, 4, 5.1–5.2". lean-POLY has no form of
  1.3; README 766 says so. Write "1.1–1.2, 2". Under Suppliers, "On main" lists
  SaturationAndQuantifierElimination and ShimuraVarieties, which are not consumed; move them to
  Ownership.
- **C09.** Several Lean-named bullets are one step from another headline:
  `IsUniformlySemialgebraic.not`, `.and`, `.or`, `.iInter`, `.iUnion` and
  `isUniformlySemialgebraic_const` (instances of `.combine`, as README 229–230 says),
  `isSemialgebraic_semialgebraicExtension` (independence plus
  `TauCeti.isSemialgebraic_setOf_sign_eval`), `semialgebraicExtension_union` (complement and
  intersection). Either remove the Lean names or call them API lemmas in the README and in the
  count of body.md ("46 Lean-named headlines").
- **C10.** README 647–648: "A sibling roadmap ..., not filed" is a status phrase about an unfiled
  draft; *Beyond this roadmap* (755) already has the content. Delete the bullet. README 518 and
  679–681 cite "GAPS entry 15.7 of lean-POLY", an inventory number of the author's project; move
  it to body.md.
- **C11.** Supplier contracts and `*Needs:*` lines disagree. Used in a route but absent from the
  section's `*Needs:*`: `Polynomial.tarskiQuery_zero_left` (1.2), 1.1 and
  `Polynomial.sign_eval_const` (1.3), `MvPolynomial.bind₁` (2.2),
  `Polynomial.tarskiQuery_mem_Icc_natDegree` (3.2), `TauCeti.IsSemialgebraic.preimage_eval` (5.2),
  `MvPolynomial.map_map` (6.3). Named in a contract or `*Needs:*` but used nowhere:
  `List.exists_signs_atTop`, `TauCeti.IsSemialgebraic.image_comp_some`,
  `TauCeti.hasSemialgebraicProjections_iff_forall_definable_isSemialgebraic`. The contract gives
  no path for `List.permanencesMinusVariations` (TauCeti/Data/List/PermanencesMinusVariations.lean).

## Format notes

- **N01.** README 54–55: the code span `[Field R] ... [IsRealClosed R]` is broken across lines.
- **N02.** Checks with more than one fact per bullet: README 105–106, 144–146, 151–153, 269–270,
  337, 370–371, 398, 472.
- **N03.** Layer 5 has no *Dependencies* line (5.1 → 5.2 → 5.3; 5.2 → 5.4).
- **N04.** `#check @ULift` and `#check @Sum.elim` (Suggested.lean 565–566) are core declarations.
- **N05.** The module docstring's list of prose targets omits o-minimality (5.4).
- **N06.** README 226–227 (invariance) does not say that both fields lie in one universe, as
  Suggested.lean 224–229 requires; the docstring does.
- **N07.** Roadmaps on main are named without links except RealAlgebraicGeometry; the family
  convention (ROADMAP_PLANS §4) links them.

## Questions

- **Q1.** 1.3 is proved verbatim in Tau Ceti main as `TauCeti.isSemialgebraic_fin_one_iff`
  (Semialgebraic/OMinimal.lean 88), absent at the pin; body.md says so. No route here uses 1.3
  except the prose o-minimality corollary. Keep it as a Lean-named target under the owner's
  post-pin rule, or demote it?
- **Q2.** ROADMAP_PLANS §2 lists "the completeness of the theory of real closed fields" as owned;
  §7 cites K3BlochGroups §5.8 for completeness. 6.2 is headed "Completeness for polynomial
  systems". Is that heading wanted, or "solvability of integer systems in any two fields"?
- **Q3.** 5.2 follows from 1.2 and the pinned fixed-field theorem of Thom.lean without Layers
  2–4. Should the README say that the instance has this shorter route?
- **Q4.** Is `notes/` filed with the roadmap?

## Source issues

- Wrong locator: Basu–Pollack–Roy Corollary 2.78 for images (C04).
- Adapted without saying so: Basu–Pollack–Roy Lemma 2.75; first-order sources cited for
  existential targets (F01, C05).
- Verified, number, printed page and content: Bochnak–Coste–Roy Theorem 1.4.2 (p. 17),
  Proposition 2.1.7 (p. 25), Theorem 2.2.1 (p. 26), Proposition 2.2.2 (p. 27), Proposition 4.1.1
  (pp. 83–84), Theorem 4.1.2 (p. 84), Proposition 5.1.1 (p. 97), Definition 5.1.2, Propositions
  5.1.3–5.1.4, Remark 5.1.5 and Proposition 5.2.1 (p. 98), Proposition 5.2.3 (p. 99), Proposition
  5.3.1 (p. 100), Chapter 7; Basu–Pollack–Roy Corollary 2.73 (p. 66), Lemma 2.75 (p. 67),
  Theorem 2.76 (pp. 68–69), Theorems 2.80–2.81 (p. 70), §2.5.3, Proposition 2.87, Exercise 2.16
  and the `[0, 4]` example (p. 72), Propositions 2.88–2.90 (p. 73), Chapter 14; Marker Theorem
  3.3.15 (p. 97), Corollaries 3.3.18–3.3.19 (p. 98), Corollary 3.3.23 (p. 99); Cohen–Mahboubi
  §5.2 (p. 22) and §6.2.1 (p. 31).
- No locator was left unverified.

## What was checked

- Statements: each of the 45 theorems and the instance against its README bullet, both ways;
  degenerate cases (empty `J`, `ι`, `κ`, `σ`; zero and constant members; `C C′ = 0`; `d = 0`;
  degree drops; non-semialgebraic `s` in every statement on extensions; infinite `σ`). Random
  tests of 1.1, 1.2 (120 families) and 3.1 (150 cases with degree drops) in
  `scratch_poly/work/prereview/<Name>/py/t1.py`: no failure. The three scripts in `notes/` were
  rerun and reproduce their outputs.
- Lean: `compile.sh Suggested.lean`, 45 `sorry` warnings only; binders with `pp.numericTypes`
  (no `ℕ` literal where a field element is meant); V.lean for C02 and F02.
- Pins: every Tau Ceti path in the contracts with `git cat-file -e 2fd255d`; every cited name by
  `#check` and `git grep`; Mathlib `IsRealClosed` at `1b1ccf4`; Tau Ceti main for post-pin
  overlaps (body.md's list is accurate).
- Owners: READMEs on main of K3BlochGroups §5.8, RealSurfacePeriodIndex §0.5a,
  SaturationAndQuantifierElimination, ShimuraVarieties §3.4b, QuadraticFormInvariantsPartII §6.0,
  MotivesAndAlgebraicCycles §7.6a, AlgebraicTopologyPartII, RealAnalyticGeometry,
  Completed/RealAlgebraicGeometry Layer 6; the titles of all open pull requests by keyword (none
  owns or supplies this material).
- Form: line lengths, code spans against `Suggested.lean`, status words, `metadata.toml`,
  body.md counts (45 theorems, 45 `sorry`, 3 definitions, no copies: correct).
- Not checked: the `TauCeti.*.Topology` olean is not in the overlay, so the pinned closure
  theorem was read with `git show`, not elaborated.

## Response to pre-review

Every item was checked against the draft, the pinned sources and the PDFs before it was applied.
`Suggested.lean` compiles at the pins with 45 `sorry` warnings and nothing else.

- **F01.** Fixed. The Summary, 5.4, 6.1, 6.2 and *Scope and ownership* name K3BlochGroups §5.8 as
  the owner of quantifier elimination, completeness and model completeness. The text says that no
  target with a Lean name is a first-order statement, that 4.2 is the polynomial form of
  quantifier elimination, and that 6.1 and 6.2 are the cases of model completeness and
  completeness for existential formulas. The three first-order locators are cited as "the case of
  existential formulas of". RealSurfacePeriodIndex §0.5a is removed from *Downstream consumers*;
  its Scope bullet says that step 3 has the content of 6.1 and cites §5.8. body.md says why both
  stay.
- **F02.** Fixed. `isStrictOrderedRing_ulift` and `isRealClosed_ulift` are stated and proved in
  `Suggested.lean` and listed in 6.1 as API lemmas; the route names them and `ULift.ringEquiv`,
  which is in the Mathlib contract and the `#check` list.
- **F03.** Fixed. 5.3 names `TauCeti.IsSemialgebraic.closure`, `.interior` and `.frontier` over
  `ℝ` and says what the target adds; 3.2 names
  `TauCeti.isSemialgebraic_setOf_tarskiQuery_map_eval`. Both are in the `*Needs:*` lines, and the
  Topology.lean names are in the contract and the `#check` list (the module is imported).
- **C01.** Fixed. `semialgebraicExtension_comp` takes every set `s`; the hypothesis `hs` is
  dropped.
- **C02.** Fixed. The reductum is dropped from `tarskiQuery_map_eq_of_monic`; the README bullet
  states the real closed hypothesis and the route no longer names a stratum that is not a
  hypothesis.
- **C03.** Fixed. The route of 1.2 uses the pinned definition of `Polynomial.signSamples`; no
  Rolle step remains.
- **C04.** Fixed. Images are cited to Proposition 2.83, p. 71 (read on the page), also in
  References.
- **C05.** Fixed. The Summary and the route of 4.1 say that the route differs from the proof of
  Theorem 2.76 and name the key step; Lemma 2.75 is cited as "adapted from", with the difference.
- **C06.** Fixed. `MvPolynomial.exists_aeval_sumElim_eq` is stated for `[CommRing R]`.
- **C07.** Not changed: it depends on Q4, which is the owner's.
- **C08.** Fixed in body.md ("1.1–1.2, Layers 2, 3 and 4, 5.1–5.2";
  SaturationAndQuantifierElimination and ShimuraVarieties moved to Ownership).
- **C09.** Fixed by labelling. The eight bullets keep their Lean names and are called API lemmas
  in the README; body.md counts 38 headlines and 10 API lemmas.
- **C10.** Fixed. The bullet on the sibling roadmap is deleted, and the two mentions of GAPS entry
  15.7 are moved to body.md.
- **C11.** Fixed. The `*Needs:*` lines of 1.2, 1.3, 2.2, 3.1, 3.2, 5.2, 5.4, 6.1, 6.2, 6.3 and
  6.4 name what their routes use; the three unused names are removed from the contracts, the
  `*Needs:*` lines and the `#check` list; `List.permanencesMinusVariations` has its path. The
  route of 1.3 does not use 1.2, so the Layer 1 dependencies are 1.1 → 1.2 and 1.1 → 1.3; the
  route of 5.3 uses 5.2 only.
- **N01.** Fixed, also in the module docstring.
- **N02.** Fixed. The eight bullets are split into one fact each.
- **N03.** Fixed (5.1 → 5.2 → 5.3; 5.2 → 5.4; 1.3 → 5.4).
- **N04.** Fixed. The two `#check` lines are removed.
- **N05.** Fixed.
- **N06.** Fixed.
- **N07.** Fixed. Roadmaps on main are linked by reference-style links.
- **Q1–Q4.** Not decided; the draft is unchanged on these points.

Owner's decisions on Q1 and Q4:

- **Q4, C07.** `notes/` and `notes.md` are not filed with the roadmap. README.md no longer refers
  to the scripts in `notes/`; each Check keeps its computed value. Suggested.lean and body.md had
  no such reference.
- **Q1.** 1.3 is demoted. `isSemialgebraic_fin_one_iff` is removed from `Suggested.lean` and
  section 1.3 from the README, with its *Needs:* names, its dependency arrows, its contract
  entries (`TauCeti.IsSemialgebraic.biUnion`, used nowhere else, also from the `#check` list) and
  its two locators in References. The prose o-minimality corollary of 5.4 rested on 1.3 only and
  is removed. *Scope and ownership* says in content terms that the description of semialgebraic
  subsets of the line and o-minimality are not targets; body.md names the post-pin Tau Ceti
  declarations. Layer 1 now has sections 1.1 and 1.2; no other section is renumbered. Counts: 47
  Lean-named statements (37 headlines, 10 API lemmas), 44 `sorry`.
- **Q2.** 6.2 is headed "Solvability of integer systems in any two real closed fields" and its
  bullet is "Transfer of solvability". The Summary, the Layer 6 title, the Check of 2.1 and the
  negative control of 6.2, the Prior formalization entry, the docstrings of `Suggested.lean` and
  body.md no longer call the target completeness. Completeness is named only as the statement of
  K3BlochGroups §5.8, of which 6.2 is the case of existential formulas. Lean names are unchanged.
- **Q3.** Verified at `2fd255d`: `TauCeti.isSemialgebraic_setOf_tarskiQuery_map_eval`
  (Semialgebraic/Thom.lean) holds for an ordered real closed field `R`, every `σ`, `P` and a
  finite family `Q` in `(MvPolynomial σ R)[X]` and every condition on the queries; the vanishing
  and degree strata are `TauCeti.isSemialgebraic_setOf_map_eval_eq_zero` and
  `TauCeti.isSemialgebraic_setOf_natDegree_map_eval_eq` (Semialgebraic/RootCount.lean). With the
  Tarski-query form of 1.2 these give 5.2. The short route is the proof route of 5.2: *Needs:*
  1.2 and these declarations with `MvPolynomial.finSuccEquiv` and
  `MvPolynomial.eval_eq_eval_mv_eval'`, all in the contracts and the `#check` list. One sentence
  says that 4.2, with 5.1 and 2.2, gives the same conclusion with a field-independent description
  by integer sign conditions. Layer 5 dependencies: 1.2 → 5.2 → 5.3; 5.2 → 5.4; 5.1 is used in
  6.1.

## Second revision

Conformance with the rules added on 2026-12-07 (the Addenda of the drafting and fixing briefs,
the section "lean-COMB wave 1 upstream reviews" of ROADMAP-LESSONS.md, ROADMAP_PLANS §5 and §7).
No statement that remains a target changed; no declaration was renamed.

- **House form.** `Suggested.lean` opens with `import Mathlib` and five Tau Ceti modules that
  its declarations use (`TauCeti.Data.List.PermanencesMinusVariations`,
  `TauCeti.Geometry.RealAlgebraic.Semialgebraic.QuantifierElimination`,
  `TauCeti.Geometry.RealAlgebraic.SignDetermination.WholeLine`,
  `TauCeti.RingTheory.Polynomial.Reductum`, `TauCeti.RingTheory.Polynomial.Subresultant.Signed`).
  The `module` header, the `public import` lines, `@[expose] public section` and the closing
  section of 55 `#check` lines are removed. 24 `#check` pins of route tools stand at the end of
  the layers that use them, under `--` comments; none is a core type and none is repeated. The
  14 Tau Ceti names from modules that no declaration uses (Eval/Infinity, SignDetermination/Roots,
  Subresultant/CauchyIndex, Semialgebraic/Thom, RootCount, Image and Topology, RealClosure/Hom,
  RealClosed/Map) are named with their files in the docstrings of the statements whose routes
  use them. Every Lean-like code span of the README occurs in `Suggested.lean`.
- **One-tactic probe.** `rfl`, `simp`, `decide`, `omega`, `ring1`, `tauto` and `exact?` were run
  on each admitted statement, in four batches in a scratch copy. None closes. On
  `tarskiQuery_map_eq_integralNormalization`, `tauto` and `exact?` reach the heartbeat limit
  without closing.
- **Proved API.** Fifteen statements are proved in the file and are API, not targets: the two
  `ULift` lemmas (as before); `isUniformlySemialgebraic_sign`, `IsUniformlySemialgebraic.congr`,
  `isUniformlySemialgebraic_const`, `.combine`, `.not`, `.and`, `.or`, `.iInter`, `.iUnion`,
  `.comp_aeval` and `.isSemialgebraic`, each a few lines from the definition; and
  `isSemialgebraic_semialgebraicExtension` and `semialgebraicExtension_union`, from the admitted
  independence, complement and intersection statements of 6.3. The README labels them.
- **Headlines.** The module docstring names 12 headline theorems (1.2 twice, 3.2, 4.1, 4.2,
  5.2, 5.3, 6.1, 6.2, and independence, inclusions and projection for extensions). The other 18
  admitted statements are described as route steps and API. Every result named in the Summary
  is in `Suggested.lean`.
- **No duplication.** Each Lean-named target was searched in Mathlib `1b1ccf4`, Tau Ceti
  `2fd255d` and Tau Ceti main `92cc7472`. One hit: Tau Ceti main proves the coordinate lemma of
  4.2 in greater generality (`MvPolynomial.optionEquivLeft_elim_aeval`,
  TauCeti/Algebra/MvPolynomial/Equiv.lean; absent at the pin). The Lean-named target
  `aeval_optionElim_eq_eval_map_optionEquivLeft` is removed; the step is owned in prose in the
  route of 4.2, with Mathlib's `MvPolynomial.optionEquivLeft_elim_eval` as the pinned case of
  coefficients in the ring of the point; body.md names the declaration. Tau Ceti main has no
  projection instance for real closed fields other than `ℝ`, no uniform predicate, no transfer
  along homomorphisms and no extension of semialgebraic sets; its theorems on Tarski queries of
  specialized families in Semialgebraic/Thom.lean are over one field, and the two reductions
  there are private. The owner's decisions (boundary with K3BlochGroups §5.8, no target on
  subsets of the line, the heading of 6.2, the short route of 5.2) are unchanged.
- **Content search for the owned definitions.** `IsUniformlySemialgebraic`: the conclusion of
  `FirstOrder.Language.BoundedFormula.IsQF.exists_realize_iff_sign` at the pin has the same shape
  for quantifier-free formulas of ordered rings; 2.1 now says so. `semialgebraicExtension`: no
  hit in Tau Ceti; MotivesAndAlgebraicCycles §7.6a owns the extension of locally semialgebraic
  spaces of schemes along extensions of real closed fields and is now a Scope bullet, with the
  boundary. `RealClosedPred`: no hit. Neighbours added: the sample-count form of realizability
  `TauCeti.SignDetermination.fullInverse_mulVec_signSum_pos_iff` (1.2), the one-variable
  statement `Polynomial.roots_map_of_isRealClosed` (6.1), AffineMorseLefschetz Layer 5 with
  AlgebraicTopologyPartII for triangulation over every real closed field (Scope), and
  Neuromanifolds among the consumers of the instance over `ℝ`.
- **Form.** Links to roadmaps on main are relative. The `*Needs:*` lines of 3.2 and 5.3 no
  longer list declarations used only in a comparison. The References entry of
  Basu–Pollack–Roy says that numbers and pages are those of the printed second edition. No file
  refers to `notes/` or `notes.md`. Lines are at most 100 characters.
- **Counts.** 46 Lean-named statements: 30 admitted theorems (12 headlines, 18 others), 15
  proved API lemmas and the instance of 5.2; 30 `sorry`; 3 owned definitions; no local copies.
  `compile.sh` on the absolute path gives 30 `sorry` warnings and nothing else.
