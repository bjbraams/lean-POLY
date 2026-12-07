# Notes: UniformQuantifierEliminationForRealClosedFields

Working notes for the draft; the README is the roadmap.

## Pins and sources

- Mathlib `1b1ccf4`, Tau Ceti `2fd255d`. The lean-POLY files of POLY/Semialgebraic were written
  against Tau Ceti `d91980b`; every Tau Ceti module and name they use exists at `2fd255d`.
- Tau Ceti at the pin has the projection instance only for `ℝ` (CAD/Existence.lean). Its theorems
  in Semialgebraic/QuantifierElimination.lean, Image.lean and Function.lean are conditional on
  `HasSemialgebraicProjections R`; Topology.lean has closures only over `ℝ`.
- Locators were read in local copies (pdftotext) of BCR 1998, BPR 2nd ed. (PDF page = printed + 8),
  Marker GTM 217 (printed page from running headers) and Cohen–Mahboubi 2012 (LMCS page numbers).

## GAPS map (lean-POLY)

- GAPS 15.7 (Artin–Lang and the real Nullstellensatz): covered in part, by the solvability
  transfer 6.1 (`exists_sign_eval_map_iff`), from which the homomorphism form of Artin–Lang
  (BCR Theorem 4.1.2) is the case of equations. Not covered: the real Nullstellensatz and
  Artin–Lang for orderings of function fields. Reasons: the real Nullstellensatz needs real
  ideals and the Positivstellensatz route (Artin–Schreier for rings), which is a separate
  roadmap; Artin–Lang for orderings is RealSurfacePeriodIndex §0.5a on main.

## Decisions

- First-order statements. K3BlochGroups §5.8 (on main) states quantifier elimination,
  completeness and model completeness for the first-order theory of real closed ordered fields.
  ROADMAP_PLANS and LANDSCAPE did not record this. The draft therefore states no first-order
  formula with a Lean name and owns the polynomial forms (BCR Theorem 1.4.2 is itself
  polynomial). POLY's UniformQE.lean (formula elimination, sentence transfer) is cited in Prior
  formalization as a first-order form of 6.1–6.2. The owner's decision (ROADMAP_PLANS §7) keeps
  this boundary: 4.2 is the polynomial form of quantifier elimination, 6.1 and 6.2 are the cases
  of model completeness and completeness for existential formulas, and the Summary, 5.4, 6.1, 6.2
  and Scope each name K3BlochGroups §5.8 as the owner of the first-order statements.
- API lemmas. Fifteen statements are proved in `Suggested.lean` and are API, not targets:
  `isUniformlySemialgebraic_sign`, `.congr`, `isUniformlySemialgebraic_const`, `.combine`, `.not`,
  `.and`, `.or`, `.iInter`, `.iUnion`, `.comp_aeval` (direct, from the definition),
  `.isSemialgebraic` (as Tau Ceti proves the formula case in Semialgebraic/Formula.lean);
  `isSemialgebraic_semialgebraicExtension` and `semialgebraicExtension_union` (from the admitted
  independence, complement and intersection statements of 6.3); and the two `ULift` lemmas of
  6.1, which neither pin has.
- Headlines. The module docstring names 12 headline theorems; the other 18 admitted statements
  are route steps and API of the owned predicates.
- Evaluation through `MvPolynomial.optionEquivLeft` (the former Lean-named coordinate lemma of
  4.2) is a prose step of the route of 4.2: Tau Ceti main proves it in greater generality
  (`MvPolynomial.optionEquivLeft_elim_aeval`, TauCeti/Algebra/MvPolynomial/Equiv.lean, absent at
  `2fd255d`), so it is not a target; body.md names the declaration.
- Content search for the owned definitions (pinned Tau Ceti, Tau Ceti main `92cc7472`, roadmaps
  on main). `IsUniformlySemialgebraic`: the conclusion of
  `FirstOrder.Language.BoundedFormula.IsQF.exists_realize_iff_sign` (at the pin) has this shape
  for quantifier-free formulas; no definition. `semialgebraicExtension`: nothing in Tau Ceti;
  MotivesAndAlgebraicCycles §7.6a owns extension of locally semialgebraic spaces of schemes
  (named in Scope). Neighbours at the pin named in the README:
  `TauCeti.SignDetermination.fullInverse_mulVec_signSum_pos_iff` (1.2) and
  `Polynomial.roots_map_of_isRealClosed` (6.1).
- Universes. `RealClosedPred` quantifies over fields of one universe `u`; cross-universe
  statements (6.1–6.4) are stated directly and proved by `ULift`, as POLY does.
- Substitution. POLY has renaming (`IsUniformlySemialgebraic.comp`); the draft states the
  stronger substitution of integer polynomials (`comp_aeval`), with renaming in prose.
- Closure (5.3) is not in POLY; it is included because the instance makes it short and it is
  what semialgebraic topology over an arbitrary real closed field needs.
- One-variable sets (BCR Proposition 2.1.7) and o-minimality are not targets (owner's decision):
  Tau Ceti after the pin proves the one-variable theorem verbatim. The README says so in Scope in
  content terms; the post-pin declarations are named in body.md only.
- 6.2 is headed "Solvability of integer systems in any two real closed fields" and its bullet
  "Transfer of solvability" (owner's decision); completeness is K3BlochGroups §5.8's and the
  roadmap does not call any target of its own completeness.
- 5.2 has the short route (owner's decision): 1.2 in its Tarski-query form, the strata of
  RootCount.lean and `TauCeti.isSemialgebraic_setOf_tarskiQuery_map_eval` of Thom.lean, all at
  the pin (statement read at `2fd255d`: `R` an ordered real closed field, any `σ`, `P` and a
  finite family `Q` in `(MvPolynomial σ R)[X]`, any condition on the queries). Layers 2–4 are
  not used; 4.2 with 5.1 and 2.2 gives the field-independent description.
- `notes/` and this file are not filed with the roadmap (owner's decision); README.md,
  Suggested.lean and body.md do not refer to them.
- Extension (6.3–6.4) is not in POLY; it is the set-level form of transfer that
  MotivesAndAlgebraicCycles §7.6a and AlgebraicTopologyPartII use.
- Function extension (BCR Proposition 5.3.1, BPR Propositions 2.89–2.90) is prose: stating it
  needs a notion of semialgebraic map between sets over two fields, which Tau Ceti's
  `IsSemialgebraicOn` gives only within one field.

## Open PRs

All 384 open PRs of TauCetiRoadmap were listed (read-only API); the READMEs of those touching
real closed fields, semialgebraic sets or quantifier elimination were read (work directory
prs/). None owns this material; none is consumed. MultivariateMomentProblemsAndPositivstellensatze
(#3501) is unrelated as a supplier.

## Checks

Scripts in notes/, run with `python3 -I`, outputs alongside:
- check_line.py: Lemma 2.75 against brute-force sampling, the clauses at infinity, `C C′` versus
  `C`, Tarski-query counts by `fullInverse`.
- check_uniform.py: Tarski queries of specialized families and degenerate strata, uniform
  elimination for quadratics, projections, the monic reduction with and without rescaling,
  one-variable sets.
- check_extension.py: the archimedean negative control, independence of descriptions, BPR's
  `[0, 4]` example, finite sets, traces.

## Compilation

`compile.sh <absolute path>/Suggested.lean`: 30 `sorry` warnings, nothing else (45 theorems, of
which 15 are proved, and one instance). The file opens with `import Mathlib` and imports five
Tau Ceti modules that its declarations use; it has no `module` header and no `set_option`. The
`#check` pins stand at the end of the layers that use them, under `--` comments; Tau Ceti names
from modules that no declaration uses are named in docstrings. A one-tactic probe (`rfl`,
`simp`, `decide`, `omega`, `ring1`, `tauto`, `exact?`) on each admitted statement
(run before `.isSemialgebraic` was proved, so on 31): none closes; on
`tarskiQuery_map_eq_integralNormalization`, `tauto` and `exact?` reach the heartbeat limit.
