# Second pre-review: UniformQuantifierEliminationForRealClosedFields

Independent second pre-review of README.md, Suggested.lean, metadata.toml and body.md at the
submission pins Mathlib `1b1ccf4`, Tau Ceti `2fd255d`; roadmap main `77d86a980` (fetched
2026-12-08), the 405 open pull requests of `open-prs.tsv`, Tau Ceti main `f98bd9c3c20`. Findings
were formed before `prereview.md` was read; items settled there are not repeated. Scratch files
are in `/ufs/braams/TauCetiRoadmap/scratch_poly/work/prereview2/UniformQuantifierEliminationForRealClosedFields/`.

## Verdict

CHANGES NEEDED.

## Summary

No false statement was found. `Suggested.lean` compiles at the pins with 30 `sorry` warnings and
nothing else. No roadmap on main, open pull request or Tau Ceti revision owns a Lean-named target
other than the overlap with K3BlochGroups §5.8 that the owner has decided to keep (Q1). Two
things need repair. The integer-model statement 5.1 is too weak for the first step of the routes
of 6.1 and 6.4, which evaluate the integer model at points of `R′` (F01). Two of the twelve
headline theorems that the module docstring names are short corollaries of other statements of
the file and were proved from them in a scratch copy (F02). Five further admitted statements were
also proved in the scratch copy in 12 to 20 lines each (C01).

## Findings

### F01 (P2). 5.1 identifies the integer model only at points of `R`; 6.1 and 6.4 need it over `R′`

`MvPolynomial.exists_aeval_sumElim_eq` (Suggested.lean 424–427, README 432–435) says
`∀ x : σ → R, eval x p = aeval (Sum.elim x id) p₀`. The route of 6.1 (README 575–577) starts "By
5.1 the system is an integer system in the unknowns and coefficient variables" and then applies
invariance to get `S R′ (f ∘ c) ↔ S R c` with `c = id`. On the `R′` side this needs

    eval y ((p i).map f) = aeval (Sum.elim y f) p₀    for y : κ → R′,

which the stated 5.1 does not give: it constrains `p₀` only through the values of `p` on
`R^σ`. The same step occurs in the route of 6.4 (README 684–687, "its form over `R′`"). The
identity can be recovered for infinite `R` through `MvPolynomial.funext`, but the route does not
say so, and for a finite commutative ring the stated 5.1 is strictly weaker than the polynomial
identity, so "for every commutative ring `R`" (README 432) buys nothing. lean-POLY does not cover
this step: its `exists_map_aeval_sumElim_eq` (POLY/Semialgebraic/Projection.lean 215) is also
stated at `Sum.elim x id`, and its transfer theorem (UniformQE.lean 408–409) is for integer
polynomials with parameters, not for coefficients in `R`. 6.1 in the form of the draft goes
beyond lean-POLY exactly at this step.

Smallest fix. State 5.1 as the polynomial identity

    theorem MvPolynomial.exists_aeval_X_C_eq {σ R : Type*} [CommRing R] (p : MvPolynomial σ R) :
        ∃ p₀ : MvPolynomial (σ ⊕ R) ℤ, aeval (Sum.elim MvPolynomial.X MvPolynomial.C) p₀ = p

and say in the bullet that it gives `eval y (p.map f) = aeval (Sum.elim y f) p₀` for every ring
homomorphism `f : R →+* S` and `y : σ → S` (the case `f = id` is the present statement). Both
are proved in `Probe4.lean` (probes H and I): the identity by `MvPolynomial.induction_on` in
10 lines, the evaluation in 8 more. With a 10-line proof the statement is proved API, not a
target (lesson "a short composition of library lemmas is a proved lemma"). Add 5.1 to the
`*Needs:*` line of 6.4 (README 673), which uses coefficient variables and omits it.

### F02 (P2). Two headline theorems are short corollaries of other statements of the file

The module docstring (Suggested.lean 16–27) names twelve headline theorems. Two of them follow
from other admitted statements in a few lines; both proofs compile in `Probe4.lean`.

- `exists_sign_eval_eq_iff_tarskiQuery` (Suggested.lean 137–144, README 137–140) is
  `exists_sign_eval_eq_iff` followed by two pinned lemmas:

      rw [exists_sign_eval_eq_iff, Polynomial.fullInverse_mulVec_tarskiQuery, Nat.cast_pos,
        Finset.signCount_pos]

  (probe F; needs `import TauCeti.Geometry.RealAlgebraic.SignDetermination.Roots`). The README
  route (148–150) describes exactly this.
- `semialgebraicExtension_subset_semialgebraicExtension_iff` (Suggested.lean 598–601, README
  635–637) follows from `preimage_semialgebraicExtension` and `semialgebraicExtension_inter`,
  neither of which is a headline:

      constructor
      · intro h
        rw [← preimage_semialgebraicExtension f hs, ← preimage_semialgebraicExtension f ht]
        exact Set.preimage_mono h
      · intro h
        rw [← Set.inter_eq_left.mpr h, semialgebraicExtension_inter f hs ht]
        exact Set.inter_subset_right

  (probe G). The README route (653–654) gives another argument, through 6.1.

The lessons file has both rules: a one-step corollary of another headline has no Lean name or is
proved, and corollaries proved from targets are called "derived". The file already treats
`isSemialgebraic_semialgebraicExtension` and `semialgebraicExtension_union` this way.

Smallest fix. Prove both in `Suggested.lean` from the admitted statements, call them derived in
the README and the docstring, take them out of the list of headlines, and correct the counts of
body.md (10 headlines, 28 `sorry`, 17 proved; with F01 and C01 the numbers change again).

## Small corrections

- **C01.** Five more admitted statements have short proofs from the pins or from other
  statements of the file; each compiles in `Probe1.lean`. The one-tactic probe does not find
  them, but they are compositions of library lemmas that the draft needs, and the lessons file
  asks for such statements to be proved API. Prove them or say in body.md why they stay targets.
  - `tarskiQuery_map_eq_integralNormalization` (Suggested.lean 329–336): the proof of the pinned
    private lemma `tarskiQuery_map_eval_eq_integralNormalization`
    (TauCeti/Geometry/RealAlgebraic/Semialgebraic/Thom.lean 107–127 at `2fd255d`) with
    `MvPolynomial.eval x` replaced by `f`, 13 lines, verbatim otherwise (probe A; needs
    `import TauCeti.Algebra.Polynomial.Eval.Sign`).
  - `tarskiQuery_map_eq_of_monic` (345–352): the `hH` and `hquery` steps of the pinned private
    lemma in Thom.lean 136–163, without the reductum, 12 lines (probe B; needs
    `import TauCeti.RingTheory.Polynomial.Subresultant.CauchyIndex`).
  - `IsUniformlySemialgebraic.apply_comp_ringHom_iff` (268–273): 13 lines from
    `RingHom.strictMono_of_isRealClosed`, `MvPolynomial.hom_eval₂` and `RingHom.ext_int`
    (probe C; needs `import TauCeti.FieldTheory.RealClosure.Hom`).
  - `preimage_semialgebraicExtension` (605–608): 15 lines from
    `semialgebraicExtension_setOf_sign_eval` and the same sign argument (probe D).
  - `isUniformlySemialgebraic_tarskiQuery_map` (365–369): 20 lines from
    `isUniformlySemialgebraic_tarskiQuery_map_eq`, `IsUniformlySemialgebraic.combine` over
    `ι × Set.Icc (-deg P) (deg P)` and `Polynomial.tarskiQuery_mem_Icc_natDegree` (probe E).
  The README of 3.1 does not say that Tau Ceti has the two reductions as private lemmas for
  `f = MvPolynomial.eval x`; one sentence in 3.1 (as 3.2 has for the public theorem) would tell
  the implementer where the proofs are.
- **C02.** The import `TauCeti.Geometry.RealAlgebraic.Semialgebraic.QuantifierElimination`
  (Suggested.lean 3) serves only `#check` lines. With
  `import TauCeti.Geometry.RealAlgebraic.Semialgebraic.Basic` in its place and the four `#check`
  lines 470–473 removed (`TauCeti.isSemialgebraic_iff_definable`,
  `TauCeti.exists_isQF_realize_iff` and the two `FirstOrder.Language.BoundedFormula` names), the
  file compiles with the same 30 warnings (`Probe5.lean`). The house form forbids a Tau Ceti
  import that is there only for a `#check`. Import `Basic`, and name the four declarations with
  their files in the docstring of `hasSemialgebraicProjections_of_isRealClosed` (two are there
  already) and of `IsUniformlySemialgebraic`; body.md "imports the five Tau Ceti modules that its
  declarations use" is then true.
- **C03.** README 646–648: "The emptiness criterion, that the extension of a semialgebraic `s` is
  empty only if `s` is (Bochnak–Coste–Roy, Proposition 5.1.4, p. 98)". The proposition on the
  page reads "If S ⊂ T, then S_K ⊂ T_K. Hence S = ∅ implies S_K = ∅, and S = T implies
  S_K = T_K": the direction "empty if `s` is". The direction of the README is the trace (Remark
  5.1.5). Write "is empty if and only if `s` is" and cite the proposition for "if" and the trace
  for "only if". The same holds for the bullet at 635–637: Proposition 5.1.4 gives `s ⊆ t ⟹`
  inclusion of the extensions; the converse is the trace. Say "(Bochnak–Coste–Roy, Proposition
  5.1.4, p. 98, for the direction from `s ⊆ t`; the converse by the trace)".
- **C04.** The route of 6.4 (README 684–687) uses 4.2 for fields `R : Type u` and `R′ : Type v`
  and does not say how the universes are matched; 6.1 and 6.2 name the `ULift` lemmas for this.
  Add "different universes as in 6.1". The Layer 6 *Dependencies* line (698) omits 4.2 → 6.1,
  4.2 → 6.2 and 5.1 → 6.1.
- **C05.** README 205–209 (negative control of 2.1): "In `ℝ(t)` with `t` infinite". `ℝ(t)` is not
  real closed, so `S` is not defined on it. Write "in a real closure of `ℝ(t)` ordered with `t`
  infinite" (existence: `TauCeti.RealClosure.exists_realClosure`,
  TauCeti/FieldTheory/RealClosure/Basic.lean at the pin, named in prose).
- **C06.** README 201–202 and 195–196: "agrees in every field" means every ordered real closed
  field; over `ℚ` the equivalence `x ≥ 0 ↔ ∃ t, t² = x` is false, which is the point of the
  negative controls of 5.2 and 6.1. Write "in every ordered real closed field".
- **C07.** The overview names K3BlochGroups only. README "Laying out the README" asks the
  overview to name the two to five roadmaps or library areas the roadmap builds on or feeds,
  each with a clause. Name Completed/RealAlgebraicGeometry (sign determination, subresultants
  and the fixed-field Tarski-query theorem are consumed from it) and one consumer
  (MotivesAndAlgebraicCycles §7.6a or RealAnalyticGeometry) in the paragraph at README 45–50.

## Format notes

- **N01.** `MvPolynomial.exists_aeval_sumElim_eq` and `IsSemialgebraic.closure_of_isRealClosed`
  are declared inside `namespace TauCetiRoadmap.UniformQuantifierEliminationForRealClosedFields`,
  so they create the namespaces `….MvPolynomial` and `….IsSemialgebraic`. After the first, an
  `open MvPolynomial (aeval)` inside the namespace fails ("Unknown constant
  `TauCetiRoadmap.….MvPolynomial.aeval`", seen in `Probe1.lean` before `_root_` was added). The
  file is not affected because its `open` precedes the declaration. Harmless as filed; a
  `_root_.MvPolynomial.` prefix or a plain name avoids the trap for whoever extends the file.
- **N02.** References: the entry for Cohen–Mahboubi gives pages 22–23 and 31 without saying
  which version; say "pages of the LMCS version" (the reviewer reads arXiv versions). The entry
  for Bochnak–Coste–Roy could say "English edition" for the same reason.
- **N03.** The *Needs:* line of 4.1 (README 365) lists 1.2, 2.3 and 3.2; the route also forms
  finite disjunctions over vanishing patterns, which is 2.2.
- **N04.** The *Needs:* line of 2.3 (250–252) lists the three `Polynomial.reductum` names; the
  route uses only "a fixed coefficient" on each degree stratum. Either the route names the
  reductum lemma it uses or the names move to 3.1, which has them.

## Questions

- **Q1 (owner's decision, restated because it is the likeliest blocking finding upstream).**
  The draft says that 4.2 is the polynomial form of the quantifier elimination of K3BlochGroups
  §5.8 and that 6.1 and 6.2 are cases of its model completeness and completeness. It does not
  say the same of 5.2, although the instance for every real closed field is a corollary of
  quantifier elimination in the source the draft cites for it (Marker, Corollary 3.3.18, p. 98,
  derived from Theorem 3.3.15). The lessons file counts "the same result in another form" as
  an ownership duplicate, and every blocking finding of the previous family was of this kind.
  Two things would strengthen the case in body.md and *Scope*: (a) say of 5.2 what is said of
  4.2, 6.1 and 6.2; (b) state the direction of dependence that makes this roadmap the supplier:
  the three first-order statements of §5.8 follow from 4.2, 6.1 and 6.2 with the pinned
  translations `FirstOrder.Language.BoundedFormula.IsQF.exists_realize_iff_sign` and
  `exists_isQF_realize_iff_sign`, as POLY/Semialgebraic/UniformQE.lean does, whereas §5.8
  proposes back-and-forth through real closures. Is that wanted?
- **Q2.** README "Working with Mathlib" asks for a search of Zulip and open Mathlib pull requests
  before an object is specified, and for the result to be cited. Completed/RealAlgebraicGeometry
  (README 35–42) links Mathlib's real closed field API and the Zulip "Real Closed Fields Project"
  thread. The draft cites neither and body.md does not report such a search. Was it made, and
  does that project plan Tarski–Seidenberg or a uniform predicate whose shape should be followed?
- **Q3.** `topic = "math.LO"`. Completed/RealAlgebraicGeometry is `math.AG`;
  SaturationAndQuantifierElimination is `math.LO`. Layers 5–6 (projection instance, closures,
  extension of semialgebraic sets) are real algebraic geometry, and no Lean-named target is a
  first-order statement. Is `math.LO` the class wanted?

## Source issues

- Proposition 5.1.4 of Bochnak–Coste–Roy is cited for two statements whose direction it does not
  give (C03).
- Verified by reading the pages (number, printed page, content): Bochnak–Coste–Roy Theorem
  1.4.2 (p. 17), Theorem 2.2.1 (p. 26), Proposition 2.2.2 (p. 27), Proposition 4.1.1 (pp. 83–84;
  the book prints a second "Proposition 4.1.1" on p. 85, the real radical, which the page range
  excludes), Theorem 4.1.2 (p. 84), Proposition 5.1.1 (p. 97), Definition 5.1.2, Propositions
  5.1.3–5.1.4, Remark 5.1.5 and Proposition 5.2.1 (p. 98), Proposition 5.2.3 (p. 99), Proposition
  5.3.1 (p. 100); Basu–Pollack–Roy Corollary 2.73 (p. 66), Lemma 2.75 (p. 67, strict sign
  conditions, `C` the product of all members), Theorem 2.76 (p. 68), Theorems 2.80–2.81 (p. 70),
  Proposition 2.83 (p. 71), §2.5.3, Proposition 2.87, the `[0, 4]` example and Exercise 2.16
  (p. 72), Propositions 2.88–2.90 (p. 73); Marker Theorem 3.3.15 (p. 97), Corollaries
  3.3.18–3.3.19 (p. 98); Cohen–Mahboubi §5.2 (pp. 22–23) and §6.2.1 (p. 31).
- Not read: Basu–Pollack–Roy Chapter 14 and Bochnak–Coste–Roy Chapter 7, cited by chapter in
  *Beyond this roadmap* only.

## What was checked

- **Compilation.** `compile.sh` on a copy of `Suggested.lean`: 30 `sorry` warnings, no error
  (`compile.out`). 45 theorems, 1 instance, 3 definitions, 24 `#check` lines, none of a core
  type, none repeated, none under a section header; no `set_option`, no `lemma`.
- **One-tactic probes.** `rfl`, `simp`, `omega`, `tauto`, `decide`, `simp_all`, `aesop`,
  `trivial`, `ring1`, each on all 30 admitted statements in its own compile (`Probe3.lean`):
  none closes any. `exact?` was started and stopped after 15 minutes without a result; the
  claim of body.md for `exact?` was not re-verified.
- **Short proofs.** `Probe1.lean` (probes A–E) and `Probe4.lean` (probes F–I) compile without
  error; they are the evidence for F01, F02 and C01. Probes A and B also confirm the two
  statements of 3.1 as stated, with formal degrees, a general coefficient ring and no reductum.
- **Statements at degenerate cases.** 1.1 and 1.2 with empty `J`, zero members, constant
  members (`C C′ = 0`), repeated members, `0 ^ 0 = 1` in the query products; an independent
  exact test of 1.2 over the real algebraic numbers on 150 random families with zero and
  constant members (`t12.py`: 0 failures). 3.1 at `d = 0`, `P = 1`, a remainder that
  specializes to zero. 4.1, 4.2, 6.1, 6.2 with empty index types. Every hypothesis
  `IsSemialgebraic` of 6.3 and 6.4 is needed (a non-semialgebraic set has empty extension;
  counterexamples for complement, intersection with either hypothesis dropped, inclusion with
  either dropped, trace and projection), and `semialgebraicExtension_comp` holds without one.
  The Checks of 1.1, 1.2, 2.3, 3.1, 3.2, 4.1, 5.2 and 6.3 were recomputed by hand or by the
  script above; none is wrong.
- **Pins.** Every Tau Ceti name of the contracts against its cited file at `2fd255d` by
  `git grep` (43 names, all present, all in the cited files); the statements of
  `Polynomial.tarskiQuery_eq_permanencesMinusVariations_signedPsc`,
  `Polynomial.fullInverse_mulVec_tarskiQuery`, `Polynomial.signSamples`,
  `TauCeti.SignDetermination.sampleProduct`, `RingHom.strictMono_of_isRealClosed`,
  `Polynomial.roots_map_of_isRealClosed`, `TauCeti.IsSemialgebraic.closure` and the two
  sign-condition translations were read. Mathlib `IsRealClosed` at `1b1ccf4` has the three
  fields the Conventions describe; neither pin has the two `ULift` facts.
- **Owners.** Roadmaps on main by content (`Tarski–Seidenberg`, transfer, model completeness,
  extension or base change of semialgebraic sets, Artin–Lang, real Nullstellensatz,
  Positivstellensatz, real spectrum, all READMEs mentioning real closed fields): K3BlochGroups
  §5.8 (Q1), RealSurfacePeriodIndex §0.5a, MotivesAndAlgebraicCycles §7.6a,
  AlgebraicTopologyPartII, Completed/RealAlgebraicGeometry Layers 3 and 6,
  SaturationAndQuantifierElimination, ShimuraVarieties §3.4b, QuadraticFormInvariantsPartII §6.0,
  AffineMorseLefschetz Layer 5, PadicallyClosedFields Layer 4: the Scope bullets describe each
  correctly and all fourteen link targets exist on main. The 405 open pull requests by title
  keywords (real closed, semialgebraic, Tarski, quantifier, model theory, o-minimal, definable,
  Artin, Nullstellensatz, Positivstellensatz, transfer, elementary, valued, ordered): none owns
  or supplies a target; "Open PRs: none consumed" is right. Tau Ceti at the pin and on main
  `f98bd9c3c20` by content: the only instance of `HasSemialgebraicProjections` is the one for
  `ℝ`; no uniform predicate, no transfer along homomorphisms, no extension of semialgebraic sets,
  no `ULift` lemma for real closed fields. body.md's list of post-pin work is accurate and the
  README names none of it.
- **First pre-review.** Each fix claimed in the response and in the second revision of
  `prereview.md` (F01–F03, C01–C11, N01–N07, the owner's decisions on Q1–Q4, the house form, the
  proved API, the removal of the coordinate lemma of 4.2) is in the head. One residue: the house
  form still has an import that serves only `#check` lines (C02).
- **Form.** No line over 100 characters in the README or `Suggested.lean`; no code span broken
  across lines; every Lean-like code span of the README occurs in `Suggested.lean`; no PR number,
  no status word, no reference to notes or scripts in the three filed files; `metadata.toml`
  has only `topic`; body.md counts (46 Lean-named statements, 30 admitted of which 12 headlines,
  15 proved, 1 instance, 30 `sorry`, 3 definitions, no copies), supplier list, depends-on (none)
  and title line agree with the head; lean-POLY at `ee86ee8` has the six cited modules, without
  `sorry`.
- **Not checked.** The upstream state of Mathlib pull requests and Zulip (Q2).

## Response to pre-review 2

Each item was verified against the head before it was answered. `Suggested.lean` compiles at the
pins with 11 `sorry` warnings and nothing else; `final-check.sh` reports errors=0, otherwarn=0.

- **F01.** Fixed. 5.1 is the polynomial identity `MvPolynomial.exists_aeval_X_C_eq`, with the
  evaluation along a ring homomorphism as a second statement `MvPolynomial.eval_map_aeval_X_C`
  (for every integer model, with no existential); both are proved API. The routes of 6.1 and 6.4
  are rewritten to use the evaluation over `R′` explicitly, 5.1 is in the *Needs* of 6.4, and 5.1
  has a negative control over the field with two elements.
- **F02.** Fixed. `exists_sign_eval_eq_iff_tarskiQuery` and
  `semialgebraicExtension_subset_semialgebraicExtension_iff` are proved from admitted statements
  and are called derived in the README, the module docstring and body.md.
- **C01.** Fixed, and extended. The five statements are proved (probes A–E, recompiled in the
  draft); 3.1 names the private lemmas of Thom.lean. The same test was applied to the remaining
  admitted statements, and twelve more had proofs of at most about twenty lines: the two
  statements of 1.1, the five of 2.3 (the analogues of pinned fixed-field lemmas of Basic.lean
  and RootCount.lean), and for extensions complements, intersections, composition and finite
  sets, each from the independence of the description. Counts: 47 Lean-named statements, 11
  admitted, 25 proved from the pins, 10 derived, 1 instance.
- **C02.** Fixed. The import is `TauCeti.Geometry.RealAlgebraic.Semialgebraic.Basic`; the four
  `#check` lines are gone and the four names are in docstrings with their files. The imports are
  the eleven Tau Ceti modules that declarations or proofs use, and the `#check` lines pin only
  route tools of admitted targets that no proof in the file uses.
- **C03.** Fixed in both places (inclusions bullet and emptiness criterion).
- **C04.** Fixed. The route of 6.4 is rewritten step by step and names the change of universe;
  it uses 2.2, 4.2, 5.1, 6.1 (change of universe) and 6.3, and no longer 5.2. The Layer 6
  *Dependencies* line has 4.2 → 6.1, 5.1 → 6.1, 4.2 → 6.2, 4.2 → 6.4 and 5.1 → 6.4.
- **C05.** Fixed: a real closure of `ℝ(t)` ordered with `t` infinite, with the file of Tau
  Ceti's existence theorem in prose.
- **C06.** Fixed in both places.
- **C07.** Fixed: the overview names Completed/RealAlgebraicGeometry as supplier and
  MotivesAndAlgebraicCycles §7.6a and AlgebraicTopologyPartII as consumers.
- **N01.** Not changed. The two names are the names intended in Tau Ceti, the `open` of the file
  precedes them, and the declarations added after them compile; a `_root_` prefix would put
  roadmap declarations outside the roadmap namespace.
- **N02.** Fixed: the Bochnak–Coste–Roy and Cohen–Mahboubi entries say which version the pages
  follow.
- **N03.** Fixed: 2.2 is in the *Needs* of 4.1.
- **N04.** Fixed: the proofs of 2.3 do not use the reductum; its names are in 3.1 only, and the
  route of 2.3 names the coefficient of index `d`.
- **Q1.** Applied as settled in ROADMAP_PLANS.md §7: the boundary stays. The Summary, 4.2, 5.2,
  6.1, 6.2, *Scope and ownership* and body.md say that 4.2, 5.2, 6.1 and 6.2 are forms or
  corollaries of K3BlochGroups §5.8 and not independent of it, each with its route from that
  section through the pinned translations; 5.2 has that route written out. Part (b), a statement
  that the three theorems of §5.8 follow from 4.2, 6.1 and 6.2, is not in the README; it is left
  to the owner.
- **Q2, Q3.** Not decided; left to the owner. The draft is unchanged on both points.
