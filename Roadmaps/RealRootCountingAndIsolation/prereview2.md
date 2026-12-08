# Second pre-review: RealRootCountingAndIsolation

Reviewed: `README.md` (974 lines), `Suggested.lean` (664 lines), `body.md`, `metadata.toml`; then
`prereview.md` and its response. Pins: Mathlib `1b1ccf4`, Tau Ceti `2fd255d`; Tau Ceti main
`f98bd9c` (2026-12-07; `92cc747` is an ancestor); roadmaps `upstream/main` `77d86a980`
(2026-12-08); open pull requests from `open-prs.tsv` (405 entries). Scratch:
`/ufs/braams/TauCetiRoadmap/scratch_poly/work/prereview2/RealRootCountingAndIsolation/`.

## Verdict

CHANGES NEEDED.

## Summary

No Lean statement is false: all 38 admitted statements were tested again at small and degenerate
cases with exact arithmetic, and every number in the Checks that was recomputed agrees. Three
items block filing. An open pull request filed on 2026-12-07 defines a `mobiusTransform` that is
a special case of the one owned here, and `body.md` says no open pull request overlaps (F01).
Four route sentences are false or meaningless as written, and the routes of 6.4 and 7.1 use the
archimedean property in a field where it has not been proved (F02). The entries of Hermite's
matrix, on which all of Layer 4 rests, are a prose corollary whose route has three steps that
nobody owns (F03). The fixes of the first pre-review are all in the head, with two leftovers
(C02, C03).

## Findings

### F01 (P2) An open pull request owns a special case of `mobiusTransform`, under the same name

Evidence.
- Open pull request #4688, "Add RouthHurwitzAndStablePolynomials roadmap: Routh–Hurwitz,
  Hermite–Biehler, Schur–Cohn" (created 2026-12-07T18:46Z, after the survey behind `body.md`),
  section 4.1 and its `Suggested.lean:193`:
  `def mobiusTransform (p : ℝ[X]) : ℝ[X] := ∑ k ∈ Finset.range (p.natDegree + 1),
  C (p.coeff k) * (X + 1) ^ k * (X - 1) ^ (p.natDegree - k)`.
- `Suggested.lean:407` here: `mobiusTransform f α β γ δ = ∑ᵢ C fᵢ * (C α * X + C β) ^ i *
  (C γ * X + C δ) ^ (natDegree f - i)` over a commutative ring. The definition of #4688 is
  `mobiusTransform p 1 1 1 (-1)` over `ℝ`. Both land in the `TauCeti` namespace under one name
  with different arities.
- `body.md:28`: "Open PRs: none consumed and none overlapping."
- The same pull request proves the Hermite–Biehler theorem, which `README.md:911–912` lists under
  *Beyond this roadmap*.
- A second neighbour that `body.md:28` under-describes: open pull request #3468
  (PositiveOperatorsAndMuntzTheorems), 3.2, `countP_roots_bernsteinPoly_le`: the zeros of
  `∑ₖ f(k/n) bₙ,ₖ` in `(0, 1)`, with multiplicity, are at most the sign changes of
  `f(0), …, f(1)`. That is Descartes' bound of 5.2 on `[0, 1]` in Bernstein form, by the same
  substitution `u = x/(1 − x)`. It is not a special case of 5.2 as stated, because 5.2 fixes the
  Bernstein degree at `natDegree f` and `Bₙ f` can have lower degree (see Q01).

Smallest fix. Keep the general definition here. In *Scope and ownership* add one bullet in prose,
without link, Lean name or status word: the roadmap on Routh–Hurwitz criteria and stable
polynomials uses the transform `∑ cₖ (X + 1)ᵏ (X − 1)ⁿ⁻ᵏ`, the case `(α, β, γ, δ) =
(1, 1, 1, −1)` of 5.1 over `ℝ`, and owns Hurwitz and Schur stability and the Hermite–Biehler
theorem; and one bullet for the Pólya–Schoenberg bound of the roadmap on positive operators
(Bernstein form on `[0, 1]`, Bernstein degree `n`). In `body.md` replace the *Open PRs* sentence
by these two entries with their numbers, say that neither is consumed (no depends-on line), and
propose in the description that #4688 take its transform as the instance of 5.1 or that one of
the two names change.

### F02 (P2) Route sentences that are false as written, and an unproved archimedean step

Evidence.
- 2.2, `README.md:174–176`: "the coefficient pairs `(aᵢ, aᵢ₊₁)` with a variation in `f(x)` and
  those in `f(−x)` are disjoint after removing zeros, counted on the reduced coefficient list".
  For `x² − 1` the reduced list is `[−1, 1]` for `f(x)` and for `f(−x)`, and both have their
  variation on that one pair: `1 + 1 = 2`, while "disjoint" would give at most `1`. The bound
  holds (`2 ≤ 2`; 19530 polynomials of degree at most `5` with coefficients in `{−2, …, 2}`, no
  violation) for another reason.
- 6.2, `README.md:637–638`: "The Möbius map `z ↦ (z − a)/(b − z)` sends the diameter disc onto
  the closed half plane `Re ≤ 0`". The midpoint goes to `1`. The disc goes to `Re ≥ 0`; it is the
  complement of the open disc that goes to `Re ≤ 0`, which is what Proposition 2.39 needs and
  what Basu–Pollack–Roy's proof says (p. 371: "the image of the complement of `C(ℓ, r)`").
- 4.4, `README.md:476`: "the bilinear form `(u, v) ↦ Tr(f′ g u v / f)`" has no meaning in
  `K[X]/(f)`.
- 6.4, `README.md:701–703`, and 7.1, `README.md:744–746`: the routes pass to a real closure
  `R̃` of `K` and then say "the archimedean property gives `N` with `2(b − a)/2ᴺ` below" the
  minimum root distance. That distance is an element of `R̃`, and `Archimedean K` says nothing
  about `R̃` until one proves that a real closure of an archimedean field is archimedean; no
  such statement is at the pin (`git grep Archimedean 2fd255d -- TauCeti/FieldTheory/RealClosure`
  is empty) and none is a target here. lean-POLY at `41d413c` does not go this way: it embeds `K`
  in `ℝ` (`POLY/RealRoots/Isolation.lean:816–820`, `Vincent.lean:112–118`).

Smallest fix.
- 2.2: "two consecutive nonzero coefficients `aᵢ, aⱼ`, `i < j`, carry a variation in exactly one
  of `f(x)`, `f(−x)` when `j − i` is odd, and in at most both when `j − i` is even, so they
  contribute at most `j − i`; the gaps sum to `deg f − ord₀ f`" (or Mignotte's induction on the
  number of zero coefficients, pp. 198–199).
- 6.2: "sends the complement of the open diameter disc into the half plane `Re ≤ 0`".
- 4.4: "the coefficients of `Bez(f, r)` in the Horner basis are the coefficients `s_{i+j}` of the
  expansion of `r/f` at infinity (Proposition 9.20); for `r = f′ g % f` these are the traces of
  `g Xⁱ⁺ʲ`, since `f′ g / f = ∑ₖ Tr(g Xᵏ) X⁻ᵏ⁻¹` (Proposition 4.55) and `r/f` differs from
  `f′ g/f` by a polynomial; `H` is the change from the Horner basis to the monomial basis".
- 6.4 and 7.1: make the embedding into `ℝ` the route: `K` archimedean embeds in `ℝ` by Mathlib's
  `ConditionallyCompleteLinearOrderedField.inducedOrderRingHom` (strictly monotone), `ℝ` is real
  closed (Mathlib's instance in `Mathlib/FieldTheory/IsRealClosed/Real.lean`) and archimedean,
  and `intervalSignVariations_map` transfers `V`. The contract at `README.md:842–843` already
  names this as "an alternative"; drop the real closure from 6.4 and 7.1 (Needs, Dependencies of
  Layer 6, contract line 869–870).

### F03 (P2) The entries of Hermite's matrix are a prose corollary with unowned steps

Evidence.
- 4.1, `README.md:356–367`: the formula `∑ μ(α) g(α) αʲ⁺ᵏ` for the image of an entry is a "prose
  corollary" of ZeroDimensionalIdeals 2.3. The routes of 4.2 (`Vᵀ D V`), 4.3 and 4.4 all start
  from it.
- ZeroDimensionalIdeals 2.3 on main states `charpoly_lmul_eq_finprod` for `MvPolynomial σ K ⧸ I`
  over an algebraically closed `K`, with `pointMultiplicity I a` (2.1: the dimension of a
  localization), and derives the trace formula inside its route. To reach 4.1 one needs
  (i) `L ⊗ AdjoinRoot f ≅ AdjoinRoot (f.map _)` and an algebra isomorphism of the latter with
  `MvPolynomial Unit L ⧸ (f)`, compatible with multiplication maps; (ii) the points of that
  ideal are the roots; (iii) `pointMultiplicity (f) α = rootMultiplicity α f`. The README
  asserts (ii) and (iii) in one clause ("whose point multiplicities are the root
  multiplicities", line 365) and gives no route for any of the three. Step (iii) appears on main
  only as a Check of ZeroDimensionalIdeals 2.1 for `x²(x − 1)`. This is a connection between
  two developments that nobody builds.
- The first pre-review (F03) asked to name the owner and say how the forms differ "or derive
  4.1 from it in the route"; the response removed the Lean name and did neither derivation.
- lean-POLY proves the formula directly (`POLY/RealRoots/Hermite.lean:210`,
  `algebraMap_hermiteMatrix_apply`, from `algebraMap_trace_mk`), not through point
  multiplicities.

Smallest fix. State the formula in `Suggested.lean` in the multiset form of lean-POLY,
`algebraMap K L (hermiteMatrix f g j k) = ((f.map (algebraMap K L)).roots.map fun α =>
aeval α g * α ^ (j + k : ℕ)).sum` (no hypothesis on `f` or on the characteristic; multiplicity is
carried by the multiset), as a target of 4.1 with a route of its own: over `L` write
`f = c ∏ (X − αᵢ)`; in the basis `1, (X − α₁), (X − α₁)(X − α₂), …` of `L[X]/(f)`
multiplication by `X` is triangular with diagonal `α₁, …, αₙ`, so multiplication by `h` has
trace `∑ h(αᵢ)`; `LinearMap.trace_baseChange` descends to `K`. Keep ZeroDimensionalIdeals 2.3 in
*Scope* as the multivariate statement over an algebraically closed field and say that 4.1 is its
one-variable form over any field, with roots in place of points. This is a different statement
in a different carrier, not a second owner. If the owner prefers to keep it prose, the three
steps (i)–(iii) must be written as prose targets with routes.

## Small corrections

- C01. 6.2, second part (`Suggested.lean:588–592`, `README.md:632–635`): `Squarefree f` is not
  used by the route. With the roots counted with multiplicity the statement holds without it:
  `(f.map _).roots.countP (· ∈ circumscribedDiscs a b) = 1`, `f(a) ≠ 0`, `f(b) ≠ 0` give
  `V_{a,b}(f) = 1`, by `signVariations_eq_countP_not_mem_sector` of 6.1, which is already in
  that form. Checked: `(x − 1/2)(x² + 100)²` on `[0, 1]` has `V = 1`; 121 random cases that are
  not squarefree and 4456 that are, no failure. The `∃!` form with `Squarefree` is strictly
  weaker. The Check "`(x − 1/2)²` … so squarefreeness is needed" then reads "the root is counted
  with multiplicity". Not required, but stronger still and without the endpoint condition: "no
  root in the open diameter disc gives `V = 0`" and "exactly one root, with multiplicity, in the
  union of the open circumscribed discs gives `V = 1`", for `a ≠ b` (5524 random cases, roots at
  `a`, `b` and on the circles included, no failure; `(x − 1/2)(x − 1)` on `[0, 1]` has `V = 1`).
  The closed-disc statements of the source follow from these (see Q02).
- C02. `README.md:843` and `:870` refer to "7.2". Layer 7 has only 7.1 (leftover of the first
  round).
- C03. `*Needs:*` lines that do not match the routes.
  2.3: the route and the prose targets use Mathlib's
  `Polynomial.roots_countP_pos_le_signVariations`, not a theorem of 2.2.
  3.1 lists `TauCeti.Sturm.signVariationsAt_const`, which only the route of 3.3 uses (constant
  signs between roots; it assumes a real closed field).
  3.3 uses `signVariationsAt_const`, `TauCeti.Sturm.exists_signVariationsRight` and
  `TauCeti.Sturm.exists_signVariationsLeft` (to pass from one-sided variations to nearby
  points); they are listed under 3.1 and 3.2.
  3.4 says "3.1, 3.2"; its route uses 3.3 and `TauCeti.RealClosure.exists_realClosure`. The
  embedding given by `exists_realClosure` is already `StrictMono`, so
  `RingHom.strictMono_of_isRealClosed` has no role in the route as written: say where it is used
  or drop it from 3.4 and from the contract.
  4.2: "the rank of a matrix does not change under a field extension" is Tau Ceti's
  `Matrix.rank_map` at the pin (`TauCeti/LinearAlgebra/Matrix/Rank.lean:157`), and the
  invertible Vandermonde block is Mathlib's `Matrix.det_vandermonde_ne_zero_iff`; neither is
  named.
  6.4: uses `intervalSignVariations_map` (5.2) and the embedding of F02. 7.1: the same.
- C04. `hornerMatrix` (4.1, `README.md:352–354`). "its determinant is `±lc(f)ⁿ`" is used by the
  Remark of 4.4 and has neither a Lean name nor a route nor a definite sign. It is
  `(−1)^(n(n−1)/2) lc(f)ⁿ` (the matrix is zero below the antidiagonal, with `lc f` on it):
  `−8` for `2x³ − x + 5`, `−4` for `2x² − 3x + 1`, `−1` for `x² − 1`, `3` for `3x + 4`. State it
  with the sign, as a proved API lemma or a prose target with this route. Also say what the
  columns are in the vocabulary of the pinned libraries: column `a` is the coefficient vector of
  `Polynomial.divX^[a + 1] f` (Mathlib's `Polynomial.divX`; Tau Ceti's
  `Polynomial.coeff_iterate_divX` in `TauCeti/Algebra/Polynomial/DivX.lean` at the pin, whose
  docstrings call these the Horner steps).
- C05. `bernsteinBasis` has one theorem and one remark. The theorem
  `intervalSignVariations_eq_signVariations_of_eq_sum` takes coefficients `c` with
  `f = ∑ cᵢ Bᵢ` as a hypothesis, and the Summary speaks of "the Bernstein coefficients of `f`",
  but no target says that such `c` exist and are unique (Basu–Pollack–Roy, Corollary 10.29,
  p. 362). Add that target (for `a ≠ b`: the `bernsteinBasis n a b i`, `i ≤ n`, are a basis of
  the polynomials of degree at most `n`), and the relation to Mathlib for all `a ≠ b`, not only
  `[0, 1]`: `bernsteinBasis n a b i` is `bernsteinPolynomial K n i` composed with
  `(X − a)/(b − a)`.
- C06. `body.md`, "Related Tau Ceti work after the pin" misses declarations of main that bear on
  Layer 4:
  `AdjoinRoot.map_trace_mk_eq_sum_roots_of_splits`
  (`TauCeti/RingTheory/AdjoinRoot/Trace.lean`, added 2026-12-03): for monic `g`,
  `φ (trace (mk g f)) = ((g.map φ).roots.map (f.map φ).eval).sum` in a domain where `g` splits,
  which is the entry formula of 4.1 for monic `f`; with `AdjoinRoot.trace_mk_eq_sum` and Newton's
  identities in the same file.
  `IsAdjoinRootMonic.traceDualBasis_lastCoeff`
  (`TauCeti/Algebra/Algebra/Frobenius/IsAdjoinRoot.lean`, added 2026-12-05) and
  `TauCeti/Algebra/Algebra/Frobenius/AdjoinRoot/DualBasis.lean` (added 2026-12-02): the Horner
  tails `divX^[i + 1] f` as the dual basis of the power basis, the basis behind 4.4.
  With F03 fixed as proposed, the entry formula stays a target here (main has it for monic `f`
  only, a special case); say so in that paragraph.
- C07. 2.2, `README.md:170–172`: Mignotte's Proposition 5.7 (p. 199) assumes that all roots are
  real and nonzero, and works over `ℝ`. The bullet cites it without qualification, while the
  bullet above says "for `f(0) ≠ 0`". Add "for real polynomials with nonzero roots".
- C08. Scope does not name the nearest Tau Ceti object to `fourierSequence`: at the pin,
  `Polynomial.derivativeSign p x k = sign ((derivative^[k] p).eval x)`
  (`TauCeti/Algebra/Polynomial/Thom/Basic.lean`), with Thom's lemma and Thom encodings on the
  same list `p, p′, …, p⁽ⁿ⁾` (RealAlgebraicGeometry, Layer 1). `signVariationsAt (fourierSequence
  f) c` is the number of variations of `k ↦ derivativeSign f c k`, `k ≤ deg f`. Name it in
  *Not owned here*; no pin is needed since no statement uses it.

## Format notes

- N01. `README.md:917–918`, "written … against later Mathlib and Tau Ceti revisions": the
  owner's rule keeps "later revisions" out of the README. Write "against its own pins".
- N02. References: the Basu–Pollack–Roy entry gives the edition but not that the page numbers
  follow the printed Springer 2006 volume. The authors' posted revision of the second edition
  has other page numbers, and that is the copy the upstream reviewer will open. Add "page
  numbers of the printed second edition". For Mignotte say that the pages are those of the
  English edition of 1992.
- N03. `HasPolynomialIntermediateValue` is a predicate used once, in the statement of 1.1, and
  wraps one line. The README of the repository ("never wrap a one-line bound in a new
  predicate") favours writing the property out in
  `isRealClosed_iff_hasPolynomialIntermediateValue`. If it stays, its three Checks are enough.
- N04. Line lengths (none over 100), code spans (none broken; every Lean-like span of the README
  occurs in `Suggested.lean`), `metadata.toml` (`topic = "math.AG"`, as RealAlgebraicGeometry),
  house form of `Suggested.lean`, counts in `body.md` (42 theorems, 38 `sorry`, 4 proved, 11
  owned definitions, 1 copy, 14 headline names in the docstring), no "(script)" and no reference
  to notes in the three filed files: nothing to change.

## Questions

- Q01. 5.2 fixes the Bernstein degree at `natDegree f`; the source has "`P` of degree `≤ p`"
  (Proposition 10.27, p. 361), and the open roadmap on positive operators needs degree `n` for
  `Bₙ f` (F01). A transform with an explicit formal degree `n ≥ natDegree f` would cover both
  and survive specialization of coefficients. Keep `natDegree`, or add the degree parameter
  before filing?
- Q02. C01 offers three forms of the second part of the three-circles theorem (as filed;
  multiplicity count without `Squarefree`; open discs without the endpoint condition). The last
  is the strongest and makes the correction of the source unnecessary. Which one is the target?
- Q03. Carried from the first round and still open: ZeroDimensionalIdeals 3.1–3.2 covers the
  signature of 4.3 over `ℝ` in several variables. The draft says so in *Scope*. No change asked.

## Source issues

- Basu–Pollack–Roy, Theorem 10.44, p. 371 (printed; PDF page 377): read again. The discs
  `C`, `C₁`, `C₂` are closed and `P` is "separable"; the second part is false for `x − 1` on
  `[0, 1]` (`V = 0`). The README's description of the misprint is accurate. Affects the result.
- McNamee, Theorem 3.3.3, p. 56: no hypothesis on multiple roots; `(x² − x − 1)²` keeps `2`
  variations for `m ≤ 11` (recomputed). Akritas, Theorem 7.3.8, p. 366, has "without multiple
  roots". Affects the result; the draft is right.
- No other discrepancy. Not a source issue but a citation one: C07.

## What was checked

- Compilation at the pins (`S0.lean`): 38 `sorry` warnings, no other message.
- One-tactic probes on all 38 `sorry`: `simp`, `omega`, `ring`, `simp` with all owned
  definitions, `simp_all`, `decide` (`S1a`), `rfl` (`S1b`): none closes. `exact?` on the ten
  statements that involve no owned definition or are closest to library lemmas (`S2`): none
  closes (`IsNormal.mul` timed out, which is not a closure). A run of `exact?` on all 38 did not
  finish in ten minutes and proves nothing.
- `pp.numericTypes` on `vincent`, `countP_roots_between_convs_le_one`, 6.3, 6.4, 4.2, 4.3, the
  Bernstein form, 3.2 and five definitions: casts and binders as intended (`(2 : K) ^ N`,
  `↑k`, `(1 : K) ≤ b`, indices of the matrices in `ℕ`).
- Statements, exact arithmetic in `python3 -I` (`t1.py`, `t2.py`, `t3.py`), no failure:
  reflection bound (19530 cases, zero polynomial and constants included); split equality,
  parity criterion and Descartes parity (4000); `Der(f)` at `0`, `±∞`, one-sided variations with
  multiplicities, Budan–Fourier for `a ≤ b` with roots of `f` and of its derivatives at the ends
  (27265 pairs) and on half-lines; roots and multiplicities of the interval transform, `a = b`
  included (3000); Hermite–Bezout congruence over `ℚ`, `𝔽₂`, `𝔽₃`, `𝔽₅`, `𝔽₇` (300 each,
  non-monic `f`, constants, `g = 0`, `deg g ≥ deg f`); rank formula exhaustively over `𝔽₅` in
  degrees 2–4 with `deg g ≤ 2` (96875), `𝔽₃` in degrees 1–2 (324), `𝔽₇` in degree 5 with
  constant `g` (117649), and its failure over `𝔽₃` in degree 3 (54 of 729); three circles, both
  parts, either order of `a, b` and `a = b` (24551 and 4456); 6.3 with roots at the endpoints
  (21146); Vincent with integer, non-integer and terminated continued fractions.
- Checks recomputed and found correct: all of 2.1–2.3, 3.1–3.4, 4.1–4.4, 5.1–5.2, 6.1–6.4, 7.1
  that carry a number (among them `Her(2x² − 3x + 1, x² + 1)`, the four Horner matrices, the six
  Bezout examples, `N = 3` and `N = 2` in 6.4, the counts `3, 2, 2, 1, …` in 7.1, the divergent
  convergents `0, 2, 2/9, 66/41, 322/1193`).
- Sources, printed pages read in the PDFs: Basu–Pollack–Roy pp. 34, 37, 44, 45, 47, 48, 49, 127,
  128, 129, 130, 131, 326, 327, 329, 334, 337, 338, 361, 362, 363, 371, 372, 373, 374 (every
  locator of the README; the sign of the Bezoutian of Notation 9.3 agrees with the copied
  `bezout`); Bochnak–Coste–Roy pp. 9, 109, 110; Prestel–Delzell pp. 14, 15; Mignotte pp. 196,
  197, 198, 199, 202, 204; Akritas p. 366; McNamee p. 56. All numbers and pages agree.
- Owners. Roadmaps on `upstream/main`, by content (Descartes, Budan, Fourier sequence, Vincent,
  three circles, Hermite form, trace form, Bezoutian, Hankel, Newton sums, Bernstein basis,
  normal and log-concave polynomials, real closed, maximal real, intermediate value, sign
  variation, real roots, bisection, isolation, rule of signs, signature and real embeddings):
  no owner of a target; cited sections exist with the cited content (HypergeometricMotives 3.8,
  `bezout` verbatim; ZeroDimensionalIdeals 2.3, 3.1, 3.2; QuadraticFormInvariantsPartII 6.0;
  EffectiveDiophantineMethods 0.2; ComputationalNumberTheory 4.19; RealAlgebraicGeometry Layers
  1 and 3). Open pull requests: titles of all 405, contents of #4688, #3337, #3353, #3365,
  #3468, #3499, #3501, #3305 (found: F01). Tau Ceti at the pin and at main, by content, for each
  owned definition and target (found: C04, C06, C08; nothing for Layers 1, 2, 3, 5, 6, 7).
  Mathlib at the pin: `RuleOfSigns.lean`, `Data/List/SignVariations.lean`,
  `FieldTheory/IsRealClosed/` hold none of the targets.
- Pins: the Tau Ceti names and paths of the supplier contract exist at `2fd255d`;
  `tarskiQuery p q` takes the roots from `p`; `isAlgClosed_quadraticAlgebra` is a scoped
  instance, used only in prose.
- Prior formalization: commit `41d413c` is on `origin/main` of lean-POLY; the statements named
  in the README section were read there (`vincent` for `SimpContFract`, `rank_hermiteMatrix`
  with the characteristic hypothesis, `intervalSignVariations_map`, `IsNormal` variant, the
  inequality at `−∞`, the second part of three circles). The sentences match.
- First pre-review: each fix of its response is in the head (house form; Mathlib continued
  fractions; `f ≠ 0` and `T ≠ 0` dropped; `a ≤ b`; locators; named Checks; proved API). Not
  carried through: C02 here (a reference to the deleted 7.2), and its F03, see F03 here.

Not verified.
- The routes of 3.2, 3.3, 4.3 and 6.1 were read for plausibility only.
- Open pull requests other than the eight read were judged by title.
- `exact?` on the 28 statements that involve owned definitions.

## Response to pre-review 2

Every item was verified before it was answered. Scratch:
`/ufs/braams/TauCetiRoadmap/scratch_poly/work/RealRootCountingAndIsolation/fix2/` (the files of
#4688 and #3468 read through the API, the edit scripts, the probes and `checks_fix2.py`).

**F01.** Corrected. #4688 (head `f0f1abc`) was read: its `mobiusTransform (p : ℝ[X])` is our
transform at `(1, 1, 1, −1)` over `ℝ`, the same sum term by term. Our definition is kept, since
Layers 5–7 need the four parameters, and renamed `homographicTransform` (with
`eval_homographicTransform`, `countP_pos_roots_homographicTransform`), so the two declarations
cannot clash. *Scope* names the roadmap on Routh–Hurwitz criteria and its §4.1 with this relation,
and the roadmap on positive operators, §3.2, with the relation to 5.2 (the Bernstein-form bound is
not a target here). Hermite–Biehler is taken out of *Beyond this roadmap*. `body.md` lists both
pull requests under "Related open PRs"; neither is consumed, so there is no dependency block.

**F02.** Corrected, each route from the lean-POLY proof. 2.2: induction on the number of nonzero
coefficients with `Polynomial.signVariations_eq_eraseLead_add_ite` (a pair of consecutive nonzero
coefficients contributes at most its gap). 6.2: the roots of the transform are the images of the
roots under `z ↦ (z − a)/(b − z)`, which sends the complement of the open diameter disc into
`Re ≤ 0`. 4.4: Proposition 9.20 for a general `r` (`Bez(f, r) = H S H`), then Proposition 4.55
with 4.1; the general formula was tested on 60 random cases. 6.4 and 7.1: the embedding into `ℝ`
(`ConditionallyCompleteLinearOrderedField.inducedOrderRingHom`), as lean-POLY does; the real
closure is gone from both, from the Dependencies of Layer 6 and from the contract.

**F03.** Corrected. 4.1 has the Lean-named target `algebraMap_hermiteMatrix_apply` in the
multiset form, without hypothesis on `f`, and a route of its own at the pins: power basis, the
matrix of multiplication by the root with characteristic polynomial `f/lc(f)`, and the trace of
`h(B)` as the sum over the characteristic roots. That last step is a Tau Ceti lemma only after
the pin, so the README states it as a prose target and derives it from the pinned
`Matrix.det_aeval_eq_prod_roots_charpoly` and Mathlib's `Matrix.trace_eq_sum_roots_charpoly`.
ZeroDimensionalIdeals 2.3 is named in *Scope* as the multivariate neighbour and is not consumed.
Section numbers are unchanged.

**C01.** Not changed: this is Q02, an owner question. The statement as filed is true and its
Checks fit it.

**C02.** Corrected (both references to 7.2).

**C03.** Corrected: the *Needs* lines of 2.2, 2.3, 3.1–3.4, 4.1, 4.2, 6.4 and 7.1 follow the
routes. `RingHom.strictMono_of_isRealClosed` had no role and is removed from 3.4, the contract and
the docstring; `Matrix.rank_map` and `Matrix.det_vandermonde_ne_zero_iff` are named in 4.2.

**C04.** Corrected: `det_hornerMatrix` states `(−1)^(n(n−1)/2) lc(f)ⁿ` as a Lean-named target with
a route, the Remark of 4.4 cites it, and the columns are described through `Polynomial.divX`.

**C05.** Corrected: `existsUnique_eq_sum_bernsteinBasis` (Corollary 10.29, p. 362, read) is a
target, stated over an ordered field because the statement fails in characteristic `2`;
`bernsteinBasis_eq_comp` (all `a ≠ b`) is proved in `Suggested.lean`.

**C06.** Corrected in `body.md`, with the dates of the files on main checked (`Trace.lean`
2026-12-02, the theorem 2026-12-05; `DualBasis.lean` 2026-12-02; `IsAdjoinRoot.lean` 2026-12-04).

**C07.** Corrected. **C08.** Corrected (`Polynomial.derivativeSign` in *Scope* and the contract).

**N01, N02.** Corrected. **N03.** Corrected: the property is written out in
`isRealClosed_iff_forall_exists_isRoot_Ioo`; there are 10 owned definitions. **N04.** Nothing to
change.

**Q01, Q02, Q03.** Not decided; the draft is unchanged on these points.

Result: 46 theorems, 41 `sorry`, 5 proved; `final-check.sh` reports errors=0, otherwarn=0. No
one-tactic probe closes the four changed or added targets.
