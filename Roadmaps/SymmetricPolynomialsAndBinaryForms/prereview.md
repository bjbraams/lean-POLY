# Pre-review (PR-K): SymmetricPolynomialsAndBinaryForms

Independent pre-review of the draft `~/lean-POLY/Roadmaps/SymmetricPolynomialsAndBinaryForms/`
(README.md, Suggested.lean, metadata.toml, body.md) at the submission pins (Mathlib `1b1ccf4`,
Tau Ceti `2fd255d`), against roadmaps on main as fetched (`upstream/main` = `2e1ba6138`) and the
383 open pull requests listed by the GitHub API on 2026-12-07. Scratch files:
`/ufs/braams/TauCetiRoadmap/scratch_poly/work/prereview/SymmetricPolynomialsAndBinaryForms/`
(`S.lean`, `N.lean`, `P.lean`, `Q.lean` with outputs, `checks.py`).

Verdict: CHANGES NEEDED

**Summary.** One Lean-named headline is false as stated: the sum formula of 4.5 drops the
faithfulness that Benson, Smith, ReflectionInvariantTheory 3.6 and lean-POLY all carry, and a group
with a nontrivial kernel and a reflection in its image refutes it. Six headlines or definitions
have an owner on main or at the pin that the draft does not name: the invariants of the
alternating group (GroebnerGeometry 5.6), `linearSubst` (Tau Ceti at the pin), freeness over a
homogeneous system of parameters (ReflectionInvariantTheory 1.2), Newton's identity for `h`
(SymmetricFunctions 1.4), partitions in a box and their symmetry (PeckOrdersAndGaussianUnimodality
4.1–4.2 with ArithmeticStatisticsPartIV 3.2), and power sums determining a tuple
(ClassicalArithmeticCompletion 6.9). The other generalizations beyond lean-POLY that the drafting
agent flagged hold: `∏ dᵢ = |G|` over every field, the Jacobian over every field, and `n!` a
non-zero-divisor each have a complete argument and pass the degenerate and modular cases tried.
`Suggested.lean` compiles at the pins with 33 `sorry` warnings and nothing else. There are 7
findings (1 P1, 6 P2), 10 small corrections and 3 format notes.

## Findings

1. **F01 (P1)** `sum_degrees_eq_add_card_pseudoreflections` is false without faithfulness

   Suggested.lean:376–380 has `[Invertible (Fintype.card G : K)]`, `IsBasicInvariants ρ f d` and no
   `Function.Injective ρ`; the right side counts group elements,
   `Nat.card {g : G // Module.finrank K (V ⧸ (ρ g).fixedSubmodule) = 1}`. README 485–486 says "No
   faithfulness is needed: the kernel of `ρ` contains no pseudoreflection and does not change the
   invariants." The kernel contains no pseudoreflection, but every element of a coset `s · ker ρ`
   of a pseudoreflection `s` has the same image and is counted, so the count is
   `|ker ρ|` times the number of pseudoreflections of `ρ(G)`.

   Counterexample: `K = ℚ`, `V = K`, `G = ℤ/2 × ℤ/2` acting by `(a, b) ↦ (−1)^a`. `|G| = 4` is
   invertible, `Sym(V*)^G = K[x²]`, so `f = (x²)`, `d = (2)`, `n = 1` is a system of basic
   invariants. The elements with `ρ g = −1` are `(1, 0)` and `(1, 1)`, so `N = 2`, and the
   statement reads `2 = 1 + 2`.

   The sources agree: Benson, Theorem 7.2.1, p. 83, assumes a faithful representation; Smith,
   Proposition 4.4.3, p. 103, a faithful representation in characteristic `0`;
   ReflectionInvariantTheory 3.6 states `Σ dᵢ = n + N` for `G` acting faithfully, `N` counting
   pseudoreflections "as group elements"; lean-POLY's
   `sum_sub_one_eq_card_of_bijective_aeval` (POLY/Invariants/ShephardTodd.lean:381 at `ee86ee8`)
   has `hρ : Function.Injective ρ`. The Check at README 509 (`ℤ/2` acting trivially, `1 = 1 + 0`)
   has trivial image and cannot see the failure.

   Smallest fix: add `(hρ : Function.Injective ρ)` (the lean-POLY form); delete the sentence at
   README 485–486; replace the Check at 509 by the counterexample above as the negative control
   for faithfulness; correct the Summary (README 19–20), the route sentence "Reduce to the faithful
   image", and body.md ("the sum formula without faithfulness"). If the nonfaithful form is
   wanted, count in the image: `Nat.card {s : ρ.range // …}`.

2. **F02 (P2)** The invariants of the alternating group (3.3) are owned by GroebnerGeometry 5.6

   GroebnerGeometry 5.6 (on main, README lines 1104–1110) asks, "For the alternating group, in
   characteristic different from `2` and for `n ≥ 2`", for "the presentation of the invariant
   algebra by `k[e₁, …, eₙ, Δ]` with `Δ = ∏_(i<j) (x_i − x_j)` and the relation
   `Δ² = disc(e₁, …, eₙ)`", with Mathlib `Matrix.det_vandermonde` and Tau Ceti
   `TauCeti.alternant`, and treats `n = 1` separately. That presentation is the statement that the
   invariants are free over the symmetric polynomials on `1, Δ`, which is
   `existsUnique_add_mul_alternant` (README 313–315, Suggested.lean:268–273) over a field. The
   draft names GroebnerGeometry nowhere (README Scope 688–709, contracts 711–792, body.md
   Ownership: "No roadmap on main … states … alternating polynomials").

   Smallest fix: name GroebnerGeometry 5.6 in 3.3, in *Scope and ownership* and in the supplier
   contracts; say what is kept here (the module form over a commutative ring in which `2` is
   invertible, and 3.1–3.2 over rings where `2` is a non-zero-divisor, which 5.6 does not state)
   and that over a field the two forms are the same theorem; say that 3.4 gives `disc(e₁, e₂)` and
   `disc(e₁, e₂, e₃)` of that relation. Correct the Ownership paragraph of body.md.

3. **F03 (P2)** `linearSubst` is owned although Tau Ceti has it at the pin

   Suggested.lean:395–397 defines `linearSubst K n g = aeval fun i ↦ ∑ j, C (g i j) * X j`.
   `TauCeti/RingTheory/MvPolynomial/LinearSubst.lean` at `2fd255d` defines
   `MvPolynomial.linearSubst (M : Matrix σ σ R) = aeval fun i ↦ ∑ j, C (M i j) * X j` over a
   commutative semiring, with `linearSubst_X`, `linearSubst_mul` (right action),
   `aeval_linearSubst`, `IsHomogeneous.linearSubst` and the representation `linearSubstRep` on forms
   of a fixed degree. In `Q.lean`,
   `linearSubst K n g = MvPolynomial.linearSubst g := by rw [MvPolynomial.linearSubst_eq_aeval]; rfl`
   elaborates at the pin. README 63, 528, 550–554, 684 and body.md count it as an owned
   definition with Checks.

   Smallest fix: import `TauCeti.RingTheory.MvPolynomial.LinearSubst`, state `formInvariants` with
   `MvPolynomial.linearSubst`, move it to *From Tau Ceti*, turn its Checks into supplier facts, and
   set the count of owned definitions to 15.

4. **F04 (P2)** The freeness in 4.1 is ReflectionInvariantTheory 1.2 for the trivial group

   ReflectionInvariantTheory 1.2 (on main) takes a homogeneous system of parameters
   `θ₁, …, θₙ` of `A = Sym(V*)^G`, `|G|` invertible, and asks to prove that `A` is a free graded
   `K[θ]`-module of finite rank and `θ` a regular sequence, and in its route: "Prove first that `S`
   is free over `K[θ]` (Macaulay's theorem …; this is the case of the trivial group)". For `G = 1`
   (order `1`, invertible in every field) that is the middle conjunct of
   `algebraicIndependent_and_free_and_finrank_adjoin_eq_prod` (Suggested.lean:306–314, README
   356–367), under the same hypothesis (as many homogeneous elements as `dim W`, `Sym W` finite
   over `K[θ]`). 4.1 names only Tau Ceti's `homogeneousSubmodule` in `*Needs:*` and Scope names
   2.1, 2.2, 2.4, 3.6 but not 1.2.

   Smallest fix: consume ReflectionInvariantTheory 1.2 for freeness and the regular sequence (in
   `*Needs:*`, the route and the contract), and own in 4.1 the algebraic independence and the rank
   `∏ dᵢ`. The route's remaining steps then need an owner each: the Hilbert series of `Sym W` and
   of `K[θ]` (2.1 of that roadmap gives `∏ (1 − t^dᵢ)⁻¹`), and its multiplicativity over a
   homogeneous basis; at present no supplier or owned step is named for them.

5. **F05 (P2)** Newton's identity for `h` restates SymmetricFunctions 1.4

   SymmetricFunctions 1.4 (on main) asks for `H′(t) = P(t) H(t)` in `Λ⟦t⟧` over every commutative
   ring, with the Check "The coefficient of `t²` in `H′(t) = P(t) H(t)` reads
   `3 h_3 = p_1 h_2 + p_2 h_1 + p_3`", and for the specialization maps to `d` variables.
   `natCast_mul_hsymm_eq_sum` (README 91–92, Suggested.lean:144–147) is the coefficient of
   `t^(k−1)` of that identity in `d` variables, and its own route (README 105–106) is "the
   coefficient of `t^(k−1)` in `H′(t) = P(t) H(t)`". README 1.4 treats the `z_λ` expansions of the
   same section as consumed ("This roadmap restates neither") but not this one.

   Smallest fix: name SymmetricFunctions 1.4 as the owner of `H′ = P H` in 1.1 and in Scope. Either
   state the finite-variable identity as a consumed remark (specialization), or keep the Lean
   statement and say in one sentence what is added (commutative semirings, proved directly in
   finitely many variables) and that over rings it is the specialization of 1.4.

6. **F06 (P2)** Partitions in a box and their symmetry are owned on main

   PeckOrdersAndGaussianUnimodality 4.1–4.2 (on main) builds `L(m, n)`, "the partitions with at
   most `m` parts, each at most `n`", graded by size, and proves
   `#{λ ∈ L(m, n) | |λ| = j} = ([m+n m]).coeff j`; ArithmeticStatisticsPartIV 3.2 has
   `[n k] = [n n−k]` for `k ≤ n`. So `boxPartitionCount k d N` (Suggested.lean:444–447) is the
   rank number of `L(k, d)` and `boxPartitionCount_comm` (464–466) is those two results composed.
   Neither roadmap is named in the draft.

   Smallest fix: name both in 5.3 (`*Needs:*`, Scope, contracts); keep `boxPartitionCount` as the
   integer-indexed form the Cayley–Sylvester formula needs, with the bridge
   `boxPartitionCount k d N = #{λ ∈ L(k, d) | |λ| = N}` for `N ≥ 0` as its defining lemma; make
   `boxPartitionCount_comm` a prose corollary of 4.2 and 3.2 (or of conjugation, if the direct proof
   is preferred, but then say so and still name the owners).

7. **F07 (P2)** Power sums determining a tuple (1.3) generalizes ClassicalArithmeticCompletion 6.9

   ClassicalArithmeticCompletion 6.9 (on main, "Power sums determine a multiset in characteristic
   zero") proves: for a field of characteristic `0` and multisets `s, t` of the same cardinality
   `d`, equal power sums for `k = 1, …, d` give `s = t`, by the same route
   (`MvPolynomial.mul_esymm_eq_sum`, `Multiset.prod_X_sub_C_coeff`), with the same negative
   control in characteristic `p`. `exists_perm_of_sum_pow_eq` (README 159–161,
   Suggested.lean:172–176) is that statement over an integral domain with `n! ≠ 0`. The draft does
   not name it.

   Smallest fix: name 6.9 in 1.3 and Scope and state the boundary: here an integral domain with
   `n! ≠ 0` (so positive characteristic `p > n` is included) and the conclusion as a permutation of
   the index set; over a field of characteristic `0` it is 6.9.

## Small corrections

1. **C01** `isAlternating_alternant` closes in one step at the pin. In `Q.lean`,
   `fun π ↦ by rw [TauCeti.rename_alternant, Units.smul_def]` proves it. Prove it in
   `Suggested.lean` as API of `IsAlternating` and take it out of the count of admitted headlines
   (33 → 32 `sorry`).

2. **C02** `isUnit_det_pderiv_of_aeval_eq` carries `[Invertible (Fintype.card G : K)]`
   (Suggested.lean:352), which its route does not use: the nonvanishing of 4.3 is over every field,
   and `Representation.isUnramifiedAt_quotient_pseudoreflectionSubgroup_of_height_eq_one` and
   `Representation.inertia_quotient_pseudoreflectionSubgroup_eq_bot` have no invertibility
   hypothesis at the pin (only `[Infinite K]`, `[Finite G]`, injective `ρ`). The reason given for
   the finite-field step (README 432, "for `|G|` invertible the invariants commute with flat base
   change") is not where invertibility enters: invariants of a finite group commute with every flat
   base change. Either drop the hypothesis or say which step needs it.

3. **C03** `jacobian_ne_zero_of_isBasicInvariants` assumes `IsBasicInvariants ρ f d`, but the route
   (README 420–423) uses only that the `fᵢ` generate the invariants; the pinned characteristic-`0`
   lemma `Representation.jacobian_ne_zero_of_surjective_aeval`, of which the README calls this the
   generalization, assumes only `Function.Surjective (MvPolynomial.aeval f)`. State the target with
   surjectivity, so that it contains the supplier.

4. **C04** Attribution of the route of 4.4 and the remark on Benson in *Beyond this roadmap*.
   README 466–467 calls the route "the Jacobian form of Benson's second proof (pp. 85–86)"; the
   comparison of sorted degrees and `|G| = |H|` is Benson's first proof (p. 85, "So each `kᵢ` must
   be equal to `lᵢ`, and hence `|G| = |H|`"), with the equality of the sums taken from the unit
   Jacobian instead of the count of pseudoreflections. README 797–798 says Benson's second proof
   "is written for the coprime case"; Benson, p. 85, introduces it as the proof "which works in
   arbitrary characteristic". Correct both sentences.

5. **C05** README 694–695 cites "Macdonald, I (2.8), p. 22" for the basis of monomials `x^a` of the
   polynomial ring over the symmetric polynomials. (2.8) on p. 22 is `Λ = ℤ[h₁, h₂, …]`; nothing on
   that page is the Artin basis. Keep the Bourbaki locator (Theorem 1(c), p. A.IV.62, read: basis
   `X^ν`, `0 ≤ ν(i) < i`, rank `n!`) and drop or replace the Macdonald one.

6. **C06** Locator wording. (a) "Corollary to Proposition 3(b), p. A.IV.72" (README 161,
   Suggested.lean:170–171) reads as a corollary of part (b) of the proposition; the result is part
   (b) of the Corollary to Proposition 3. (b) Macdonald's Remark after (2.8) is over `ℤ` with
   exactly `n` variables; 1.1 cites it for every commutative ring and `n ≠ |σ|` without saying so,
   whereas the bullets of 1.2 say "over `ℚ`". (c) README 530–531 cites Sturmfels, Theorem 4.3.1,
   p. 155, and Olver, Definition 2.41, p. 39, for the definitions of forms and invariants; 4.3.1 is
   the finiteness theorem for rational representations of `GL(ℂⁿ)` and 2.41 defines a Hilbert
   basis. Cite the places where invariants of forms are defined, or attach these locators to
   `fg_formInvariants` only. (d) "Lang, p. 193" (README 334) is the cubic `X³ + aX + b`; the general
   cubic is p. 194, which refers to Exercise 12(b).

7. **C07** The module docstring and the README differ. Suggested.lean:45 lists "the elementary form
   of 1.3 (Mathlib's factorization of `∏ (X - aᵢ)`)" among the README's prose targets; README 1.3
   has no such target (part (a) of the Bourbaki corollary appears only inside the route).

8. **C08** `*Needs:*` lines and Dependencies. (a) 4.5 lists 4.4, which its route does not use, and
   omits 4.1, which it uses ("`Sym(V*)` is free over `K[f]` (4.1)"). (b) 4.4's route uses that the
   pseudoreflection subgroup is normal (`Representation.normal_pseudoreflectionSubgroup`, at the
   pin) and that the restriction of `ρ` to it is generated by its pseudoreflections, so that the
   forward theorem applies; neither is named. (c) 4.2's route proves finiteness of `Sym(V*)` over
   the invariants by hand; `Representation.moduleFinite_symmetricAlgebraInvariants` is at the pin.
   (d) Layer 3's Dependencies (README 348) say "Layer 1 for the symmetric quotient", but no
   subsection of Layer 3 uses Layer 1. (e) 3.4 lists `Matrix.det_vandermonde`, which its route does
   not use.

9. **C09** Route steps without an owner in Layer 5. (a) 5.1: the comodule-algebra structure on
   `MvPolynomial (FormIndex n d) K` over the coordinate Hopf algebra of `SLₙ`, and the statement
   that over an infinite field an element of that coordinate ring vanishing at all `K`-points is
   zero (density of the rational points of `SLₙ`), are constructions and lemmas of some size; state
   them as prose targets with a route, and name what the pin offers
   (`TauCeti/Algebra/AlgebraicGroup/SpecialLinear/StandardComodule.lean`,
   `BinaryForm/Basic.lean` with `TauCeti.SpecialLinear.binaryForms`). (b) 5.3: "By 5.2 the
   invariants are the vectors of weight `0` killed by `Ω`" uses that a vector of weight `0` killed
   by `Ω` in a finite-dimensional `sl₂`-module is killed by `Δ`; say so and name the lemma or own
   the step.

10. **C10** README 384–387 attaches "listed in increasing order, the degrees of `H` are termwise at
    most those of `G`" to `card_filter_degrees_le_le`. The Lean statement is the counting form for
    every `k`; the termwise form is equivalent only when `n = m`, which holds by
    ReflectionInvariantTheory 2.1 and is not part of the statement. Write "equivalently, since
    `n = m = dim V`".

## Format notes

1. **N01** Lines over 100 characters: README 447, 456, 749 (107–108, one identifier each) and 543
   (153, two code spans on one line; break between them); Suggested.lean:562 (112).

2. **N02** House form of `Suggested.lean` (ROADMAP-LESSONS, wave of 2026-12-07; the upstream bot
   noted it on FormalLagrangeInversion): first line `import Mathlib`, then the `TauCeti.*` modules
   the statements use, without `module`, `public import` and `@[expose] public section`. Of the 19
   Tau Ceti imports, the statements use five (`Alternant`, `SymmetricAlgebra.Homogeneous`,
   `Derivation.Jacobian`, `Pseudoreflection`, `SymmetricAlgebra.Basic`); the rest serve only the
   closing `#check` lines. That block also checks basic declarations (`Nat.factorial`,
   `Fintype.card`, `Module.Dual`, `SymmetricAlgebra`, `MvPolynomial.aeval`, `Nat.Partition`,
   `Equiv.Perm.sign`).

3. **N03** body.md after the fixes: the counts (headlines, `sorry`, owned definitions); the list of
   roadmaps on main (GroebnerGeometry 5.6, PeckOrdersAndGaussianUnimodality 4.1–4.2,
   ArithmeticStatisticsPartIV 3.2, ClassicalArithmeticCompletion 6.9, ReflectionInvariantTheory
   1.2, SymmetricFunctions 1.4 as consumed); the Ownership paragraph; and the sentence of *Prior
   formalization* on the sum formula. `metadata.toml` has only `topic`; the six reference links
   all point to roadmaps on main; no status words, PR numbers or tables were found in the README;
   every Lean identifier in a README code span occurs in `Suggested.lean`.

## Questions

1. Benson, pp. 85–86, proves (ii) ⇒ (i) of Theorem 7.2.1 in arbitrary characteristic, so the
   converse holds without `[Invertible (Fintype.card G : K)]`. The owner's decision assigns this
   roadmap the converse "when the group order is invertible". Should the modular converse stay in
   *Beyond this roadmap*, or become the target (its route would be Benson's, through reflexive
   modules and the different, not the one of 4.4)?
2. After F02 and F04–F07 the Lean-named headlines of this roadmap alone drop to about 29–32
   (`isAlternating_alternant` proved, `boxPartitionCount_comm` and possibly
   `natCast_mul_hsymm_eq_sum` in prose). ROADMAP_PLANS.md §2 merges a draft that comes out under
   about 30 headlines. Does that rule apply here?
3. GroebnerGeometry 5.6 owns the `Aₙ`-invariants over a field and this roadmap would own the form
   over rings with `2` invertible. Keep both with the boundary of F02, or consume 5.6 and drop 3.3?
4. The same question for 4.2–4.5 against ReflectionInvariantTheory 2.2, 2.4, 3.6 is settled by the
   owner's decision; 1.2 of that roadmap (F04) is not covered by it.

## Source issues

- Read and confirmed in the PDFs of `~/lean-POLY/References/`: Macdonald I (2.8) and Remark p. 22,
  (2.10), (2.10′), (2.11) p. 23, (2.12) p. 24 with the remark on `h₂`, (2.14) p. 24 and (2.14′)
  p. 25; Bourbaki IV §6 Theorem 1 p. A.IV.62, Proposition 3 p. A.IV.71, Corollary p. A.IV.72;
  Prasolov Theorem 3.1.2 p. 81; Lang p. 193 and Exercise IV.12 p. 215; Benson Theorem 7.2.1 p. 83,
  the product and the sum on p. 85, Theorem 7.3.1 p. 86 and the Jacobian product on p. 87; Smith
  Proposition 4.4.3 p. 103; Sturmfels Proposition 1.1.3 p. 5, Theorem 2.4.1 p. 44, Theorem 4.2.7
  p. 152, Corollaries 4.2.8 and 4.2.9 p. 153, Theorem 4.3.1 p. 155, Corollary 4.4.1 p. 162; Olver
  Example 2.24 (p. 28) with (2.29)–(2.30) on p. 29, Definition 2.41 and the paragraph after it
  p. 39, Theorem 2.42 p. 40.
- Locators that do not carry what they are cited for: C05 (Macdonald (2.8) for the Artin basis),
  C06(c) (definitions), C06(d) (general cubic on p. 194).
- Benson's Theorem 7.2.1 reads (text layer of the PDF) "over a field `K` of characteristic coprime to `|G|`" in
  its first sentence and again in the last; the hypotheses the draft takes from it (faithful,
  coprime) are the printed ones, except for the faithfulness dropped in 4.5 (F01).
- Smith's Proposition 4.4.3 is in characteristic `0` and faithful; the draft says so for 4.2 and
  4.5. Olver's quartic carries binomial coefficients; the draft says so.
- Waring's formula has no locator; the README says it is derived from (2.10), (2.10′) and gives a
  route. Not found stated in the sources read.

## What was checked

- **Compilation.** `scratch_poly/compile.sh` on a copy: 33 `sorry` warnings, no other message; all
  `#check` lines elaborate, so every cited Mathlib and Tau Ceti name exists at the pins; the 19
  Tau Ceti imports exist at `2fd255d`.
- **Elaboration.** All 53 declarations printed with `pp.numericTypes` (`N.out`): big operators
  parse as intended (`(∑ j, r j) − 1` in `waringCoeff`, `∑ j, (j + 1) * r j` in `waringIndex`,
  exponents `k + ∑ j, r j` and `∑ j, r j + 1`), integer casts as intended, no `∀/∃ x > 0` binder.
- **One-tactic probes.** `rfl`, `simp`, `simp` with the definitions and `decide` on every `sorry`
  (`P.lean`): none closes. Separately `isAlternating_alternant` closes by two rewrites (C01).
  `decide` confirms `waringCoeff 4 ![0,2,0,0] = 2`, `waringCoeff 4 ![2,1,0,0] = 4`,
  `waringCoeff 1 ![2] = 0`, `(waringIndex 4).card = 5`, `![1,1,0,0] ∉ waringIndex 4`,
  `boxPartitionCount 3 3 (−1) = 0`, `boxPartitionCount 0 0 0 = 1`.
- **Statements, in `python3 -I` with exact arithmetic (`checks.py`).** Waring in the `e` and in the
  `h` from the Lean definitions of the index set and the coefficient, in 1, 2, 3, 5 variables,
  `k = 1, …, 6`, with exact divisibility; Newton's identity for `h`; the three-variable
  discriminant; the `A₃` example (`h = −1/2`); `m(4, k)`, the three Hilbert series to `k = 16`,
  `m(5, 12) = 3` against `2`, Hermite reciprocity and the symmetry of the box count for
  `d, k ≤ 10`, `m(d, 0) = m(0, k) = 1`; `I`, `J` at `(1, −2, 5, 7, −3)` and its transform
  (`31`, `−2959`), at `x⁴ − y⁴` (`−12`, `0`), rank `2` of their Jacobian; `Ω` and `Δ` kill the
  quadratic and cubic discriminants and `I`, `J`; `GL₂(𝔽₃)` has 48 elements and 20
  pseudoreflections.
- **Statements, by hand.** Orientation of `binaryRaise` and `binaryLower` against `x ↦ x + ty`,
  `y ↦ y + tx` and `[Ω, Δ] aᵢ = (d − 2i) aᵢ`; the degenerate cases `n = 0`, `d = 0`, `k = 0`,
  the trivial ring, `V = 0` of every Layer 1–5 headline; the hypotheses of every supplier lemma as
  printed at the pin against the routes (the forward theorem needs `|H|` invertible; the
  unramifiedness lemma needs `K` infinite; `finrank_symmetricAlgebraInvariants` needs only a
  domain and a faithful action).
- **Generalizations beyond lean-POLY.** `psumAlgHom_injective` with `n!` a non-zero-divisor
  (localization at `n!` is injective, then the triangular change of variables; `ℤ/4` shows the
  hypothesis is needed); 3.1–3.3 over rings with `2` a non-zero-divisor or invertible (the division
  argument uses only that differences of distinct variables are non-zero-divisors);
  `prod_degrees_eq_natCard` over every field (4.1 with the pinned rank `|G|`; Dickson invariants of
  `GL₂(𝔽₃)`: `6 · 8 = 48`); `jacobian_ne_zero_of_isBasicInvariants` over every field (separability
  of the Galois extension and the first exact sequence of differentials; `GL₂(𝔽₂)` with Dickson
  invariants: `J = xy(x + y) ≠ 0`); 4.1 against lean-POLY's `finrank_adjoin_eq_prod` (equivalent
  hypotheses). The sum formula without faithfulness fails (F01).
- **Owners.** Keyword search of the 933 roadmap entries on main and of the titles of the 383
  open pull requests; read ReflectionInvariantTheory 1.2, 2.1, 2.2, 2.4, 3.6 and Scope,
  ArithmeticStatisticsPartI 0.3 with its `Suggested.lean` (the three copies are verbatim up to the
  added docstring sentence), AnalyticNumberTheoryPartII 5.4, KLRAlgebras 0.2, SymmetricFunctions
  1.2 and 1.4, SchurWeyl 7.5, 7.8, 7.9, GroebnerGeometry 5.5–5.6, PeckOrdersAndGaussianUnimodality
  4.1–4.2 and 4.5, ClassicalArithmeticCompletion 6.9. No open pull request was found to own a
  target. Content search of the pinned Tau Ceti for each owned definition (F03 is the one hit).
- **Prior formalization.** The 22 module paths exist at lean-POLY `ee86ee8`, the declarations
  named exist there with the hypotheses the README states (units and domains in Layers 1 and 3,
  `hρ` in the degree formulas), and `POLY/Symmetric` and `POLY/Invariants` contain no `sorry`.
- **Not checked.** The routes of 4.3 (second bullet) and 4.5 through the different and tame
  ramification were read for consistency with the pinned lemmas but not tested beyond the examples
  of the Checks; no Lean counterexample was built for F01 (the argument is the computation above).

## Response to pre-review

FIX-K, 2026-12-07. Every item was checked again before it was applied: the roadmaps on
`upstream/main` (`2e1ba6138`), Tau Ceti and Mathlib at the pins, Tau Ceti main at `92cc747` for
results after the pin, and the text layers of Benson pp. 84–85, Lang p. 194, Olver p. 24 and
Sturmfels p. 119. The numbers touched are in `notes/prereview_fixes.py` with its output.
`Suggested.lean` compiles at the pins with 27 `sorry` warnings and nothing else
(`scratch_poly/work/SymmetricPolynomialsAndBinaryForms/fix/final.out`, and `N.out` with
`pp.numericTypes`).

**F01.** Fixed. The counterexample is right (`ℤ/2 × ℤ/2` on `ℚ` through the first factor:
`d = (2)`, `n = 1`, `N = 2`, `2 ≠ 1 + 2`). `sum_degrees_eq_add_card_pseudoreflections` has
`(hρ : Function.Injective ρ)`, as in lean-POLY. The sentence "No faithfulness is needed" and the
route step "Reduce to the faithful image" are gone, the Check with the trivial action is replaced
by the counterexample as the negative control, and the Summary and body.md say "faithful". The
other statements of Layer 4 were rechecked for the same hypothesis: the product formula, the unit
Jacobian and the converse carry `hρ`; 4.1 has no group; the Jacobian nonvanishing and the
comparison with a subgroup do not need it (the invariants of `ρ` are those of its image, and
neither statement counts group elements).

**F02.** Fixed; ours kept. GroebnerGeometry 5.6 is over a field of characteristic different from
`2`; 3.3 is over every commutative ring with `2` invertible, so main has a special case. 5.6 is
named in 3.3, 3.4, the Dependencies of Layer 3, *Scope* and the contracts, and body.md.

**F03.** Fixed. `linearSubst` is removed; `formInvariants` is stated with the pinned
`MvPolynomial.linearSubst` (import `TauCeti.RingTheory.MvPolynomial.LinearSubst`), which has a
contract and `#check` lines; its Checks cite `linearSubst_one`, `linearSubst_X` and
`IsHomogeneous.linearSubst`. Owned definitions: 15.

**F04.** Fixed; consumed. ReflectionInvariantTheory 1.2 for the trivial group is the freeness of
`Sym W` over `K[θ]` under the same hypothesis, so the `Module.Free` conjunct is removed; the
headline is `algebraicIndependent_and_finrank_adjoin_eq_prod` (algebraic independence and the rank
`∏ dᵢ`). The route now has an owner for each step: 1.2 for the regular sequence and freeness, the
pinned `TauCeti.GradedAlgebra.mk_finrank_quotientPiece_span_singleton` for the Hilbert series of
the quotient, and one prose target, `Hilb(Sym W) = (1 − t)⁻ⁿ`, from Mathlib's
`SymmetricAlgebra.equivMvPolynomial`. 4.5 cites 1.2 for the freeness it uses.

**F05.** Fixed; consumed. SymmetricFunctions 1.4 has `H′ = P H` over every commutative ring with
the specialization, and Tau Ceti main proves the finite-variable identity over semirings after
the pin. `natCast_mul_hsymm_eq_sum` is removed; 1.1 states the identity in prose as consumed, and
2.2 cites 1.4.

**F06.** Fixed. `boxPartitionCount_comm` is a prose corollary of PeckOrdersAndGaussianUnimodality
4.2 and ArithmeticStatisticsPartIV 3.2. `boxPartitionCount` stays as the integer-indexed count the
Cayley–Sylvester formula is stated with (main has no Lean definition to copy), described as the
rank number of `L(k, d)`; both roadmaps are in `*Needs:*`, *Scope* and the contracts.

**F07.** Fixed; ours kept. ClassicalArithmeticCompletion 6.9 is the case of fields of
characteristic `0`; it is named in 1.3 and *Scope* with the boundary.

**C01.** Fixed: `isAlternating_alternant` is proved and described as proved API.

**C02.** Fixed by dropping the hypothesis: `isUnit_det_pderiv_of_aeval_eq` has `[Finite G]` only.
No step of the route uses the invertibility of `|G|` (the pinned inertia and unramifiedness lemmas
do not, and the cokernel argument is characteristic-free); the sentence on base change is
corrected.

**C03.** Fixed: the target is `jacobian_ne_zero_of_surjective_aeval`, with
`Function.Surjective (MvPolynomial.aeval f)`, and contains the pinned lemma's hypothesis.

**C04.** Fixed, both sentences: 4.4 follows Benson's first proof (p. 85); *Beyond this roadmap*
says the second proof works in every characteristic.

**C05.** Fixed: the Macdonald locator is dropped, Bourbaki's kept.

**C06.** Fixed: (a) "part (b) of the Corollary to Proposition 3"; (b) "over `ℤ` and for
`n = |σ|`" on both bullets of 1.1 and their docstrings; (c) the definitions cite Sturmfels §3.6,
p. 119, and Olver, Definition 2.20, p. 24 (binary forms, relative invariants of `GL₂`); Theorem
4.3.1 is no longer cited; (d) Lang, p. 194.

**C07.** Fixed: the module docstring lists the README's prose targets, one clause each with its
reason; the two items without a README target are gone.

**C08.** Fixed: (a) 4.5 needs 4.1, 4.3 and ReflectionInvariantTheory 1.2; (b) 4.4 names
`Representation.normal_pseudoreflectionSubgroup` and says why the forward theorem applies to `H`;
(c) 4.2 cites `Representation.moduleFinite_symmetricAlgebraInvariants`; (d) Layer 3's
Dependencies no longer name Layer 1; (e) 3.4 no longer lists `Matrix.det_vandermonde`.

**C09.** Fixed: (a) the coaction on the coefficients and the density of the rational points of
`SLₙ` are prose targets of 5.1 with routes, and the two pinned files are named by path (their
declarations are not `#check`ed: the modules are not in the compile overlay); (b) 5.3 names
Mathlib's `IsSl2Triple.HasPrimitiveVectorWith.pow_toEnd_f_eq_zero_of_eq_nat`.

**C10.** Fixed, in the prose form of the comparison (see below).

**N01.** Fixed: no line over 100 characters. The forward theorem is written without its namespace
(`open Representation in #check …` in `Suggested.lean`, "in the namespace `Representation`" in
the README).

**N02.** Partly applied. The `#check` lines of basic declarations are removed, and the README no
longer sets `Nat.factorial` as a supplier. The header `module` / `public import` /
`@[expose] public section` and the closing `#check` list are kept: the drafting brief and
ROADMAP_PLANS.md §5 prescribe them for this family, and the fixed sibling drafts have them.

**N03.** Fixed: counts, suppliers by section, Ownership, Prior formalization and the post-pin list
of body.md.

**Demoted because Tau Ceti main proves them after the pin** (owner's rule; the README names
nothing after the pin, body.md does):
- `IsAlternating.X_sub_X_dvd` and `isRegular_alternant_fin_val`: prose targets of 3.1 and 3.2
  (main: `MvPolynomial.X_sub_X_dvd_of_rename_swap`, `MvPolynomial.isRegular_vandermonde`).
- `card_filter_degrees_le_le`: a prose target of 4.2
  (main: `Representation.card_filter_le_le_card_filter_le_of_comp_subtype`, over a domain).
- `natCast_mul_hsymm_eq_sum` (main: `TauCeti.mul_hsymm_eq_sum`), see F05.
Main's product formula, sum formula and converse are in characteristic `0`; the targets of 4.2,
4.4 and 4.5 are more general and stay.

**Counts.** 27 Lean-named headline theorems (6, 4, 4, 6, 7 by layer), 27 `sorry`, 1 proved API
lemma, 15 owned definitions, 4 local copies.

**Questions for the owner (not decided).**
1. Q1: the modular converse stays in *Beyond this roadmap*; only the statement about Benson's
   second proof is corrected.
2. Q2: the roadmap has 27 Lean-named headlines, under the 30 of the merge rule of
   ROADMAP_PLANS.md §2. Nothing was padded and nothing merged.
3. Q3 is settled by the family rule (main has a special case: keep, name it). Q4: 1.2 is consumed
   (F04).
4. C02 and C03 change two statements beyond lean-POLY's form (no invertibility in the unit
   Jacobian; surjectivity in place of basic invariants). If the owner prefers the lean-POLY
   hypotheses, both are one-line reversions.

## Second revision

CONFORM-K, 2026-12-07 (afternoon). The draft is brought into the house form of the addenda of the
briefs and of ROADMAP-LESSONS.md, "lean-COMB wave 1 upstream reviews (2026-12-07)". Baselines:
Mathlib `1b1ccf4`, Tau Ceti `2fd255d`, Tau Ceti main `92cc747` (`origin/main`, not fetched),
roadmaps on `upstream/main` = `aad422fad` (not fetched; the consumed roadmaps are unchanged since
`2e1ba6138`). Scripts and outputs:
`/ufs/braams/TauCetiRoadmap/scratch_poly/work/SymmetricPolynomialsAndBinaryForms/conform/`.

**House form (N02, now applied in full).** `Suggested.lean` begins with `import Mathlib` and
imports the six Tau Ceti modules its declarations use (`Alternant`, `LinearSubst`,
`SymmetricAlgebra.Homogeneous`, `SymmetricAlgebra.Derivation.Jacobian`, `Pseudoreflection`,
`RepresentationTheory.SymmetricAlgebra.Basic`); it has no `module`, `public import`,
`@[expose] public section` or `set_option`. The closing catalogue of 55 `#check` lines is gone:
14 pins remain, under plain `--` comments at the ends of the four layers that use them, each a
Mathlib lemma or a lemma of an imported Tau Ceti module, none twice, none a core type. The
suppliers from the sixteen Tau Ceti modules that no declaration uses are named, with their
files, in the docstrings of the statements whose routes use them, and the carriers are named in
a Conventions paragraph of the module docstring. Every Lean-like code span of the README occurs
in `Suggested.lean` (`conform/check_spans.py`).

**One-tactic probe.** `rfl`, `simp`, `decide`, `omega`, `ring`, `tauto` and `exact?` were tried on
every `sorry` in a scratch copy (`conform/probe.lean`, `probe3.lean`, with outputs). None closes
a statement. For Hermite reciprocity `rfl`/`decide` and `exact?` stop at the heartbeat limit
without a proof, and `simp`, `omega`, `ring`, `tauto` fail. Separately, the two discriminants of
3.4 turned out to be short computations (unfold the `eᵢ` and the Vandermonde product, then
`ring`): `sq_alternant_fin_two` and `sq_alternant_fin_three` are now proved in `Suggested.lean`
and described as proved API in 3.4, in *Scope* and in the module docstring. The module docstring
names 17 headline theorems and 8 supporting statements, and no longer calls every theorem a
headline.

**C02 (unit Jacobian without `|G|` invertible): kept.** The statement is not beyond lean-POLY:
`POLY.Representation.isUnit_det_pderiv_of_aeval_eq` (POLY/Invariants/ShephardToddConverse.lean at
`ee86ee8`) has `[Finite G]`, a faithful `ρ`, bijectivity for `g`, surjectivity for `f` and the
nonvanishing of the determinant as hypotheses and no invertibility; the nonvanishing is supplied
by the chain rule and the Jacobian of `f`, as in `sum_sub_one_eq_of_pseudoreflectionSubgroup` of
the same file, again without invertibility. COVERAGE.md §14 says "whenever `|G|` is invertible"
of the converse and the degree formulas, not of this lemma. Justification, independent of
lean-POLY: (1) proof sketch in 4.3 (trivial inertia at height-one primes and unramifiedness are
pinned lemmas without invertibility; the module of differentials of `K[g]` over `K[f]` is the
cokernel of the matrix `(∂Pᵢ/∂Yₖ)`; base change for finite fields); (2) Benson, second proof of
Theorem 7.2.1, (ii) ⇒ (i), p. 86, read: "no element of `G/H` other than the identity fixes a
prime ideal in `B` of height one and acts trivially on the quotient", so the different is trivial,
in arbitrary characteristic; (3) for `H = G` the statement is elementary (two generating systems
of one polynomial algebra); (4) computation (`conform/check_jacobians.py`): the transvection
group of order `p` on `𝔽_p²` (`p = 2, 3, 5`), `S₂` over `𝔽₂`, `S₃` over `𝔽₃`, the trivial group,
each with two systems of basic invariants, give determinants `1, 1, 1, 1, 2, 1`; among all `6`
subgroups of `GL₂(𝔽₂)`, all `55` of `GL₂(𝔽₃)`, the `176` cyclic subgroups of `GL₂(𝔽₅)` and `119`
subgroups of `GL₃(𝔽₂)` of order at most `24`, none of the `1 + 15 + 109 + 71` that are not
generated by pseudoreflections has the Hilbert function of a polynomial algebra with
`∏ dᵢ = |G|`, so the hypotheses force `H = G` in every case tried.

**C03 (Jacobian nonvanishing from surjectivity): kept.** Also not beyond lean-POLY:
`POLY.Representation.jacobian_ne_zero_of_surjective_aeval`
(POLY/Invariants/ShephardToddJacobian.lean) assumes exactly `Function.Surjective (aeval f)`, for
every representation of a finite group over every field; the target is its case `ρ.dual`.
Justification: (1) proof sketch in 4.3 (the fraction field of `Sym(V*)` is Galois, hence
separable algebraic, over `K(f)`, so its Kähler differentials over `K(f)` vanish and the `dfᵢ`
span the `n`-dimensional space of differentials over `K`; perfectness of `K` is not used in
this direction); (2) Derksen–Kemper, Theorem 3.9.4, (a) ⇒ (c), p. 115, read, for a faithful
action over every field and homogeneous generators; Benson, Proposition 5.4.2, p. 65 (perfect
field), used in the proof of Theorem 7.3.1, p. 86; (3) computation: `J = x`, `−x²`, `−x⁴` for
the transvection groups, `x + y` for `S₂` over `𝔽₂`, `±` the Vandermonde product for `S₃` over
`𝔽₂` and `𝔽₃`, `x²y + xy²` and `x⁹y³ − x³y⁹` for the Dickson invariants of `GL₂(𝔽₂)` and
`GL₂(𝔽₃)`, `1` for the inhomogeneous generators `(x + y², y)` of the trivial group; the
inseparable family `(xᵖ, y)` has `J = 0`; for `{±1}` on `𝔽₃²` no two elements generate. These
are in the Checks of 4.3 with their values, and Derksen–Kemper is in the References.

**The two near-verbatim demotions stand.** On Tau Ceti main (`92cc747`):
`MvPolynomial.X_sub_X_dvd_of_rename_swap` assumes `IsLeftRegular (2 : R)` and the sign change
under the one transposition `(i j)`, which is weaker than `IsAlternating f` with `IsRegular 2`
and `i ≠ j`; the former target `IsAlternating.X_sub_X_dvd` is one application of it.
`MvPolynomial.isRegular_vandermonde` is the regularity of `∏ᵢ ∏_{j > i} (X j − X i)`, which the
pinned `TauCeti.alternant_fin_val_eq_vandermonde` rewrites the alternant into, so the former
target `isRegular_alternant_fin_val` is one rewrite and one application. Both stay prose steps;
body.md names the two declarations and says so.

**No duplication, all remaining targets.** Mathlib at the pin has none of the 25 admitted
statements. Tau Ceti main proves none of them verbatim or in greater generality: the product and
the sum of the degrees and the converse are there in characteristic `0`
(`ProductOfDegrees.lean`, `ShephardTodd.lean`), the Jacobian nonvanishing over a domain of
characteristic `0`, the Jacobian factorization in characteristic `0`
(`Hyperplane/Jacobian.lean`); the presentations on the `hᵢ` and the `pᵢ` exist only for the ring
of symmetric functions in infinitely many variables (`Stable/Omega.lean`,
`Stable/PowerSum.lean`), from which the statements in finitely many variables with their bounds
are not one step. body.md lists these under "Related Tau Ceti work after the pin"; the README
names nothing after the pin.

**Content search for the 15 owned definitions** (pinned Tau Ceti, Mathlib at the pin, roadmaps on
`upstream/main`, by content). No owned definition duplicates a pinned or Mathlib one. Hits, all
now named in the README:
- `FormIndex`: the pinned Tau Ceti uses the same subtype unnamed
  (`TauCeti/Algebra/AlgebraicGroup/MatrixMonoid/Homogeneous.lean`,
  `TauCeti/Data/Finsupp/Weight.lean`); `FormIndex` is an `abbrev` of it (5.1).
- `formInvariants`, `formCoeffs`, `binaryIndex`, `binaryCoeff`, `binaryCoeffInt`, `binaryRaise`,
  `binaryLower`, `binaryInvariantsOfDegree`: the pin has the forms as a representation and a
  comodule (`MvPolynomial.linearSubstRep`, `TauCeti.SpecialLinear.binaryForms`), not the
  polynomial ring on the coefficients; ArithmeticStatisticsPartIII 2.2 has coefficient vectors of
  integral binary forms in the same order (*Scope*).
- `waringIndex`, `waringCoeff`: Mathlib's `MvPolynomial.esymmPart`, `MvPolynomial.hsymmPart` and
  `Nat.Partition.toFinsuppAntidiag` (2.1, contracts).
- `boxPartitionCount`: Mathlib's `Nat.Partition.restricted`; Foams 2.11 (Young diagrams in a
  rectangle); PeckOrdersAndGaussianUnimodality 4.1 (already named).
- `IsAlternating`: 8.14c of ArithmeticVolumesAndIntegralFormsOnUnitaryShimuraVarieties
  (antisymmetry under a product of symmetric groups); the pin has only `TauCeti.rename_alternant`.
- `hsymmAlgHom`, `psumAlgHom`: no hit at the pin or on main in finitely many variables.
- Layer 4 (no owned definition): ModularCurvesPartII 0.2, the tame local criterion for regular
  invariants, is named in 4.4 and *Scope*.

**Other items.** No file refers to `notes/` or `notes.md`. Every theorem named in the Summary is
in `Suggested.lean`. All thirteen relative links point to roadmaps on `upstream/main`; no line
exceeds 100 characters. The roadmap of 8.14c is named without a link, because its relative link
alone is longer than 100 characters. The sentence of body.md that the two Jacobian statements go
beyond lean-POLY is corrected.

**Counts.** 25 admitted statements (`sorry`), by layer 6, 4, 2, 6, 7: 17 headline theorems and 8
supporting statements; 3 proved API lemmas; 15 owned definitions; 4 verbatim local copies.
`Suggested.lean` compiles at the pins with 25 `sorry` warnings and nothing else
(`conform/final.out`).

**Questions for the owner (not decided).**
1. ModularCurvesPartII 0.2 (on main) is the tame local form of Serre's criterion. The converse of
   4.4 follows from it in a few steps (localize `Sym(V*)` at the irrelevant ideal). The decision
   of ROADMAP_PLANS.md §7 was taken with ReflectionInvariantTheory 2.4 in view; does it stand
   with this neighbour named, or should 4.4 become a corollary with that route?
2. Waring's formula is indexed by multiplicity vectors (`waringIndex`, with `card_waringIndex` as
   the bridge). It could be indexed by `Nat.Partition k` with Mathlib's `esymmPart` and
   `hsymmPart`, which would retire one definition and one statement. Kept as is.
3. The roadmap has 25 admitted statements, 17 of them headlines, under the 30 of the merge rule
   of ROADMAP_PLANS.md §2. Nothing was padded and nothing merged.
4. The unit Jacobian assumes `IsBasicInvariants` for `g` and `f`; its route uses only bijectivity
   for `g` and surjectivity for `f` (the lean-POLY form). Kept, since 4.4 consumes it in this
   form and ReflectionInvariantTheory 2.1 then gives `n = dim V`.

## Third revision

Two owner decisions, applied to README.md, Suggested.lean and body.md.

**Waring's formula over Mathlib's partitions.** The index set `waringIndex` and its count
`card_waringIndex` are retired. Mathlib at the pin has `Nat.Partition k` (a multiset `parts` of
positive integers of sum `k`, a `Fintype`), `MvPolynomial.esymmPart` and
`MvPolynomial.hsymmPart` (the product of the `eᵢ`, `hᵢ` over the parts with multiplicity), and
no Waring formula; nor has the pinned Tau Ceti, Tau Ceti main, or a roadmap on main. The owned
definition is now `waringCoeff μ = k (ℓ − 1)!/∏ᵢ mᵢ!` for `μ : Nat.Partition k`, with
`ℓ = μ.parts.card`, `mᵢ = μ.parts.count i` and the product over `μ.parts.toFinset`; integrality
is `prod_factorial_count_dvd`, and the formulas are

    theorem psum_eq_sum_esymmPart {k : ℕ} (hk : 1 ≤ k) :
        psum σ R k = ∑ μ : Nat.Partition k,
          ((-1) ^ (k + μ.parts.card) * (waringCoeff μ : ℤ)) • esymmPart σ R μ

and `psum_eq_sum_hsymmPart` with the sign `(-1) ^ (μ.parts.card + 1)` and `hsymmPart`. The sign
`(−1)^(k − ℓ)` is written `(−1)^(k + ℓ)`, without a subtraction; the quotient is exact, and it
equals the division-free sum of `i` times the multinomial coefficient of the parts with one part
`i` removed, over the distinct parts `i` (the route of 2.1, with `Nat.multinomial_spec` pinned).

*Computation* (`python3 -I`, with the truncated subtraction and division of `ℕ`): the division is
exact for every partition of `k ≤ 12`; both forms hold, expanded in the variables, in
`n = 1, …, 5` variables for `k = 1, …, 6` (30 cases, 15 of them with `n < k`, where `e_μ` with a
part larger than `n` vanishes); the signed coefficients give `p₂ = e₁² − 2e₂`,
`p₃ = e₁³ − 3e₁e₂ + 3e₃`, `p₄ = e₁⁴ − 4e₁²e₂ + 2e₂² + 4e₁e₃ − 4e₄`, `p₂ = 2h₂ − h₁²`,
`p₃ = h₁³ − 3h₁h₂ + 3h₃`; the universal polynomials satisfy Newton's recursion for `k ≤ 9`. At
`k = 0` the single partition has coefficient `0` and the right side is `0`, while `p₀ = n`: the
formula fails for `n ≥ 1`, so `1 ≤ k` stays. Negative controls: the sign dropped
(`p₂ − (e₁² + 2e₂) = −4x₀x₁`), `ℓ!` for `(ℓ − 1)!` (`12` against `4` at `(2, 1, 1)`), and the
product of factorials over the parts with multiplicity (`(1, 1)` truncates to `0` against `1`).

*Probe.* `rfl`, `simp`, `decide`, `omega`, `ring`, `exact?`, `aesop`, `norm_num` and `simp` with
the definitions unfolded close none of the three statements of Layer 2.

The README has a Conventions bullet on partitions, 2.1 without the definition paragraph of the
index set, 2.2 with the formula and its route in partitions, Checks with the instances above,
the Junk values bullet, *Scope*, and the Mathlib contracts (`Nat.Partition`,
`MvPolynomial.esymmPart`, `MvPolynomial.hsymmPart`, `Multiset.count`, `Nat.multinomial_spec`;
`Nat.Partition.toFinsuppAntidiag` is no longer named).

**ModularCurvesPartII 0.2.** The owner keeps 4.4 as a Lean-named target. *Scope and ownership*
states the hypotheses of 0.2 as they are on main (a regular Noetherian local ring `A`, a finite
group of automorphisms with `A` finite over the invariants, trivial action on the residue field,
order invertible in it; conclusion: the invariants are regular if and only if the image on the
cotangent space is generated by pseudoreflections), says that the converse of 4.4 follows from it
in a few steps at the localization of `Sym(V*)` at the irrelevant ideal, and that 4.4 stays a
target as the graded statement with a route through the degrees. The link is relative; body.md
lists the roadmap among the neighbours on main with the same sentence.

**Counts.** 24 admitted statements (`sorry`), by layer 6, 3, 2, 6, 7: 17 headline theorems and 7
supporting statements; 3 proved API lemmas; 14 owned definitions; 4 verbatim local copies; 15
`#check` pins. `Suggested.lean` compiles at the pins with 24 `sorry` warnings and no other
warning or error. Owner questions 1 and 2 of the second revision are settled by these decisions.
