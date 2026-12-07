# The algebra of polynomials: coverage by the POLY library

This file is a companion to [GAPS.md](GAPS.md), [STRUCTURE.md](STRUCTURE.md) and
[SYNOPSIS.md](SYNOPSIS.md). For each of the 83 selected gaps of [GAPS.md](GAPS.md) it records
where the Lean library in [POLY](POLY), with root module [POLY.lean](POLY.lean), states and proves
the assertion, at the scope delimited by the assessment of the entry. All declarations live in
the namespace `POLY`.

Every selected gap is stated and proved in POLY. The library contains no admitted statements,
and its results depend on no axioms beyond `propext`, `Classical.choice` and `Quot.sound`.

The library builds against Mathlib at `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`
(16 November 2026) and TauCeti at `d91980bdc255e6e50506be147ad9bcb88eb9fcc0`
(19 November 2026), the revisions used in [GAPS.md](GAPS.md) and [STRUCTURE.md](STRUCTURE.md),
with the Lean toolchain `leanprover/lean4:v4.36.0`.

Numbers $x.y$ are synopsis numbers, as in [GAPS.md](GAPS.md). Each entry names the principal
declarations with their full names and links the files that contain them; supporting lemmas are
not listed. A **Form** note records where the Lean statement differs in form from the statement
in [GAPS.md](GAPS.md), for instance by clearing denominators or by a shift of index. A
**Hypotheses** note records where the Lean statement needs fewer hypotheses than the statement in
[GAPS.md](GAPS.md).

## 1. Polynomial rings, evaluation and interpolation

Statements: [GAPS.md](GAPS.md#1-polynomial-rings-evaluation-and-interpolation).

* **1.8. Lagrange and Newton interpolation.** In [Newton.lean](POLY/Interpolation/Newton.lean),
  with the divided differences `POLY.Lagrange.dividedDifference`: the coefficient of $x^k$ in the
  interpolant on $k+1$ consecutive nodes is the divided difference,
  `POLY.Lagrange.coeff_interpolate_Ico`, and Newton's form is
  `POLY.Lagrange.interpolate_eq_sum_dividedDifference_mul_nodal`. Form: the interpolant is
  Mathlib's `Lagrange.interpolate`, the nodes and values are sequences indexed by $\mathbb N$,
  and the products $\prod_{j<k}(x-a_j)$ are Mathlib's nodal polynomials.

## 2. Division, greatest common divisors and the Euclidean algorithm

Statements:
[GAPS.md](GAPS.md#2-division-greatest-common-divisors-and-the-euclidean-algorithm).

* **2.2. Pseudo-division.** In [PseudoDivision.lean](POLY/Division/PseudoDivision.lean), with
  `POLY.Polynomial.pseudoQuo` and `POLY.Polynomial.pseudoRem`: the identity $b^\delta f=qg+r$ is
  `POLY.Polynomial.C_leadingCoeff_pow_mul_eq`, the degree bound
  `POLY.Polynomial.degree_pseudoRem_lt`, uniqueness `POLY.Polynomial.eq_pseudoQuo_of_eq`, and the
  divisibility clause `POLY.Polynomial.dvd_pseudoRem`. Form: the exponent
  `POLY.Polynomial.pseudoDivExponent` is $n+1-m$ with truncated subtraction, which differs from
  $\delta$ only for $f=0$, where $q=r=0$. Hypotheses: the divisibility clause holds over every
  commutative ring.

* **2.6. The extended Euclidean algorithm.** In
  [ExtendedEuclid.lean](POLY/Division/ExtendedEuclid.lean), with the sequences
  `POLY.Polynomial.xgcdRemainder`, `POLY.Polynomial.xgcdCofactorLeft`,
  `POLY.Polynomial.xgcdCofactorRight`, `POLY.Polynomial.xgcdQuotient` and the length predicate
  `POLY.Polynomial.IsXgcdLength`: the identity $s_if+t_ig=r_i$ is
  `POLY.Polynomial.xgcdCofactorLeft_mul_add_xgcdCofactorRight_mul`, the determinant identity
  `POLY.Polynomial.xgcdCofactor_det`, the decrease of degrees and $\ell\le m+1$
  `POLY.Polynomial.natDegree_xgcdRemainder_lt` and `POLY.Polynomial.IsXgcdLength.le`, the gcd
  invariants `POLY.Polynomial.gcd_xgcdRemainder` and
  `POLY.Polynomial.IsXgcdLength.xgcdRemainder_eq`, the cofactor degrees
  `POLY.Polynomial.IsXgcdLength.degree_xgcdCofactorLeft` and
  `POLY.Polynomial.IsXgcdLength.degree_xgcdCofactorRight`, and the sum of the quotient degrees
  `POLY.Polynomial.IsXgcdLength.sum_natDegree_xgcdQuotient`. Form: the operation count is
  formalized as this sum; the cost of each division is not.

## 3. Unique factorization, content and multiple roots

Statements: [GAPS.md](GAPS.md#3-unique-factorization-content-and-multiple-roots).

* **3.7. Squarefree decomposition.** In [Decomposition.lean](POLY/Squarefree/Decomposition.lean),
  with the factors `POLY.Polynomial.squarefreeFactor` and Yun's sequences
  `POLY.Polynomial.yunV`, `POLY.Polynomial.yunW` and `POLY.Polynomial.yunFactor`: existence is
  `POLY.Polynomial.prod_squarefreeFactor_pow`, uniqueness
  `POLY.Polynomial.squarefreeFactor_eq_of_prod_pow_eq`, the formula for $\gcd(f,f')$
  `POLY.Polynomial.gcd_derivative_eq_prod_squarefreeFactor_pow`, the squarefree part
  `POLY.Polynomial.div_gcd_derivative_eq_prod_squarefreeFactor`, and the correctness of Yun's
  algorithm `POLY.Polynomial.yunFactor_eq_squarefreeFactor`. Form: the invariant for
  $w_i-v_i'$ is stated with the denominators $g_j$ cleared.

* **3.8. Mason–Stothers theorem.** In [MasonStothers.lean](POLY/Squarefree/MasonStothers.lean):
  `POLY.Polynomial.mason_stothers`, Fermat's equation `POLY.Polynomial.fermat_le_two`,
  Davenport's inequality `POLY.Polynomial.davenport` and its equality case
  `POLY.Polynomial.natDegree_davenport_example`. Form: $n_0(abc)$ is the number of distinct roots
  in an arbitrary algebraically closed field containing $F$, and the coprimality of $a,b,c$ is
  expressed by the coprimality of $a$ and $b$, equivalent to it under $a+b+c=0$.

## 4. Resultants, discriminants and subresultants

Statements: [GAPS.md](GAPS.md#4-resultants-discriminants-and-subresultants).

* **4.1. Sylvester matrix and resultant: the Bézoutian.** In
  [Bezoutian.lean](POLY/Resultant/Bezoutian.lean), with the bivariate Bézoutian
  `POLY.Polynomial.bezoutianPoly` and the matrix `POLY.Polynomial.bezoutian`: the determinant
  identity is `POLY.Polynomial.det_bezoutian`, through the factorization
  `POLY.Polynomial.bezoutian_eq_sub` into Hankel and Toeplitz matrices and the block determinant
  `POLY.Matrix.det_fromBlocks_of_commute`. Hypotheses: it suffices that
  $\deg f,\deg g\le n$, the resultant being taken at the formal degrees $(n,n)$.

* **4.8. Explicit discriminants: trinomials.** Swan's formula is
  `POLY.Polynomial.discr_X_pow_add_C_mul_X_pow_add_C` and the case $k=1$ is
  `POLY.Polynomial.discr_X_pow_add_C_mul_X_add_C`, in
  [Trinomial.lean](POLY/Resultant/Trinomial.lean). Form: the identity is stated for $a,b$ in an
  arbitrary commutative ring, which contains the identity in $\mathbb Z[a,b]$.

* **4.10. Elimination and extension.** In [Elimination.lean](POLY/Resultant/Elimination.lean),
  with the resultant `POLY.MvPolynomial.resultantFinSucc`: the membership $h\in(f,g)$ is
  `POLY.MvPolynomial.rename_resultantFinSucc_mem_span`, and the characterization of the zeros of
  $h$ is `POLY.MvPolynomial.eval_resultantFinSucc_eq_zero_iff`. Form: the eliminated variable is
  $x_0$ in $F[x_0,\ldots,x_n]$.

## 5. Irreducibility criteria

Statements: [GAPS.md](GAPS.md#5-irreducibility-criteria).

* **5.4. Newton polygons (Dumas): Newton polytopes.** `POLY.MvPolynomial.newtonPolytope_mul` for
  polynomials and `POLY.AddMonoidAlgebra.newtonPolytope_mul` for Laurent polynomials, in
  [NewtonPolytope.lean](POLY/Irreducibility/NewtonPolytope.lean). Hypotheses: the coefficients
  lie in any ring without zero divisors, and the inclusion $C(FG)\subseteq C(F)+C(G)$ holds over
  every ring.

* **5.5. A dominant coefficient.** In
  [DominantCoefficient.lean](POLY/Irreducibility/DominantCoefficient.lean): Perron's criterion
  `POLY.Polynomial.irreducible_of_perron` and its case of equality
  `POLY.Polynomial.irreducible_of_perron_of_eval_ne_zero`, Osada's criterion
  `POLY.Polynomial.irreducible_of_osada`, and Brauer's criterion
  `POLY.Polynomial.irreducible_of_brauer`.

* **5.6. Polynomials with small values.** In
  [SmallValues.lean](POLY/Irreducibility/SmallValues.lean): Pólya's theorem
  `POLY.Polynomial.irreducible_of_card_abs_eval_lt`, Schur's theorems
  `POLY.Polynomial.irreducible_prod_X_sub_C_sub_one` and
  `POLY.Polynomial.irreducible_prod_X_sub_C_add_one_iff` with the exceptional squares
  `POLY.Polynomial.IsSchurExceptional.exists_prod_X_sub_C_add_one_eq_sq`, and the truncated
  exponential series `POLY.Polynomial.irreducible_sum_X_pow_div_factorial`. The last rests on
  Coleman's description of the Newton polygon, `POLY.Polynomial.irreducible_expTrunc` in
  [Coleman.lean](POLY/Irreducibility/Coleman.lean).

* **5.7. Cohn's criterion.** `POLY.Polynomial.irreducible_digitPolynomial` in
  [Cohn.lean](POLY/Irreducibility/Cohn.lean), with the digit polynomial
  `POLY.Polynomial.digitPolynomial` and the root location
  `POLY.Polynomial.re_lt_of_aeval_eq_zero`. Hypotheses: the prime may be smaller than $b$, in
  which case the digit polynomial is the constant $p$.

* **5.9. Trinomials with coefficients $\pm1$ (Ljunggren, Selmer).** In
  [Trinomial.lean](POLY/Irreducibility/Trinomial.lean): irreducibility outside the exceptional
  cases `POLY.Polynomial.irreducible_X_pow_add_C_mul_X_pow_add_C`, the factorization in the
  exceptional cases `POLY.Polynomial.IsLjunggrenExceptional.exists_eq_mul`, the equivalence
  `POLY.Polynomial.irreducible_X_pow_add_C_mul_X_pow_add_C_iff`, and the case $x^n+x+1$
  `POLY.Polynomial.irreducible_X_pow_add_X_add_one_iff`.

* **5.10. Hilbert's irreducibility theorem.**
  `POLY.MvPolynomial.exists_forall_irreducible_specialize` and the one-parameter, one-variable
  consequence `POLY.Polynomial.infinite_setOf_irreducible_map_eval`, in
  [Hilbert.lean](POLY/Irreducibility/Hilbert.lean); the supporting files are
  [HilbertFrobenius.lean](POLY/Irreducibility/HilbertFrobenius.lean),
  [HilbertHensel.lean](POLY/Irreducibility/HilbertHensel.lean),
  [HilbertIntegral.lean](POLY/Irreducibility/HilbertIntegral.lean),
  [HilbertKronecker.lean](POLY/Irreducibility/HilbertKronecker.lean),
  [HilbertProgression.lean](POLY/Irreducibility/HilbertProgression.lean) and
  [HilbertResolvent.lean](POLY/Irreducibility/HilbertResolvent.lean). Form: both are stated over an
  arbitrary number field $K$, the case over $\mathbb Q$ being $K=\mathbb Q$; the variables are
  indexed by $\mathrm{Fin}\,r\oplus\mathrm{Fin}\,s$, and the one-parameter form takes
  $F\in K[t][x]$.

## 6. Symmetric polynomials and the relations between roots and coefficients

Statements:
[GAPS.md](GAPS.md#6-symmetric-polynomials-and-the-relations-between-roots-and-coefficients).

* **6.2. Fundamental theorem on symmetric polynomials.** Part (c) in
  [Complete.lean](POLY/Symmetric/Complete.lean): `POLY.MvPolynomial.hsymmAlgHom_surjective`,
  `POLY.MvPolynomial.hsymmAlgHom_injective` and `POLY.MvPolynomial.algebraicIndependent_hsymm`.
  Part (d) in [ArtinBasis.lean](POLY/Symmetric/ArtinBasis.lean):
  `POLY.MvPolynomial.linearIndependent_artinMonomial`,
  `POLY.MvPolynomial.span_artinMonomial_eq_top` and the rank
  `POLY.MvPolynomial.finrank_symmetricSubalgebra`.

* **6.4. Power sums.** In [PowerSum.lean](POLY/Symmetric/PowerSum.lean): part (a)
  `POLY.MvPolynomial.psumAlgHom_injective`, `POLY.MvPolynomial.psumAlgHom_surjective` and
  `POLY.MvPolynomial.algebraicIndependent_psum`, with the counterexample over $\mathbb Z$
  `POLY.MvPolynomial.esymm_two_notMem_adjoin_psum`; part (b)
  `POLY.MvPolynomial.esymm_eq_sum_psumPart` and `POLY.MvPolynomial.hsymm_eq_sum_psumPart`,
  obtained from the averages over the symmetric group in
  [PermSum.lean](POLY/Symmetric/PermSum.lean); Waring's formula (c)
  `POLY.MvPolynomial.coeff_newtonMvPolynomial` with the integrality
  `POLY.MvPolynomial.prod_factorial_dvd`; and part (d) `POLY.exists_perm_of_sum_pow_eq`. Form:
  Waring's formula gives the coefficients of TauCeti's polynomial
  `TauCeti.newtonMvPolynomial`, which expresses $p_k$ in $e_1,\ldots,e_n$, as the integers
  `POLY.MvPolynomial.waringCoeff`.

* **6.7. Alternating polynomials.** In [Alternating.lean](POLY/Symmetric/Alternating.lean):
  `POLY.MvPolynomial.IsAlternating.exists_unique_eq_vandermonde_mul`, the decomposition of
  $A_n$-invariants `POLY.MvPolynomial.exists_eq_add_mul_vandermonde` with uniqueness
  `POLY.MvPolynomial.eq_and_eq_of_add_mul_vandermonde_eq`, and the cases $n=2,3$ of $\Delta^2$,
  `POLY.MvPolynomial.vandermonde_two_sq` and `POLY.MvPolynomial.vandermonde_three_sq`.

## 7. Real roots: counting and isolation

Statements: [GAPS.md](GAPS.md#7-real-roots-counting-and-isolation).

* **7.1. Real closed fields.** In [RealClosed.lean](POLY/RealRoots/RealClosed.lean):
  (iii)$\Rightarrow$(i) as the equivalence `POLY.isRealClosed_iff_hasPolynomialIntermediateValue`,
  the characterization (iv) `POLY.isRealClosed_iff_isSemireal_and_maximal`, and uniqueness of the
  real closure `POLY.IsRealClosure.nonempty_algEquiv` and `POLY.IsRealClosure.subsingleton_algHom`,
  with existence `POLY.IsRealClosure.exists`.

* **7.3. Descartes' rule of signs.** In [Descartes.lean](POLY/RealRoots/Descartes.lean): the
  parity `POLY.Polynomial.exists_signVariations_eq_countP_pos_add_two_mul`, the cases of one sign
  variation `POLY.Polynomial.countP_pos_roots_eq_one_of_signVariations_eq_one` and
  `POLY.Polynomial.existsUnique_pos_root_of_signVariations_eq_one`, and the equality for
  real-rooted polynomials `POLY.Polynomial.signVariations_eq_countP_pos_of_card_roots_eq_natDegree`.
  Hypotheses: the equality holds over every ordered integral domain, for polynomials with
  $\deg f$ roots in the ring.

* **7.4. Budan–Fourier theorem.** In [Descartes.lean](POLY/RealRoots/Descartes.lean): over an
  ordered field, the inequality `POLY.Polynomial.budan_fourier_le` and the equality when all
  roots lie in the field `POLY.Polynomial.budan_fourier_of_card_roots_eq_natDegree`; over a real
  closed field, the parity `POLY.Polynomial.budan_fourier`. The endpoints $\pm\infty$ are the
  variants `POLY.Polynomial.budan_fourier_atTop`, `POLY.Polynomial.budan_fourier_atBot` and
  `POLY.Polynomial.budan_fourier_atBot_atTop`, with the corresponding `_le` and
  `_of_card_roots_eq_natDegree` forms. Hypotheses: the equality for real-rooted $f$ holds over
  every ordered field; the statements on $(a,b]$ with finite endpoints hold for $a\le b$.

* **7.7. Hermite's quadratic form.** In [Hermite.lean](POLY/RealRoots/Hermite.lean), with the
  entries `POLY.Polynomial.algebraMap_hermiteMatrix_apply`: the rank
  `POLY.Polynomial.rank_hermiteMatrix`, the signature
  `POLY.Polynomial.sigPos_sub_sigNeg_hermiteMatrix`, the case $g=1$
  `POLY.Polynomial.rank_hermiteMatrix_one` and
  `POLY.Polynomial.sigPos_sub_sigNeg_hermiteMatrix_one`, and the semidefinite and definite
  criteria `POLY.Polynomial.nonneg_hermiteMatrix_one_iff` and
  `POLY.Polynomial.posDef_hermiteMatrix_one_iff`. Hypotheses: the rank formula holds over every
  field of characteristic $0$ or of characteristic greater than $\deg f$, with the roots counted
  in an algebraically closed extension; all statements hold for every $f$, including $f=0$.

* **7.8. Descartes' bound on an interval; the theorem of three circles.** In
  [Isolation.lean](POLY/RealRoots/Isolation.lean): the bound
  `POLY.Polynomial.countP_roots_le_intervalSignVariations` and its parity
  `POLY.Polynomial.exists_intervalSignVariations_eq_add_two_mul`; the theorem of three circles
  `POLY.Polynomial.intervalSignVariations_eq_zero_of_diameterDisc` and
  `POLY.Polynomial.intervalSignVariations_eq_one_of_circumscribedDiscs`; the consequence for short
  intervals `POLY.Polynomial.intervalSignVariations_le_one_of_separated` and
  `POLY.Polynomial.intervalSignVariations_eq_countP_of_separated`; and termination of Descartes'
  method `POLY.Polynomial.exists_forall_intervalSignVariations_le_one` over an archimedean
  ordered field. The sign variations of polynomials with roots in a sector are in
  [Normal.lean](POLY/RealRoots/Normal.lean). Form: termination is stated as a uniform
  subdivision of $[a,b]$ into $2^N$ intervals with $V\le1$. Hypotheses: the bound without its
  parity holds over every ordered field; the bound, its parity and the statement for short
  intervals hold for $a\le b$, and the theorem of three circles holds for $a$ and $b$ in either
  order.

* **7.9. Vincent's theorem.** `POLY.Polynomial.vincent` and
  `POLY.Polynomial.vincent_countP_le_one` in [Vincent.lean](POLY/RealRoots/Vincent.lean). Form:
  the continued fraction is a `SimpContFract K` of Mathlib all of whose partial denominators are
  at least $1$, with Mathlib's numerators, denominators and convergents, and the statements are
  for the consecutive convergents $p_m/q_m$ and $p_{m+1}/q_{m+1}$.

## 8. Cyclotomic polynomials

Statements: [GAPS.md](GAPS.md#8-cyclotomic-polynomials).

* **8.5. Discriminant and resultants.** In [Discriminant.lean](POLY/Cyclotomic/Discriminant.lean):
  `POLY.Polynomial.discr_cyclotomic_mul_prod_primeFactors` and `POLY.Polynomial.discr_cyclotomic`
  for (a), and `POLY.Polynomial.resultant_cyclotomic_mul_prime_pow` and
  `POLY.Polynomial.resultant_cyclotomic_eq_one` for (b). Form: (a) is stated with the
  denominator cleared and as a quotient of natural numbers; in (b) the prime-power case is
  $m=np^k$ with $k\ge1$. Hypotheses: the discriminant formula holds for every $n$.

* **8.6. Coefficients.** In [Coefficients.lean](POLY/Cyclotomic/Coefficients.lean): Migotti's
  theorem `POLY.Polynomial.coeff_cyclotomic_mul_mem` and its extension
  `POLY.Polynomial.coeff_cyclotomic_mem_of_card_odd_primeFactors_le_two`; part (b)
  `POLY.Polynomial.coeff_cyclotomic_mem_of_lt_105`, `POLY.Polynomial.coeff_cyclotomic_105_seven`,
  `POLY.Polynomial.coeff_cyclotomic_105_forty_one` and `POLY.Polynomial.coeff_cyclotomic_105_mem`,
  with the tables in [CoefficientTable.lean](POLY/Cyclotomic/CoefficientTable.lean); Schur's
  theorem `POLY.Polynomial.coeff_cyclotomic_prod_max'_eq`, the existence of the primes
  `POLY.Polynomial.exists_primes_schur` and the unboundedness
  `POLY.Polynomial.exists_lt_abs_coeff_cyclotomic`; and Suzuki's theorem
  `POLY.Polynomial.exists_coeff_cyclotomic_eq`.

## 9. Polynomials over finite fields

Statements: [GAPS.md](GAPS.md#9-polynomials-over-finite-fields).

* **9.2. Irreducible polynomials and $x^{q^n}-x$.** In
  [Irreducible.lean](POLY/FiniteField/Irreducible.lean): the product formula
  `POLY.Polynomial.X_pow_card_pow_sub_X_eq_prod`, and the factorization over an extension of
  degree $k$ `POLY.Polynomial.card_normalizedFactors_map_of_irreducible`,
  `POLY.Polynomial.natDegree_of_mem_normalizedFactors_map` and
  `POLY.Polynomial.irreducible_map_iff_coprime`.

* **9.3. Number of irreducible polynomials (Gauss's formula).** In
  [Irreducible.lean](POLY/FiniteField/Irreducible.lean):
  `POLY.Polynomial.sum_divisors_mul_card_monicIrreducibleOfDegree`,
  `POLY.Polynomial.mul_card_monicIrreducibleOfDegree_eq_sum_moebius`,
  `POLY.Polynomial.one_le_card_monicIrreducibleOfDegree`, the bounds
  `POLY.Polynomial.mul_card_monicIrreducibleOfDegree_le` and
  `POLY.Polynomial.le_mul_card_monicIrreducibleOfDegree`, and the asymptotics
  `POLY.Polynomial.tendsto_mul_card_monicIrreducibleOfDegree_div`. Form: the formulas are stated
  for $nN_q(n)$; the asymptotic statement is $nN_q(n)/q^n\to1$ as $n\to\infty$ for a fixed field,
  and the two bounds give it uniformly as $q^n\to\infty$.

* **9.5. Order of a polynomial; primitive polynomials.** In
  [Order.lean](POLY/FiniteField/Order.lean): `POLY.Polynomial.order_eq_orderOf_root`,
  `POLY.Polynomial.exists_dvd_X_pow_sub_one`, `POLY.Polynomial.dvd_X_pow_sub_one_iff_order_dvd`,
  `POLY.Polynomial.order_eq_orderOf_of_aeval_eq_zero`,
  `POLY.Polynomial.order_dvd_card_pow_sub_one`, `POLY.Polynomial.natDegree_eq_orderOf_card`, the
  count `POLY.Polynomial.card_filter_order_eq`, the characterization of primitive polynomials
  `POLY.Polynomial.isPrimitivePolynomial_iff_order_eq` and their number
  `POLY.Polynomial.card_isPrimitivePolynomial`.

* **9.7. Permutation polynomials.** In
  [PermutationPolynomial.lean](POLY/FiniteField/PermutationPolynomial.lean):
  `POLY.Polynomial.IsPermutationPolynomial.comp`, Hermite's criterion
  `POLY.Polynomial.isPermutationPolynomial_iff_hermite` with
  `POLY.Polynomial.not_isPermutationPolynomial_of_natDegree_dvd_card_sub_one`, part (b)
  `POLY.Polynomial.isPermutationPolynomial_of_natDegree_eq_one` and
  `POLY.Polynomial.isPermutationPolynomial_X_pow_iff`, and the Dickson criterion
  `POLY.Polynomial.isPermutationPolynomial_dickson_iff`.

* **9.8. Linearized polynomials.** In [Linearized.lean](POLY/FiniteField/Linearized.lean):
  `POLY.Polynomial.IsLinearized.aeval_add` and `POLY.Polynomial.IsLinearized.aeval_smul`, the
  subspace of roots `POLY.Polynomial.IsLinearized.exists_submodule_eq_rootSet`, the
  multiplicities `POLY.Polynomial.IsLinearized.exists_rootMultiplicity_eq_pow`, the subspace
  polynomials `POLY.Polynomial.isLinearized_prod_X_sub_C_submodule`, and the permutation
  criterion `POLY.Polynomial.IsLinearized.isPermutationPolynomial_iff`.

* **9.10. Chevalley–Warning theorem.** In
  [ChevalleyWarning.lean](POLY/FiniteField/ChevalleyWarning.lean): Chevalley's corollary
  `POLY.MvPolynomial.exists_ne_zero_forall_eval_eq_zero`, Warning's second theorem
  `POLY.MvPolynomial.card_pow_le_card_solutions`, and the sharpness example
  `POLY.MvPolynomial.exists_isHomogeneous_eval_eq_zero_iff` with the norm form
  `POLY.MvPolynomial.normFormMatrix`. Hypotheses: the $f_i$ need not be nonzero.

## 10. Factorization algorithms

Statements: [GAPS.md](GAPS.md#10-factorization-algorithms).

* **10.1. Distinct-degree factorization.** In
  [DistinctDegree.lean](POLY/FactorizationAlgorithms/DistinctDegree.lean):
  `POLY.Polynomial.distinctDegreeFactor_eq_prod`, `POLY.Polynomial.distinctDegreeRemainder_eq_one`
  and the root count `POLY.Polynomial.card_roots_toFinset_eq_natDegree_gcd`; further the gcd
  identity `POLY.Polynomial.gcd_X_pow_card_pow_sub_X_eq_prod` for the factors of degree dividing
  $i$ and the product $g_1\cdots g_n=f$, `POLY.Polynomial.prod_distinctDegreeFactor`.
  Hypotheses: the root count holds for every nonzero $f$.

* **10.3. Berlekamp's algorithm.** In [Berlekamp.lean](POLY/FactorizationAlgorithms/Berlekamp.lean):
  part (a) `POLY.Polynomial.prod_gcd_sub_C_eq` and `POLY.Polynomial.exists_gcd_sub_C_nontrivial`;
  the structure of $B$ `POLY.Polynomial.mk_mem_berlekampSubalgebra_iff`, the rank formula
  `POLY.Polynomial.finrank_berlekampSubalgebra` and
  `POLY.Polynomial.card_normalizedFactors_eq_sub_rank`, the irreducibility criterion
  `POLY.Polynomial.irreducible_iff_rank_berlekampMatrix_sub_one`, and the separation property
  `POLY.Polynomial.exists_basis_separates`. The Chinese remainder map is in
  [ChineseRemainder.lean](POLY/FactorizationAlgorithms/ChineseRemainder.lean). Form: the
  structure of $B$ is the criterion that $h$ is congruent to a constant modulo every power of an
  irreducible polynomial that divides $f$. Hypotheses: this criterion holds for every $f$,
  squarefree or not, including $f=0$.

* **10.4. Equal-degree splitting (Cantor–Zassenhaus).** In
  [CantorZassenhaus.lean](POLY/FactorizationAlgorithms/CantorZassenhaus.lean):
  `POLY.Polynomial.xor_dvd_pow_sub_one_dvd_pow_add_one`, the gcd identity
  `POLY.Polynomial.gcd_pow_sub_one_eq_prod`, the equidistribution of the sign vector
  `POLY.Polynomial.card_residues_filter_signs_mul_two_pow`, and the proportion of proper
  splittings `POLY.Polynomial.card_residues_filter_proper_mul_two_pow`; the number of residue
  classes coprime to $f$ is `POLY.Polynomial.card_residues_filter_isCoprime`. Form: the counts
  are stated multiplied by $2^r$. Hypotheses: the sign statement holds for every irreducible $g$
  and every $a$ not divisible by $g$, with $d=\deg g$, and says that exactly one of the two
  signs occurs; the proportion of proper splittings holds for every $r$, both sides being $0$
  for $r\le1$.

* **10.5. Hensel lifting.** In [Hensel.lean](POLY/FactorizationAlgorithms/Hensel.lean): the
  quadratic step `POLY.Polynomial.exists_hensel_step`, the lifting over $\mathbb Z$
  `POLY.Polynomial.exists_hensel_lift_int` and its uniqueness
  `POLY.Polynomial.hensel_lift_int_unique`. Form: the step is an existence statement; the
  explicit formulas are those of its proof. Hypotheses: the step needs no degree bounds on $s$
  and $t$; the existence of the lifting over $\mathbb Z$ holds for every natural number $p$,
  prime or not, and for $k=0$.

* **10.6. Landau–Mignotte factor bound.** In
  [FactorBound.lean](POLY/FactorizationAlgorithms/FactorBound.lean):
  `POLY.Polynomial.mapMahlerMeasure_le_of_dvd`, `POLY.Polynomial.norm_coeff_le_of_dvd`,
  `POLY.Polynomial.supNorm_le_of_dvd`, `POLY.Polynomial.sum_norm_coeff_le_of_dvd`,
  `POLY.Polynomial.prod_sum_norm_coeff_le_of_prod_dvd` and the example
  `POLY.Polynomial.cyclotomic_105_dvd_and_coeff`.

* **10.7. The Zassenhaus method and Swinnerton-Dyer polynomials.** The recombination step is
  `POLY.Polynomial.exists_finset_associated_primPart_balancedMod` in
  [Zassenhaus.lean](POLY/FactorizationAlgorithms/Zassenhaus.lean), from
  `POLY.Polynomial.squarefree_map_of_not_dvd_leadingCoeff_mul_discr` and
  `POLY.Polynomial.exists_finset_C_pow_dvd` in
  [Recombination.lean](POLY/FactorizationAlgorithms/Recombination.lean), which also has the
  transfer of divisibility from $p$ to $p^l$, `POLY.Polynomial.exists_C_pow_dvd_sub_mul_of_dvd`.
  The Swinnerton-Dyer
  polynomials: `POLY.Polynomial.map_swinnertonDyer_real`, `POLY.Polynomial.swinnertonDyer_monic`,
  `POLY.Polynomial.natDegree_swinnertonDyer`,
  `POLY.Polynomial.irreducible_map_swinnertonDyer_rat`,
  `POLY.Polynomial.natDegree_le_two_of_mem_normalizedFactors_swinnertonDyer` and
  `POLY.Polynomial.two_pow_le_card_normalizedFactors_swinnertonDyer`. Form: $S_k$ is defined in
  $\mathbb Z[x]$ and identified with the product over sign vectors in $\mathbb R[x]$; the
  irreducible factors of $f$ are recovered up to sign. Hypotheses: the recombination step does
  not assume $f$ squarefree, which follows from $p\nmid\mathrm{Disc}(f)$, and recovers every
  divisor of $f$, irreducible or not.

* **10.8. Lattice reduction and the LLL algorithm.** In
  [LLL.lean](POLY/FactorizationAlgorithms/LLL.lean): `POLY.IsLLLReduced.norm_sq_le_two_pow_mul`,
  `POLY.IsLLLReduced.norm_sq_le` and `POLY.IsLLLReduced.norm_sq_le_of_mem_span`; the existence of
  LLL-reduced bases is `POLY.exists_isLLLReduced` in
  [LLLExistence.lean](POLY/FactorizationAlgorithms/LLLExistence.lean). Form: the basis vectors are
  indexed from $0$, so the bounds read $\|b_j\|^2\le2^i\|b_i^*\|^2$ for $j\le i$ and
  $\|b_0\|^2\le2^{n-1}\|x\|^2$; the running-time bounds are not formalized.

* **10.10. Factoring over algebraic number fields (norm method).** In
  [NormMethod.lean](POLY/FactorizationAlgorithms/NormMethod.lean):
  `POLY.Polynomial.map_adjoinRootNorm_eq_prod`, `POLY.Polynomial.adjoinRootNorm_mul`,
  `POLY.Polynomial.exists_irreducible_associated_adjoinRootNorm_pow`,
  `POLY.Polynomial.finite_setOf_not_squarefree_adjoinRootNorm_comp`,
  `POLY.Polynomial.associated_prod_gcd_of_squarefree_adjoinRootNorm` and
  `POLY.Polynomial.irreducible_gcd_of_squarefree_adjoinRootNorm`. Form: $K(\alpha)$ is the field
  obtained by adjoining a root of $P$, and the irreducible-power property holds up to a constant.
  Hypotheses: the irreducibility of the gcds needs no assumption $f\ne0$, which follows from the
  squarefreeness of $N(f)$; the divisibility $f\mid N(f)$,
  `POLY.Polynomial.dvd_map_adjoinRootNorm`, holds over $K[y]/(P)$ for every monic $P$.

## 11. Galois theory of polynomial equations

Statements: [GAPS.md](GAPS.md#11-galois-theory-of-polynomial-equations).

* **11.1. Splitting fields.** In [SplittingField.lean](POLY/Galois/SplittingField.lean):
  `POLY.Polynomial.IsSplittingField.exists_ringEquiv_extend` and
  `POLY.Polynomial.IsSplittingField.finrank_dvd_factorial_natDegree`.

* **11.4. Cubic equations.** In [Cubic.lean](POLY/Galois/Cubic.lean): Cardano's formula
  `POLY.Polynomial.cardano`, the discriminants
  `POLY.Polynomial.discr_X_pow_three_sub_three_mul_X_add_one` and
  `POLY.Polynomial.discr_X_pow_three_sub_X_add_one`, and the Galois groups
  `POLY.Polynomial.hasGaloisLabel_X_pow_three_sub_three_mul_X_add_one` and
  `POLY.Polynomial.hasGaloisLabel_X_pow_three_sub_X_add_one`.

* **11.5. Quartic equations and the resolvent cubic.** In [Quartic.lean](POLY/Galois/Quartic.lean):
  `POLY.Polynomial.ferrari_prod_X_sub_C_sq`, `POLY.Polynomial.ferrari_prod`,
  `POLY.Polynomial.ferrari_sum` and `POLY.Polynomial.ferrari_root_eq`, and the example
  `POLY.Polynomial.hasGaloisLabel_X_pow_four_sub_ten_mul_X_sq_add_one`.

* **11.6. Cyclic extensions, Lagrange resolvents and Kummer theory.** In
  [Kummer.lean](POLY/Galois/Kummer.lean): part (c) `POLY.lagrangeResolvent_apply_mul`,
  `POLY.lagrangeResolvent_pow_mem_range` and `POLY.sum_lagrangeResolvent`; part (d)
  `POLY.kummerField_le_kummerField_iff`, `POLY.exists_eq_kummerField_iff`,
  `POLY.adjoin_pow_eq_algebraMap_eq_top` and the isomorphism
  `POLY.nonempty_algEquiv_kummerField_mulEquiv`. Form: the resolvent identity for $y$ is stated
  as $\sum_\eta(\eta,y)=ny$, and the correspondence as an order embedding with its image.

* **11.7. Solvability by radicals.** In [Radical.lean](POLY/Galois/Radical.lean): the comparison
  with Mathlib's closure `POLY.mem_solvableByRad_iff`, the converse direction
  `POLY.Polynomial.rootSet_subset_solvableByRad`, Galois's theorem
  `POLY.Polynomial.solvableByRadicals_iff_isSolvable`, and degree at most $4$
  `POLY.Polynomial.solvableByRadicals_of_natDegree_le_four`; root towers are in
  [Tower.lean](POLY/Galois/Tower.lean).

* **11.8. The general polynomial and the theorem of Abel and Ruffini.** In
  [GeneralPolynomial.lean](POLY/Galois/GeneralPolynomial.lean):
  `POLY.MvPolynomial.fixedField_range_permAlgEquivHom`,
  `POLY.MvPolynomial.isGalois_symmetricSubfield`,
  `POLY.MvPolynomial.exists_irreducible_hasFullSymmetricGaloisGroup`,
  `POLY.Polynomial.hasFullSymmetricGaloisGroup_genericPolynomial`, the Abel–Ruffini theorem
  `POLY.Polynomial.not_solvableByRadicals_genericPolynomial`, and the quintic examples
  `POLY.Polynomial.hasFullSymmetricGaloisGroup_X_pow_five_sub_four_mul_X_add_two` and its two
  companions, from `POLY.Polynomial.hasFullSymmetricGaloisGroup_X_pow_five_sub_C_mul_X_add_C` in
  [QuinticExamples.lean](POLY/Galois/QuinticExamples.lean).

* **11.9. Finite fields and reduction modulo a prime.** In
  [Reduction.lean](POLY/Galois/Reduction.lean): part (a)
  `POLY.Polynomial.natCard_gal_eq_lcm_of_finite`; part (b)
  `POLY.Polynomial.exists_injective_gal_reduction`; part (c)
  `POLY.Polynomial.tendsto_card_primes_factorDegrees`, with the counting of primes over
  $\mathbb Q$ in [FrobeniusDensity.lean](POLY/Galois/FrobeniusDensity.lean).

* **11.10. Cyclotomic extensions and regular polygons.** In
  [Constructible.lean](POLY/Galois/Constructible.lean):
  `POLY.Complex.isConstructible_iff_exists_tower`, `POLY.Complex.isConstructible_exp_iff_totient`
  and `POLY.Nat.totient_eq_two_pow_iff`, with quadratic towers in
  [QuadraticTower.lean](POLY/Galois/QuadraticTower.lean). Form: the constructibility of the regular
  $n$-gon is that of $e^{2\pi i/n}$.

## 12. Polynomials in several variables: monomial orders and Gröbner bases

Statements:
[GAPS.md](GAPS.md#12-polynomials-in-several-variables-monomial-orders-and-gröbner-bases).

* **12.5. Buchberger's first criterion.**
  `POLY.MonomialOrder.isRemainder_sPolynomial_zero_of_inf_degree_eq_zero` in
  [FirstCriterion.lean](POLY/Groebner/FirstCriterion.lean).

* **12.7. Extension theorem.** `POLY.MvPolynomial.exists_extension` in
  [Extension.lean](POLY/Groebner/Extension.lean). Form: the eliminated variable is $x_0$.
  Hypotheses: the ideal may be generated by an arbitrary set.

* **12.8. Hilbert polynomial.** In [HilbertPolynomial.lean](POLY/Groebner/HilbertPolynomial.lean):
  existence `POLY.MvPolynomial.exists_isHilbertPolynomial`, uniqueness
  `POLY.MvPolynomial.IsHilbertPolynomial.unique`, the vanishing criterion
  `POLY.MvPolynomial.IsHilbertPolynomial.eq_zero_iff`, and the dimension
  `POLY.MvPolynomial.IsHilbertPolynomial.ringKrullDim_eq`. Form: $\dim V(I)$ is the Krull
  dimension of the affine cone minus $1$.

* **12.9. Degree bounds.** In [DegreeBounds.lean](POLY/Groebner/DegreeBounds.lean): Hermann's
  bound `POLY.MvPolynomial.exists_hermann_bound`, and the bound for reduced Gröbner bases
  `POLY.MonomialOrder.exists_totalDegree_le_of_isReducedGroebnerBasis` with its homogeneous case
  `POLY.MonomialOrder.exists_totalDegree_le_of_isReducedGroebnerBasis_of_isHomogeneous`. The
  cone decompositions, the linear systems and the passage to the reduced basis are in the other
  files of [Groebner](POLY/Groebner).

## 13. The Nullstellensatz, Bézout's theorem and the polynomial method

Statements:
[GAPS.md](GAPS.md#13-the-nullstellensatz-bézouts-theorem-and-the-polynomial-method).

* **13.3. Radical membership.** `POLY.MvPolynomial.mem_radical_iff_map_rename_sup_span_eq_top`
  and `POLY.MvPolynomial.mem_radical_span_iff_one_mem_span` in
  [RadicalMembership.lean](POLY/Nullstellensatz/RadicalMembership.lean). Form: the new variable
  is indexed by `none` in `Option σ`. Hypotheses: any commutative coefficient ring and any set
  of generators.

* **13.4. Finiteness theorem.** In [Finiteness.lean](POLY/Nullstellensatz/Finiteness.lean):
  `POLY.MvPolynomial.tfae_finite_quotient`, `POLY.MvPolynomial.encard_zeroLocus_le_finrank` and
  `POLY.MvPolynomial.encard_zeroLocus_eq_finrank_iff_isRadical`. Form: the zeros are counted in
  an arbitrary algebraically closed extension.

* **13.5. Multiplicities of zeros.** In [Multiplicity.lean](POLY/Nullstellensatz/Multiplicity.lean):
  `POLY.MvPolynomial.bijective_toPiLocalQuotient`,
  `POLY.MvPolynomial.finrank_quotient_eq_finsum_localMultiplicity`, Stickelberger's theorem
  `POLY.MvPolynomial.charpoly_mulLeft_quotient`, and the positivity
  `POLY.MvPolynomial.one_le_localMultiplicity`.

* **13.6. Bézout's theorem for plane curves.** In
  [PlaneBezout.lean](POLY/Nullstellensatz/PlaneBezout.lean):
  `POLY.MvPolynomial.finite_projectiveZeroLocus_span_pair`, `POLY.MvPolynomial.bezout_plane`,
  `POLY.MvPolynomial.one_le_projectiveLocalMultiplicity` and the affine bound
  `POLY.MvPolynomial.encard_zeroLocus_le_totalDegree_mul`, with the chart independence in
  [Chart.lean](POLY/Nullstellensatz/Chart.lean) and the dimension count in
  [BezoutCount.lean](POLY/Nullstellensatz/BezoutCount.lean) and
  [CoprimeCurves.lean](POLY/Nullstellensatz/CoprimeCurves.lean).

* **13.7. Bézout's theorem for $n$ equations.** In [Bezout.lean](POLY/Nullstellensatz/Bezout.lean):
  `POLY.MvPolynomial.bezout`, `POLY.MvPolynomial.finsum_localMultiplicity_eq_prod_totalDegree`
  and `POLY.MvPolynomial.encard_zeroLocus_le_prod_totalDegree`, with the regularity of the
  leading forms in [HomogeneousSystem.lean](POLY/Nullstellensatz/HomogeneousSystem.lean).

## 14. Invariants of finite groups

Statements: [GAPS.md](GAPS.md#14-invariants-of-finite-groups).

* **14.3. Noether's degree bound (Fleischmann–Fogarty).**
  `POLY.Representation.symmetricAlgebraInvariants_eq_adjoin_homogeneous_of_invertible` in
  [NoetherBound.lean](POLY/Invariants/NoetherBound.lean), through Benson's lemma
  `POLY.Ideal.pow_card_le_span_fixed`.

* **14.6. Chevalley–Shephard–Todd theorem.** In
  [ShephardTodd.lean](POLY/Invariants/ShephardTodd.lean): the converse
  `POLY.Representation.pseudoreflectionSubgroup_eq_top_of_bijective_aeval`, both directions
  `POLY.Representation.pseudoreflectionSubgroup_eq_top_iff_exists_bijective_aeval`, and the degree
  formulas `POLY.Representation.prod_eq_card_of_bijective_aeval` and
  `POLY.Representation.sum_sub_one_eq_card_of_bijective_aeval`, all whenever $|G|$ is invertible;
  the supporting files are the other `ShephardTodd` files of [Invariants](POLY/Invariants). Form:
  generation by algebraically independent invariants is the bijectivity of the evaluation map from a
  polynomial ring.

* **14.7. Cohen–Macaulay property and Hironaka decomposition (Hochster–Eagon).** In
  [CohenMacaulay.lean](POLY/Invariants/CohenMacaulay.lean):
  `POLY.Representation.exists_primaryInvariants`,
  `POLY.Representation.algebraicIndependent_of_primaryInvariants`,
  `POLY.Representation.free_of_primaryInvariants`,
  `POLY.Representation.exists_hironakaDecomposition`,
  `POLY.Representation.isCohenMacaulay_symmetricAlgebraInvariants_dual`, and the secondary
  invariants `POLY.Representation.card_mul_card_secondary_eq_prod` and
  `POLY.Representation.sum_X_pow_degree_secondary_eq`. Form: the count is
  $|G|\,s=d_1\cdots d_n$ for a faithful action. Hypotheses: the count and the generating function
  of the secondary degrees hold whenever $|G|$ is invertible.

* **14.8. Invariants of binary forms (Gordan, Hilbert, Cayley–Sylvester).** In
  [BinaryForms.lean](POLY/Invariants/BinaryForms.lean): finite generation
  `POLY.fg_formInvariants`, the Cayley–Sylvester formula `POLY.finrank_formInvariants_binary`,
  Hermite reciprocity `POLY.finrank_formInvariants_binary_comm`, and the invariant algebras
  `POLY.formInvariants_binary_two`, `POLY.formInvariants_binary_three` and
  `POLY.formInvariants_binary_four`; the supporting files are the other `BinaryForms` and
  `FormInvariants` files of [Invariants](POLY/Invariants). Hypotheses: every field of
  characteristic $0$ in place of $\mathbb C$.

## 15. Positive polynomials and sums of squares

Statements: [GAPS.md](GAPS.md#15-positive-polynomials-and-sums-of-squares).

* **15.1. One variable.** In [OneVariable.lean](POLY/Positivity/OneVariable.lean):
  `POLY.Polynomial.tfae_nonneg`, `POLY.Polynomial.exists_eq_sq_add_sq_of_isSumSq` and
  `POLY.RatFunc.exists_eq_sq_add_sq_of_isSumSq`.

* **15.2. Hilbert's theorem on psd forms.** In [Hilbert.lean](POLY/Positivity/Hilbert.lean):
  `POLY.MvPolynomial.psdForms_eq_sosForms_iff` and the dehomogenized form
  `POLY.MvPolynomial.forall_posSemidef_isSumSq_iff`. The ternary quartics as sums of three
  squares are `POLY.MvPolynomial.exists_sum_three_sq_of_mem_psdForms` in
  [HilbertTransfer.lean](POLY/Positivity/HilbertTransfer.lean), from
  [HilbertTernary.lean](POLY/Positivity/HilbertTernary.lean),
  [QuarticBad.lean](POLY/Positivity/QuarticBad.lean),
  [QuarticCoords.lean](POLY/Positivity/QuarticCoords.lean) and
  [QuadricNet.lean](POLY/Positivity/QuadricNet.lean); homogenization is in
  [Homogenize.lean](POLY/Positivity/Homogenize.lean) and the low-degree cases in
  [LowDegree.lean](POLY/Positivity/LowDegree.lean). Hypotheses: the three-squares statement for
  ternary quartics holds over every real closed field.

* **15.3. Psd polynomials that are not sums of squares.** In
  [HilbertExamples.lean](POLY/Positivity/HilbertExamples.lean):
  `POLY.MvPolynomial.posSemidef_motzkin`, `POLY.MvPolynomial.eval_motzkin_eq_zero`,
  `POLY.MvPolynomial.not_isSumSq_motzkin`, `POLY.MvPolynomial.motzkin_mul_sq_eq`,
  `POLY.MvPolynomial.motzkinForm_mem_psdForms_diff_sosForms`,
  `POLY.MvPolynomial.robinsonForm_mem_psdForms_diff_sosForms`,
  `POLY.MvPolynomial.choiLamForm_mem_psdForms_diff_sosForms`, and the extension to more variables
  and higher degree `POLY.MvPolynomial.pow_mul_rename_motzkinForm_mem` and
  `POLY.MvPolynomial.pow_mul_rename_choiLamForm_mem`. Form: the four-square identity is stated with
  the denominator cleared.

* **15.4. Artin's theorem (Hilbert's 17th problem).** In [Artin.lean](POLY/Positivity/Artin.lean):
  `POLY.MvPolynomial.isSumSq_algebraMap_of_posSemidef`, the version over a subfield
  `POLY.MvPolynomial.exists_sum_pos_mul_sq_of_nonneg`, subfields of $\mathbb R$
  `POLY.MvPolynomial.exists_sum_pos_mul_sq_of_nonneg_real`, and rational functions over
  $\mathbb Q$ `POLY.MvPolynomial.isSumSq_div_of_nonneg_rat`.

* **15.5. Pfister's theorem.** In [Artin.lean](POLY/Positivity/Artin.lean):
  `POLY.MvPolynomial.mem_sumSquaresSet_two_pow_of_isSumSq`, the group of sums of $2^m$ squares
  `POLY.mul_mem_sumSquaresSet_two_pow` and `POLY.inv_mem_sumSquaresSet`, the lower bound
  `POLY.MvPolynomial.one_add_sum_sq_notMem_sumSquaresSet`, and the Pythagoras number
  `POLY.MvPolynomial.pythagorasNumber_mem_Icc`. Pfister forms, the Tsen–Lang theorem and Cassels'
  theorem are in [PfisterForm.lean](POLY/Positivity/PfisterForm.lean),
  [PfisterBound.lean](POLY/Positivity/PfisterBound.lean),
  [TsenLang.lean](POLY/Positivity/TsenLang.lean) and
  [CasselsPfister.lean](POLY/Positivity/CasselsPfister.lean).

* **15.6. Positivstellensatz (Krivine 1964, Stengle 1974).** In
  [Positivstellensatz.lean](POLY/Positivity/Positivstellensatz.lean):
  `POLY.MvPolynomial.pos_on_basicClosedSet_iff`, `POLY.MvPolynomial.nonneg_on_basicClosedSet_iff`,
  `POLY.MvPolynomial.eq_zero_on_basicClosedSet_iff`,
  `POLY.MvPolynomial.basicClosedSet_eq_empty_iff`, and the general form
  `POLY.MvPolynomial.positivstellensatz`, with the orderings of residue fields in
  [PrimeCone.lean](POLY/Positivity/PrimeCone.lean) and preorderings in
  [Basic.lean](POLY/Positivity/Basic.lean).

* **15.7. Artin–Lang theorem and real Nullstellensatz.** In
  [Positivstellensatz.lean](POLY/Positivity/Positivstellensatz.lean): the homomorphism theorem
  `POLY.artin_lang`, the solvability transfer
  `POLY.MvPolynomial.exists_solution_of_exists_solution_realClosed`, the real radical
  `POLY.Ideal.realRadical` with `POLY.Ideal.mem_realRadical_iff`, `POLY.Ideal.le_realRadical`,
  `POLY.Ideal.realRadical_le` and `POLY.Ideal.isReal_realRadical`, and the real Nullstellensatz
  `POLY.MvPolynomial.vanishingIdeal_zeroLocus_eq_realRadical` and
  `POLY.MvPolynomial.vanishingIdeal_zeroLocus_eq_self_iff`; the rational points are constructed
  in [ArtinLang.lean](POLY/Positivity/ArtinLang.lean). Hypotheses: the solvability transfer
  allows arbitrarily many equations. The directory [Semialgebraic](POLY/Semialgebraic.lean),
  described in the assessment of 15.7, goes beyond the statement: quantifier elimination for real
  closed fields uniformly in the field, `POLY.exists_isQF_formula_realize_iff` and
  `POLY.exists_isQF_boundedFormula_realize_iff` in
  [UniformQE.lean](POLY/Semialgebraic/UniformQE.lean), with the transfer principle
  `POLY.realize_comp_ringHom_iff`, completeness `POLY.realize_sentence_iff_of_isRealClosed` and
  the multivariate transfer of sign conditions `POLY.exists_sign_aeval_iff_of_isRealClosed`;
  quantifier elimination over a fixed real closed field
  `POLY.exists_isQF_realize_iff_of_isRealClosed` and
  `POLY.isSemialgebraic_iff_definable_of_isRealClosed` in
  [QuantifierElimination.lean](POLY/Semialgebraic/QuantifierElimination.lean); and the
  Tarski–Seidenberg projection theorem over every ordered real closed field
  `POLY.isSemialgebraic_image_tail_of_isRealClosed`, uniformly
  `POLY.IsUniformlySemialgebraic.exists_optionElim`, in
  [Projection.lean](POLY/Semialgebraic/Projection.lean).

* **15.8. Schmüdgen's theorem.** In [Archimedean.lean](POLY/Positivity/Archimedean.lean):
  `POLY.MvPolynomial.mem_preordering_of_isCompact`,
  `POLY.MvPolynomial.isCompact_basicClosedSet_iff` and
  `POLY.MvPolynomial.add_C_mem_preordering_of_isCompact`.

* **15.9. Putinar's theorem.** In [Archimedean.lean](POLY/Positivity/Archimedean.lean):
  `POLY.MvPolynomial.mem_quadraticModule_of_isArchimedeanSet`,
  `POLY.MvPolynomial.isArchimedeanSet_quadraticModule_iff`,
  `POLY.MvPolynomial.isCompact_basicClosedSet_of_isArchimedeanSet` and the counterexample
  `POLY.MvPolynomial.exists_isCompact_not_isArchimedeanSet_quadraticModule`, from Jacobi's
  representation theorem `POLY.mem_of_forall_algHom_pos` in
  [Representation.lean](POLY/Positivity/Representation.lean).

* **15.10. Pólya's theorem.** `POLY.MvPolynomial.polya` in
  [Archimedean.lean](POLY/Positivity/Archimedean.lean).

## 16. Arithmetic of integer polynomials

Statements: [GAPS.md](GAPS.md#16-arithmetic-of-integer-polynomials).

* **16.1. Integer-valued polynomials (Pólya).** In
  [IntegerValued.lean](POLY/IntegerPolynomial/IntegerValued.lean):
  `POLY.Polynomial.isIntegerValued_ringChoose_X`, `POLY.Polynomial.isIntegerValued_tfae`,
  `POLY.Polynomial.eq_sum_fwdDiff_iterate_mul_ringChoose`,
  `POLY.Polynomial.exists_basis_integerValuedSubring`,
  `POLY.Polynomial.IsIntegerValued.exists_map_eq_factorial_smul`,
  `POLY.Polynomial.exists_eq_of_ratFunc_eval_mem`, the fixed divisor
  `POLY.Polynomial.dvd_values_iff_dvd_coeffs`, and
  `POLY.Polynomial.IsPrimitive.dvd_factorial_of_forall_dvd_eval`.

* **16.2. Prime divisors of values (Schur).** In
  [PrimeDivisors.lean](POLY/IntegerPolynomial/PrimeDivisors.lean):
  `POLY.Polynomial.IsIntegerValued.infinite_primeDivisors`,
  `POLY.Polynomial.infinite_setOf_forall_mem_primeDivisors`,
  `POLY.Polynomial.finite_setOf_not_mem_primeDivisors` and
  `POLY.Polynomial.mem_primeDivisors_schurExample`.

* **16.5. Kronecker's theorem.** In [Kronecker.lean](POLY/IntegerPolynomial/Kronecker.lean):
  `POLY.Polynomial.exists_eq_prod_cyclotomic_of_norm_le_one`,
  `POLY.Polynomial.mahlerMeasure_eq_one_iff` and
  `POLY.Polynomial.exists_eq_two_mul_cos_of_minpoly`.

* **16.6. Lehmer's problem; Dobrowolski's bound.** The constants $\mu_d$ and Lehmer's polynomial
  are `POLY.Polynomial.exists_one_lt_le_mahlerMeasure`,
  `POLY.Polynomial.irreducible_lehmerPolynomial`, `POLY.Polynomial.reverse_lehmerPolynomial` and
  `POLY.Polynomial.mahlerMeasure_lehmerPolynomial_mem` in
  [Lehmer.lean](POLY/IntegerPolynomial/Lehmer.lean); Dobrowolski's theorem is
  `POLY.Polynomial.dobrowolski` in [Dobrowolski.lean](POLY/IntegerPolynomial/Dobrowolski.lean),
  from the other `Dobrowolski` files and
  [ConfluentVandermonde.lean](POLY/IntegerPolynomial/ConfluentVandermonde.lean). Form:
  $\alpha$ lies in any field of characteristic $0$, $M(\alpha)$ is TauCeti's Mahler measure of an
  algebraic number, and the value of $M$ for Lehmer's polynomial is stated as membership in
  $[1.17628081,1.17628082)$.

* **16.7. Smyth's theorem.** In [Smyth.lean](POLY/IntegerPolynomial/Smyth.lean):
  `POLY.Polynomial.smyth`, the general form `POLY.Polynomial.smyth_of_reverse_ne` and the
  equality case `POLY.Polynomial.mahlerMeasure_X_pow_three_sub_X_sub_one`, from
  [SmythCore.lean](POLY/IntegerPolynomial/SmythCore.lean),
  [SmythFactor.lean](POLY/IntegerPolynomial/SmythFactor.lean) and
  [SchurContraction.lean](POLY/IntegerPolynomial/SchurContraction.lean). Form: $\theta_0$ is
  given as a real number with $\theta^3=\theta+1$, and $f^*$ is the reversal.

* **16.8. Mahler measure in several variables.** In
  [SeveralVariables.lean](POLY/IntegerPolynomial/SeveralVariables.lean), with
  `POLY.MvPolynomial.logMahlerMeasure` and `POLY.MvPolynomial.mahlerMeasure`:
  `POLY.MvPolynomial.integrableOn_log_norm_eval`, `POLY.MvPolynomial.logMahlerMeasure_mul`,
  `POLY.MvPolynomial.mahlerMeasure_mul` and
  `POLY.MvPolynomial.mahlerMeasure_eq_polynomial_mahlerMeasure`.

## 17. Composition and decomposition of polynomials

Statements: [GAPS.md](GAPS.md#17-composition-and-decomposition-of-polynomials).

* **17.2. Lüroth's theorem and intermediate fields.** In
  [Luroth.lean](POLY/Composition/Luroth.lean): `POLY.RatFunc.exists_polynomial_eq_adjoin`,
  `POLY.RatFunc.mem_adjoin_polynomial_iff`, `POLY.RatFunc.le_iff_exists_comp_eq`,
  `POLY.RatFunc.adjoin_polynomial_eq_iff`, `POLY.RatFunc.bijOn_adjoin_rightComponents` and
  `POLY.RatFunc.indecomposable_iff_forall_le`, with indecomposability
  `POLY.Polynomial.Indecomposable` in [Basic.lean](POLY/Composition/Basic.lean).

* **17.3. Ritt's first theorem.** Part (a) `POLY.Polynomial.ritt_first` in
  [RittFirst.lean](POLY/Composition/RittFirst.lean), with the elementary moves
  `POLY.Polynomial.RittMove`; part (b) `POLY.Polynomial.Indecomposable.map`; part (c)
  `POLY.RatFunc.engstrom` in [Engstrom.lean](POLY/Composition/Engstrom.lean); the examples in
  characteristic $2$ `POLY.Polynomial.ritt_counterexample_comp_eq`,
  `POLY.Polynomial.ritt_counterexample_isCompleteDecomposition`,
  `POLY.Polynomial.indecomposable_X_pow_four_add_X_sq_add_X` and
  `POLY.Polynomial.not_indecomposable_map_X_pow_four_add_X_sq_add_X`. Form: complete
  decompositions are lists, `POLY.Polynomial.IsCompleteDecomposition`, and the chain of moves is
  the reflexive transitive closure of `POLY.Polynomial.RittMove`.

* **17.4. Ritt's second theorem.** `POLY.Polynomial.ritt_second` in
  [RittSecondNecessity.lean](POLY/Composition/RittSecondNecessity.lean), with the normal forms
  `POLY.Polynomial.IsRittSolution` and the counterexample
  `POLY.Polynomial.ritt_second_counterexample` in
  [RittSecond.lean](POLY/Composition/RittSecond.lean).
  The tame and wild cases are in the files `RittSecond*`, `RittWild*` and
  [RittCount.lean](POLY/Composition/RittCount.lean) of [Composition](POLY/Composition).

* **17.6. Dickson polynomials.** In [Dickson.lean](POLY/Composition/Dickson.lean): the explicit
  formula `POLY.Polynomial.dickson_one_eq_sum` with the integer coefficients
  `POLY.Polynomial.dicksonCoeff` and `POLY.Polynomial.sub_mul_dicksonCoeff`,
  `POLY.Polynomial.dickson_one_zero`, `POLY.Polynomial.dickson_one_one_comp_two_mul_X`, and the
  composition law `POLY.Polynomial.dickson_one_mul`. Form: $D_n(x,a)$ is Mathlib's
  `Polynomial.dickson 1 a n`, and the coefficient $\frac n{n-i}\binom{n-i}i$ is the integer
  $c$ with $(n-i)c=n\binom{n-i}i$.

* **17.7. Commuting polynomials.** Parts (a) and (b) in
  [Commuting.lean](POLY/Composition/Commuting.lean): `POLY.Polynomial.comp_X_pow_eq_iff`,
  `POLY.Polynomial.comp_chebyshev_T_eq_iff` and `POLY.Polynomial.exists_chain_eq`, with the converse
  of (c) `POLY.Polynomial.commute_of_ritt_normalForm`. Part (c) is `POLY.Polynomial.ritt_commuting`
  in [CommutingRitt.lean](POLY/Composition/CommutingRitt.lean), with the other `Commuting` files of
  [Composition](POLY/Composition). Form: in (b) the conjugacy is stated as
  $\lambda\circ p_j=x^j\circ\lambda$ or $\lambda\circ p_j=T_j\circ\lambda$. Hypotheses:
  `POLY.Polynomial.ritt_commuting_map` gives the normal form over every field of characteristic $0$
  after an embedding into an algebraically closed field.

* **17.8. Indecomposability and the separated difference (Fried).** `POLY.Polynomial.fried` in
  [Fried.lean](POLY/Composition/Fried.lean), with the separated difference
  `POLY.Polynomial.separatedDifference` in
  [SeparatedDifference.lean](POLY/Composition/SeparatedDifference.lean), the monodromy group in
  [Monodromy.lean](POLY/Composition/Monodromy.lean) and
  [FriedMonodromy.lean](POLY/Composition/FriedMonodromy.lean), and the theorems of Schur and
  Burnside on permutation groups in [SchurCyclic.lean](POLY/Composition/SchurCyclic.lean),
  [BurnsidePrime.lean](POLY/Composition/BurnsidePrime.lean) and
  [BurnsideSchur.lean](POLY/Composition/BurnsideSchur.lean). Form: $F(\zeta_n)$ is any
  cyclotomic extension of $F$ of level $n$.

* **17.9. Computing decompositions.** In [Decomposition.lean](POLY/Composition/Decomposition.lean),
  with the normalized decompositions `POLY.Polynomial.IsNormalDecomposition`: uniqueness
  `POLY.Polynomial.IsNormalDecomposition.unique`, the characterization of $h^*$
  `POLY.Polynomial.IsNormalDecomposition.dvd_pow_sub_reverse_iff`, the recovery of $g$
  `POLY.Polynomial.eq_comp_iff_adicDigit_eq`, and the correctness of the procedure
  `POLY.Polynomial.kozenLandau` as `POLY.Polynomial.kozenLandau_eq_some_iff`. Form: the
  operation count is not formalized.

## Library layout

* [Composition](POLY/Composition): indecomposability, Lüroth's theorem for polynomials,
  Engstrom's theorem, Ritt's first and second theorems, Dickson polynomials, commuting
  polynomials, Fried's theorem with the monodromy group, decomposition algorithms.
* [Cyclotomic](POLY/Cyclotomic): discriminants and resultants, coefficients.
* [Division](POLY/Division): pseudo-division, the extended Euclidean algorithm.
* [FactorizationAlgorithms](POLY/FactorizationAlgorithms): distinct-degree, Berlekamp and
  Cantor–Zassenhaus factorization, Hensel lifting, the Landau–Mignotte bound, the Zassenhaus
  method, LLL-reduced bases, the norm method.
* [FiniteField](POLY/FiniteField): irreducible polynomials and Gauss's formula, the order of a
  polynomial, permutation and linearized polynomials, Chevalley–Warning.
* [Galois](POLY/Galois): splitting fields, Cardano and Ferrari, Kummer theory, solvability by
  radicals, the general polynomial, reduction modulo a prime, constructible numbers.
* [Groebner](POLY/Groebner): Buchberger's first criterion, the extension theorem, the Hilbert
  polynomial, degree bounds.
* [IntegerPolynomial](POLY/IntegerPolynomial): integer-valued polynomials, prime divisors of
  values, Kronecker, Lehmer and Dobrowolski, Smyth, the Mahler measure in several variables.
* [Interpolation](POLY/Interpolation): Newton interpolation.
* [Invariants](POLY/Invariants): Noether's bound, Chevalley–Shephard–Todd, Hochster–Eagon and
  Hironaka decompositions, invariants of binary forms.
* [Irreducibility](POLY/Irreducibility): Newton polytopes, dominant coefficients, small values,
  Cohn's criterion, trinomials, Hilbert's irreducibility theorem.
* [Nullstellensatz](POLY/Nullstellensatz): radical membership, the finiteness theorem,
  multiplicities and Stickelberger's theorem, Bézout's theorems.
* [Positivity](POLY/Positivity): one variable, Hilbert's theorem and its examples, Artin and
  Pfister, the Positivstellensatz, Artin–Lang and the real Nullstellensatz, Schmüdgen, Putinar
  and Pólya.
* [RealRoots](POLY/RealRoots): real closed fields, Descartes and Budan–Fourier, Hermite's
  quadratic form, root isolation, Vincent's theorem.
* [Resultant](POLY/Resultant): the Bézoutian, trinomial discriminants, elimination.
* [Semialgebraic](POLY/Semialgebraic): quantifier elimination and the projection theorem
  uniformly over real closed fields, transfer and completeness.
* [Squarefree](POLY/Squarefree): squarefree decomposition and Yun's algorithm, Mason–Stothers
  and Davenport.
* [Symmetric](POLY/Symmetric): complete homogeneous generators, the Artin basis, power sums,
  alternating polynomials.
