# Credits

The declarations in [POLY](POLY.lean) formalize statements selected in [GAPS.md](GAPS.md). The
mathematical sources are listed in [POLY-bib.md](POLY-bib.md) and cited in the module docstrings.

The Lean development uses Mathlib and the TauCeti revision pinned in
[lake-manifest.json](lake-manifest.json). The TauCeti definitions and results it builds on are
listed below by topic; the module docstrings credit them where they are used.

- Resultants and discriminants use TauCeti's discriminant of a monic polynomial as a product over
  its roots `Polynomial.Monic.prod_roots_eval_derivative` with `Polynomial.Monic.discr_map`, the
  binomial discriminant `discr_X_pow_sub_C`, and the sign of the reversal permutation
  `Fin.sign_revPerm`.
  [Resultant](POLY/Resultant.lean)
- Symmetric and alternating polynomials use TauCeti's alternants `TauCeti.alternant` with
  `alternant_def`, `rename_alternant`, `alternant_comp_perm` and
  `alternant_fin_val_eq_vandermonde`, the Newton polynomials `TauCeti.newtonMvPolynomial` with
  `eq_newtonMvPolynomial_iff`, the identity `sum_range_hsymm_mul_neg_one_pow_mul_esymm`,
  `Multiset.mul_esymm_eq_sum`, the power-sum expansions `sum_card_smul_psumPart_partition` and
  `psumPart_partition_eq_sum_prod_X`, and the class sizes `TauCeti.zPart` with
  `card_partition_parts_div_zPart_fin`.
  [Symmetric](POLY/Symmetric.lean)
- Irreducibility criteria use TauCeti's Rouché-type root count
  `IsZeroMultiplicity.countP_dist_lt_eq_of_norm_sub_lt_add` with
  `Polynomial.Monic.irreducible_of_card_outer_roots_eq_one`, Newton polygons `newtonPolygon` and
  `newtonSlopes` with the slope lemmas of Dumas's theorem, the `p`-adic valuation
  `padicRealValuation`, and the Kronecker substitution `Finsupp.exists_injOn_weight` with
  `MvPolynomial.coeff_aeval_X_pow_weight`.
  [Irreducibility](POLY/Irreducibility.lean)
- Real algebra uses TauCeti's real closures `TauCeti.RealClosure.exists_realClosure` with the
  algebraic closedness of `QuadraticAlgebra R (-1) 0` over a real closed field, the intermediate
  value property `Polynomial.exists_root_Ioo_of_mul_neg`, the signs at infinity
  `Polynomial.exists_sign_atTop`, sign variations at points, one-sided and at infinity from
  `TauCeti.Sturm`, Sturm sequences and Tarski queries `Polynomial.tarskiQuery`, traces over roots
  `Matrix.trace_aeval_eq_sum_roots_charpoly_of_splits`, the homogenization lemma
  `aeval_homogenize_eq_sum`, orderings of semireal fields `IsSemireal.exists_linearOrder`,
  extensions of preorderings `Subsemiring.IsPreordering.exists_linearOrder` with
  `isPreordering_adjoin`, and Pfister forms in the semiring of form classes `RegularFormClass`
  with `equivalent_binaryNormalForm_of_mem_unitValueSet`.
  [RealRoots](POLY/RealRoots.lean)
  [Positivity](POLY/Positivity.lean)
- The projection theorem over every real closed field uses TauCeti's sign determination
  `SignDetermination.sampleProduct`, `exists_mem_signSamples_sign_eq` and `fullInverse` with
  `Polynomial.fullInverse_mulVec_tarskiQuery`, the parametric Tarski queries
  `isSemialgebraic_setOf_tarskiQuery_map_eval` and degree strata
  `isSemialgebraic_setOf_natDegree_map_eval_eq`, the semialgebraic-set API `IsSemialgebraic`
  with `exists_eq_setOf_sign_eval`, and the class `HasSemialgebraicProjections` with
  `hasSemialgebraicProjections_iff_forall_definable_isSemialgebraic` and
  `exists_isQF_realize_iff`. The root counts over ordered fields use the sign variations
  `signVariationsAt_map`, `signVariationsAtTop_map` and `signVariationsAtBot_map` along
  embeddings into a real closure.
  Uniform quantifier elimination adapts TauCeti's parametric Tarski queries to integer
  coefficients (`tarskiQuery_eq_permanencesMinusVariations_signedPsc`, `signedPsc_map_map`),
  and uses TauCeti's sign-condition normal form of quantifier-free formulas
  `BoundedFormula.exists_isQF_realize_iff_sign`, the ordered structures `orderedStructure_sum`,
  and `RingHom.strictMono_of_isRealClosed`; the transfer uses Mathlib's
  `StrongHomClass.realize_boundedFormula`. Cohen and Mahboubi (2012) is the prior formal proof
  of quantifier elimination for real closed fields.
  [Semialgebraic](POLY/Semialgebraic.lean)
- Cyclotomic polynomials and finite fields use TauCeti's computable cyclotomic coefficients
  `TauCeti.cyclotomicCoeffs` with `TauCeti.ofCoeffList_reverse_cyclotomicCoeffs`, the existence
  of monic irreducible polynomials of every degree `TauCeti.exists_monic_irreducible_natDegree_eq`,
  the degree bound `MvPolynomial.totalDegree_bind₁_le`, Dickson polynomials
  `Polynomial.dickson_one_eval_add`, and primitive roots
  `exists_isPrimitiveRoot_of_dvd_natCard_sub_one`.
  [Cyclotomic](POLY/Cyclotomic.lean)
  [FiniteField](POLY/FiniteField.lean)
- Factorization algorithms use TauCeti's multiquadratic fields: the degree
  `TauCeti.Multiquadratic.finrank_adjoin_sqrt_primes`, the automorphism count
  `card_aut_adjoin_sqrt_primes` and the sign patterns `signPattern_injective`.
  [FactorizationAlgorithms](POLY/FactorizationAlgorithms.lean)
- Galois theory uses TauCeti's Galois-group labels `TauCeti.HasGaloisLabel` with the cubic
  criteria `hasGaloisLabel_three_zero_iff` and `hasGaloisLabel_three_one_iff`, Kummer fields
  `TauCeti.kummerField` with `finrank_kummerField`, full symmetric Galois groups
  `Polynomial.HasFullSymmetricGaloisGroup`, solvability in degree at most four
  `Polynomial.isSolvable_gal_of_natDegree_le_four`, algebraic independence of the elementary
  symmetric polynomials `algebraicIndependent_esymm`, factor degrees with cycle types
  `Polynomial.factorDegrees` and `Equiv.Perm.fullCycleType` with
  `fullCycleType_galActionHom_restrict_eq_factorDegrees`, the Chebotarev density of Frobenius
  classes `hasNaturalDensity_frobeniusPrimeSet`, and the prime count `primeCount`.
  [Galois](POLY/Galois.lean)
- Composition of polynomials uses TauCeti's criteria for double transitivity
  `is_two_pretransitive_iff_irreducible_divByMonic` and primitivity
  `isPreprimitive_iff_isAtom_adjoin_simple` of Galois actions, transitivity
  `Polynomial.Gal.galActionAux_isPretransitive`, Hensel's lemma for power series
  `Polynomial.Monic.existsUnique_isRoot_constantCoeff_eq`, and the rescaling of Laurent series
  `TauCeti.LaurentSeries.rescale`.
  [Composition](POLY/Composition.lean)
- Gröbner bases and the Nullstellensatz use TauCeti's remainders `MonomialOrder.IsRemainder`,
  Gröbner bases with standard monomials and the existence results
  `MonomialOrder.exists_finset_isGroebnerBasis` and `exists_isReducedGroebnerBasis`, positive
  weights realizing a monomial order `MonomialOrder.exists_pos_weight_lt`, dehomogenization
  `dehomogenize`, the dimensions `finrank_restrictTotalDegree`, Krull dimension through
  transcendence degree `ringKrullDim_eq_toNat_trdeg`, determinants of block-diagonal matrices
  `Matrix.det_blockDiagonal'`, and characteristic polynomials of unipotent maps
  `LinearMap.charpoly_eq_pow_of_isNilpotent_sub_smul`.
  [Groebner](POLY/Groebner.lean)
  [Nullstellensatz](POLY/Nullstellensatz.lean)
- Invariant theory uses TauCeti's invariant subalgebra
  `Representation.symmetricAlgebraInvariants` with the Reynolds operator
  `symmetricAlgebraReynolds` and its rank `finrank_symmetricAlgebraInvariants`, the
  pseudoreflection subgroup `Representation.pseudoreflectionSubgroup` with the
  Chevalley–Shephard–Todd theorem
  `exists_bijective_aeval_symmetricAlgebraInvariants_dual_of_pseudoreflectionSubgroup_eq_top`,
  the inertia and reflecting-hyperplane results `inertia_quotient_pseudoreflectionSubgroup_eq_bot`,
  `prod_dual_inertia_sub_one_dvd_jacobian` and
  `sum_card_dual_inertia_sub_one_eq_card_pseudoreflections`, Cohen–Macaulay rings
  `TauCeti.Ring.IsCohenMacaulay`, linear Noether normalization
  `TauCeti.exists_linear_normalization_of_finite`, Hilbert series
  `TauCeti.SymmetricAlgebra.mk_finrank_mul_one_sub_X_pow`, `sl₂` triples
  `IsSl2Triple.finrank_ker_toEnd_e_inf_eigenspace_add_finrank_eigenspace_add_two`, flows of
  locally nilpotent derivations `Derivation.taylorExpAt`, finite generation of coinvariants
  `TauCeti.ComoduleAlgebra.finiteType_coinvariants` and
  `TauCeti.ComoduleAlgebra.fg_coinvariants_symmetricAlgebra`, the linear reductivity of the
  special linear group
  `TauCeti.SpecialLinear.linearlyReductiveCommHopfAlgProperty_coordinateHopfAlgebra`, and the
  separation of functions by points
  `TauCeti.GeneralLinear.eq_of_forall_generalLinearToPoint_apply_eq`.
  [Invariants](POLY/Invariants.lean)
- Integer polynomials use TauCeti's Mahler measure of algebraic numbers `TauCeti.mahlerMeasure`
  with the primitive minimal polynomial `primitiveMinpoly_eq_minpoly_int`, Hadamard's inequality
  `Matrix.norm_det_le_prod_norm_toLp`, the integral span of the binomial polynomials
  `TauCeti.ringChooseSpan` with its basis `ringChooseSpanBasisX`, and the instance
  `TauCeti.moduleNNRat`.
  [IntegerPolynomial](POLY/IntegerPolynomial.lean)
