# Credits

The declarations in [POLY](POLY.lean) formalize statements selected in [GAPS.md](GAPS.md). The
mathematical sources are listed in [POLY-bib.md](POLY-bib.md) and cited in the module docstrings.

The Lean development uses Mathlib and the TauCeti revision pinned in
[lake-manifest.json](lake-manifest.json). The TauCeti definitions and results it builds on are
listed below by topic.

- Symmetric and alternating polynomials use TauCeti's alternants `TauCeti.alternant` with
  `alternant_def`, `rename_alternant`, `alternant_comp_perm` and
  `alternant_fin_val_eq_vandermonde`, the sign of the reversal permutation `Fin.sign_revPerm`,
  and the Newton polynomials `TauCeti.newtonMvPolynomial`.
  [Symmetric](POLY/Symmetric.lean)
- Real algebra uses TauCeti's real closures `TauCeti.RealClosure.exists_realClosure`, the
  intermediate value property `Polynomial.exists_root_Ioo_of_mul_neg`, sign variations at points
  and at infinity `TauCeti.Sturm.signVariationsAt`, Tarski queries `Polynomial.tarskiQuery`, and
  the field `QuadraticAlgebra R (-1) 0` over a semireal field.
  [RealRoots](POLY/RealRoots.lean)
  [Positivity](POLY/Positivity.lean)
- Cyclotomic polynomials and finite fields use TauCeti's computable cyclotomic coefficients
  `TauCeti.cyclotomicCoeffs` with `TauCeti.ofCoeffList_reverse_cyclotomicCoeffs`, and the
  existence of monic irreducible polynomials of every degree
  `TauCeti.exists_monic_irreducible_natDegree_eq`.
  [Cyclotomic](POLY/Cyclotomic.lean)
  [FiniteField](POLY/FiniteField.lean)
  [FactorizationAlgorithms](POLY/FactorizationAlgorithms.lean)
- Galois theory uses TauCeti's Galois-group labels `TauCeti.HasGaloisLabel` with the cubic
  criteria `hasGaloisLabel_three_zero_iff` and `hasGaloisLabel_three_one_iff` (the proofs for the
  cubic examples follow TauCeti's pattern), Kummer fields `TauCeti.kummerField` with
  `finrank_kummerField`, full symmetric Galois groups `Polynomial.HasFullSymmetricGaloisGroup`,
  solvability in degree at most four `Polynomial.isSolvable_gal_of_natDegree_le_four`, and factor
  degrees with cycle types `Polynomial.factorDegrees` and `Equiv.Perm.fullCycleType`.
  [Galois](POLY/Galois.lean)
- Gröbner bases and invariants use TauCeti's remainders `MonomialOrder.IsRemainder`, reduced
  Gröbner bases `IsReducedGroebnerBasis` and standard monomials, the invariant subalgebra
  `Representation.symmetricAlgebraInvariants`, the pseudoreflection subgroup
  `Representation.pseudoreflectionSubgroup`, the Chevalley–Shephard–Todd theorem
  `exists_bijective_aeval_symmetricAlgebraInvariants_dual_of_pseudoreflectionSubgroup_eq_top`,
  Cohen–Macaulay rings `TauCeti.Ring.IsCohenMacaulay`, and finite generation of coinvariants
  `TauCeti.ComoduleAlgebra.fg_coinvariants_symmetricAlgebra`.
  [Groebner](POLY/Groebner.lean)
  [Invariants](POLY/Invariants.lean)
- Integer polynomials use TauCeti's Mahler measure of algebraic numbers `TauCeti.mahlerMeasure`
  and the integral span of the binomial polynomials `TauCeti.ringChooseSpan`.
  [IntegerPolynomial](POLY/IntegerPolynomial.lean)
