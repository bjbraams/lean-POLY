import Mathlib
import TauCeti.FieldTheory.GaloisGroups.Symmetric.Basic
import TauCeti.FieldTheory.Kummer.Degree
import TauCeti.GroupTheory.Perm.Partition
import TauCeti.NumberTheory.ArithmeticDirichletSeries.NaturalDensity
import TauCeti.RingTheory.Polynomial.FactorDegrees

/-!
# Solving polynomial equations by radicals: suggested statements

This file is not the roadmap: the roadmap is `README.md`, and this file is not an exhaustive
checklist. It states, against the pinned Mathlib and Tau Ceti, the statements of the README that
carry a Lean name, each with every conclusion the README attaches to it, together with the
definitions their statements need.

The headline theorems, each with `sorry`, are the extension of isomorphisms to splitting fields
`IsSplittingField.exists_ringEquiv_extend` and the degree bound
`IsSplittingField.finrank_dvd_factorial_natDegree`; the generation of a cyclic extension by a
Lagrange resolvent `adjoin_lagrangeResolvent_eq_top`; the Kummer correspondence
`kummerField_le_kummerField_iff`, `exists_eq_kummerField_iff` with the Galois group
`exists_algEquiv_kummerField_mulEquiv`; Cardano's formula `cardano`, Ferrari's cubic
`ferrari_prod_X_sub_C_sq` and Ferrari's factorization `ferrari_factorization`; the fixed field of
the symmetric group `MvPolynomial.fixedField_range_permAlgEquivHom`, the theorem of Abel and
Ruffini `notMem_solvableByRad_of_mem_rootSet_genericPolynomial` and the quintics
`hasFullSymmetricGaloisGroup_X_pow_five_sub_C_mul_X_add_C`; the agreement of geometric and
algebraic constructibility `isRulerCompassConstructible_iff`, the quadratic towers
`mem_constructibleField_iff_exists_tower` and the two halves of the theorem of Gauss and Wantzel
`exp_mem_constructibleField_iff_totient`, `Nat.totient_eq_two_pow_iff`; and the density theorem
for factorization patterns `tendsto_card_primes_factorDegrees`. The other statements with `sorry`
are the steps these theorems rest on: the splitting fields of cofactors, the values in the base
field, the inversion and the non-vanishing of the Lagrange resolvents, the generation of abelian
extensions by `n`-th roots, the existence and resolvent forms of Cardano's formula, the action of
`Sₙ` on rational functions with the degree `n!` over the symmetric functions, the irreducibility
of the general polynomial, the degrees of constructible numbers and the Galois extensions of
degree `2ᵏ`, and the two counting lemmas of Layer 7.

Nine statements are short compositions and are proved here; they are API of the owned
definitions or corollaries, and not targets: the homomorphism form of the extension theorem
`IsSplittingField.exists_ringHom_extend` (from Mathlib's `Polynomial.IsSplittingField.lift`),
`lagrangeResolvent_apply` and the eigenvector identity `lagrangeResolvent_apply_mul`, Vieta's
formulas `vieta_of_X_pow_four_add` with their consequences
`ferrari_prod` and `ferrari_sum`, `mem_constructibleField_of_sq_mem`, `constructibleField_le`,
and the theorem of Gauss and Wantzel in its geometric form `isRulerCompassConstructible_exp_iff`,
which is proved from the admitted `isRulerCompassConstructible_iff`,
`exp_mem_constructibleField_iff_totient` and `Nat.totient_eq_two_pow_iff`.

The README's other statements are in prose there, each because it is one step from a Lean-named
statement or from a supplier: the uniqueness of splitting fields over `K` (the case `σ = id` of
1.1, which is Mathlib's `Polynomial.IsSplittingField.algEquiv`); the algebraic independence of the
elementary symmetric polynomials in 5.1 (Mathlib's `MvPolynomial.esymmAlgHom_injective` read
through `algebraicIndependent_iff_injective_aeval`); and the Galois group `Sₙ` of the general
polynomial in 5.3, which for `n ≥ 2` and `(n, char F) ≠ (2, 2)` is the first level of Odoni's
theorem, ArithmeticDynamics 5.59, and in the remaining cases (`n ≤ 1`, and the quadratic in
characteristic `2`) follows in a line from the irreducibility stated here. Two statements of 2.1
are remarks there and not statements here, because ClassicalArithmeticCompletion 7.71 states
them for the resolvents of a finite Galois group: the eigenvector identity in the Galois case,
and `(1, y) ∈ F`, the trace.

Conventions. Polynomials are Mathlib's `Polynomial`, with `Polynomial.Splits` and
`Polynomial.discr`; Galois groups of polynomials are `Polynomial.Gal`, acting on roots through
`Polynomial.Gal.galActionHom`. "Galois group `Sₙ`" is Tau Ceti's
`Polynomial.HasFullSymmetricGaloisGroup`. A root is expressible by radicals when it lies in
Mathlib's `solvableByRad F (AlgebraicClosure F)`. `F(t₁, …, tₙ)` is
`FractionRing (MvPolynomial (Fin n) F)`, and `sⱼ` is `MvPolynomial.esymm (Fin n) F j`; the
general polynomial is Mathlib's `Polynomial.freeMonic` over that field. Kummer
fields are Tau Ceti's `TauCeti.kummerField`; generated subfields are `IntermediateField.adjoin`;
the roots of unity in a field are `Polynomial.nthRootsFinset`. Fermat numbers are
`Nat.fermatNumber`. Natural density of sets of primes is Tau Ceti's
`NumberField.Set.HasNaturalDensity`; factorization patterns are Tau Ceti's
`Polynomial.factorDegrees`, and cycle types with fixed points are Tau Ceti's
`Equiv.Perm.fullCycleType`. The definitions carry no `sorry`.

Supplier lemmas of Mathlib, and of the Tau Ceti modules imported here, that a route uses are
checked by `#check` at the end of the layer that uses them. Supplier lemmas of Tau Ceti that occur
in no statement and lie in other modules are named, with their files, in the docstrings of the
statements whose routes or remarks use them.

The declarations live in the namespace `TauCetiRoadmap.SolvingPolynomialEquationsByRadicals`; in
Tau Ceti they belong to the namespace `TauCeti` or to the namespaces of the objects they are
about.
-/

noncomputable section

open Polynomial IntermediateField Module

namespace TauCetiRoadmap.SolvingPolynomialEquationsByRadicals

/-! ## Layer 1: splitting fields -/

section SplittingField

variable {K L : Type*} [Field K] [Field L] [Algebra K L]

/-- **Extension of a field homomorphism to a splitting field** (Stewart, Lemma 9.5, p. 131): if
`L` is a splitting field of `f` over `K`, `σ : K →+* K'` and `σ(f)` splits over the `K'`-algebra
`M`, then `σ` extends to a field homomorphism `L →+* M`. Proved from Mathlib's
`Polynomial.IsSplittingField.lift`, with `M` a `K`-algebra through `σ`. -/
theorem IsSplittingField.exists_ringHom_extend {K' M : Type*} [Field K'] [Field M] [Algebra K' M]
    (σ : K →+* K') (f : K[X]) [Polynomial.IsSplittingField K L f]
    (hf : ((f.map σ).map (algebraMap K' M)).Splits) :
    ∃ τ : L →+* M, ∀ x : K, τ (algebraMap K L x) = algebraMap K' M (σ x) := by
  let : Algebra K M := ((algebraMap K' M).comp σ).toAlgebra
  have h : (f.map (algebraMap K M)).Splits := by
    rw [show algebraMap K M = (algebraMap K' M).comp σ from rfl, ← Polynomial.map_map]
    exact hf
  exact ⟨(Polynomial.IsSplittingField.lift L f h).toRingHom,
    fun x ↦ (Polynomial.IsSplittingField.lift L f h).commutes x⟩

/-- **Extension of an isomorphism to splitting fields** (Stewart, Theorem 9.6, p. 131): if
`σ : K ≃+* K'`, `L` is a splitting field of `f` over `K` and `L'` one of `σ(f)` over `K'`, then
`σ` extends to an isomorphism `L ≃+* L'`. -/
theorem IsSplittingField.exists_ringEquiv_extend {K' L' : Type*} [Field K'] [Field L']
    [Algebra K' L'] (σ : K ≃+* K') (f : K[X]) [Polynomial.IsSplittingField K L f]
    [Polynomial.IsSplittingField K' L' (f.map (σ : K →+* K'))] :
    ∃ τ : L ≃+* L', ∀ x : K, τ (algebraMap K L x) = algebraMap K' L' (σ x) := by
  sorry

/-- **Splitting fields of cofactors.** If `L` is a splitting field of `f ≠ 0` over `K`, `E` is an
intermediate field and `f = r q` over `E` with all roots of `r` in `L` lying in `E`, then `L` is
a splitting field of `q` over `E`. -/
theorem IsSplittingField.of_map_eq_mul {f : K[X]} (hf : f ≠ 0) [Polynomial.IsSplittingField K L f]
    {E : IntermediateField K L} {r q : E[X]} (hfac : f.map (algebraMap K E) = r * q)
    (hr : ∀ x ∈ r.rootSet L, x ∈ E) : Polynomial.IsSplittingField E L q := by
  sorry

/-- **The degree of a splitting field divides `n!`** (Lang, Chapter V, Exercise 8, p. 253), for
every polynomial, separable or not. For separable `f` the degree is the order of the Galois group
and the statement is Tau Ceti's `TauCeti.natCard_gal_dvd_factorial_natDegree`
(`TauCeti/FieldTheory/GaloisGroups/Degree.lean`). -/
theorem IsSplittingField.finrank_dvd_factorial_natDegree (f : K[X])
    [Polynomial.IsSplittingField K L f] :
    Module.finrank K L ∣ f.natDegree.factorial := by
  sorry

-- Route tool of Layer 1: the uniqueness of splitting fields over a fixed base.
#check @Polynomial.IsSplittingField.algEquiv

end SplittingField

/-! ## Layer 2: Lagrange resolvents and cyclic extensions -/

section Resolvent

variable {F E : Type*} [Field F] [Field E] [Algebra F E]

/-- The **Lagrange resolvent** `(η, y) = ∑_{k<n} ηᵏ σᵏ(y)` of `y ∈ E` with respect to an
automorphism `σ` of `E/F` and `η ∈ F`, as an `F`-linear map in `y` (Escofier, §10.6.1, p. 183). -/
def lagrangeResolvent (σ : E ≃ₐ[F] E) (n : ℕ) (η : F) : E →ₗ[F] E :=
  ∑ k ∈ Finset.range n, η ^ k • (σ ^ k).toLinearMap

/-- The defining sum of the Lagrange resolvent. -/
theorem lagrangeResolvent_apply (σ : E ≃ₐ[F] E) (n : ℕ) (η : F) (y : E) :
    lagrangeResolvent σ n η y = ∑ k ∈ Finset.range n, algebraMap F E (η ^ k) * (σ ^ k) y := by
  rw [lagrangeResolvent, LinearMap.sum_apply]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [LinearMap.smul_apply, AlgEquiv.toLinearMap_apply, Algebra.smul_def]

/-- **`σ` multiplies the resolvent by `η⁻¹`** (Escofier, §10.6.2, property 1, p. 183): if
`σⁿ = 1` and `ηⁿ = 1`, then `η σ((η, y)) = (η, y)`, for every automorphism `σ` of an extension
`E/F`, Galois or not. Proved here by shifting the sum. When `σ` generates the Galois group of a
finite Galois extension this is the equivariance of ClassicalArithmeticCompletion 7.71. -/
theorem lagrangeResolvent_apply_mul {σ : E ≃ₐ[F] E} {n : ℕ} (hσ : σ ^ n = 1) {η : F}
    (hη : η ^ n = 1) (y : E) :
    algebraMap F E η * σ (lagrangeResolvent σ n η y) = lagrangeResolvent σ n η y := by
  have h : ∀ k : ℕ, algebraMap F E η * σ (algebraMap F E (η ^ k) * (σ ^ k) y) =
      algebraMap F E (η ^ (k + 1)) * (σ ^ (k + 1)) y := fun k ↦ by
    rw [map_mul, AlgEquiv.commutes, pow_succ' σ k, AlgEquiv.mul_apply, pow_succ' η k, map_mul,
      mul_assoc]
  rw [lagrangeResolvent_apply, map_sum, Finset.mul_sum, Finset.sum_congr rfl fun k _ ↦ h k]
  cases n with
  | zero => simp
  | succ m =>
    rw [Finset.sum_range_succ, Finset.sum_range_succ' _ m, hσ, hη]
    simp

/-- **Resolvents with values in the base field** (Escofier, §10.6.2, properties 3 and 4,
p. 183): if `σ` generates `Gal(E/F)`, cyclic of order `n`, and `ηⁿ = 1`, then `(η, y)ⁿ` and
`(η, y) (η⁻¹, y)` lie in `F`. Property 2, `(1, y) ∈ F`, is not stated here: `(1, y)` is the trace
of `y`, by ClassicalArithmeticCompletion 7.71 at the trivial character. -/
theorem lagrangeResolvent_mem_range [FiniteDimensional F E] [IsGalois F E] {σ : E ≃ₐ[F] E}
    (hgen : ∀ τ : E ≃ₐ[F] E, τ ∈ Subgroup.zpowers σ) {n : ℕ} (hn : orderOf σ = n) {η : F}
    (hη : η ^ n = 1) (y : E) :
    lagrangeResolvent σ n η y ^ n ∈ (algebraMap F E).range ∧
      lagrangeResolvent σ n η y * lagrangeResolvent σ n η⁻¹ y ∈ (algebraMap F E).range := by
  sorry

/-- **Inversion of the resolvents** (Escofier, §10.6.2, property 5, p. 183): if `F` contains a
primitive `n`-th root of unity, then `∑_{η ∈ μₙ} η⁻ʳ (η, y) = n σʳ(y)` for `r < n`; the case
`r = 0` is `y = (1/n) ∑_{η ∈ μₙ} (η, y)`. -/
theorem sum_inv_pow_mul_lagrangeResolvent {n : ℕ} {ζ : F} (hζ : IsPrimitiveRoot ζ n)
    (σ : E ≃ₐ[F] E) (y : E) {r : ℕ} (hr : r < n) :
    ∑ η ∈ nthRootsFinset n (1 : F), algebraMap F E (η⁻¹ ^ r) * lagrangeResolvent σ n η y =
      (n : E) * (σ ^ r) y := by
  sorry

/-- **Some resolvent is nonzero**: if `σ` has finite order `n > 0`, then for every `η ∈ F` the
`F`-linear map `y ↦ (η, y)` is not zero, by Dedekind's independence of the automorphisms
`σᵏ`, `k < n`. -/
theorem exists_lagrangeResolvent_ne_zero {σ : E ≃ₐ[F] E} (hσ : 0 < orderOf σ) (η : F) :
    ∃ y : E, lagrangeResolvent σ (orderOf σ) η y ≠ 0 := by
  sorry

/-- **A nonzero resolvent generates the cyclic extension** (Escofier, §10.5, p. 182; Lang,
Chapter VI, Theorem 6.2 (i), p. 289): if `σ` generates `Gal(E/F)`, of order `n`, `ζ ∈ F` is a
primitive `n`-th root of unity and `r = (ζ, y) ≠ 0`, then `E = F(r)` and `rⁿ ∈ F`. In the other
direction, that `F(α)` with `αⁿ ∈ F` is cyclic of degree dividing `n`, is Tau Ceti's
`TauCeti.isCyclic_of_pow_eq_of_adjoin_eq_top` and `TauCeti.finrank_eq_of_pow_eq_of_adjoin_eq_top`
(`TauCeti/FieldTheory/Kummer/Cyclic.lean`). -/
theorem adjoin_lagrangeResolvent_eq_top [FiniteDimensional F E] [IsGalois F E]
    {σ : E ≃ₐ[F] E} (hgen : ∀ τ : E ≃ₐ[F] E, τ ∈ Subgroup.zpowers σ) {ζ : F}
    (hζ : IsPrimitiveRoot ζ (orderOf σ)) {y : E}
    (hy : lagrangeResolvent σ (orderOf σ) ζ y ≠ 0) :
    F⟮lagrangeResolvent σ (orderOf σ) ζ y⟯ = ⊤ ∧
      lagrangeResolvent σ (orderOf σ) ζ y ^ orderOf σ ∈ (algebraMap F E).range := by
  sorry

-- Route tools of Layer 2: the count of the `n`-th roots of unity, Dedekind's independence of
-- algebra maps, and Mathlib's characterization of cyclic extensions.
#check @IsPrimitiveRoot.card_nthRootsFinset
#check @linearIndependent_toLinearMap
#check @isCyclic_tfae

end Resolvent

/-! ## Layer 3: the Kummer correspondence -/

section Kummer

/-- **Finite abelian extensions of exponent dividing `n` are generated by `n`-th roots** (Lang,
Chapter VI, proof of Theorem 8.2, p. 295): if `F` contains the `n`-th roots of unity and `M/F` is
a finite abelian extension whose Galois group has exponent dividing `n`, then `M` is generated
over `F` by elements whose `n`-th powers lie in `F`. -/
theorem adjoin_pow_eq_algebraMap_eq_top {F M : Type*} [Field F] [Field M] [Algebra F M]
    [FiniteDimensional F M] [IsAbelianGalois F M] {n : ℕ} [NeZero n] [HasEnoughRootsOfUnity F n]
    (hexp : Monoid.exponent (M ≃ₐ[F] M) ∣ n) :
    adjoin F {x : M | ∃ a : F, x ^ n = algebraMap F M a} = ⊤ := by
  sorry

variable {F : Type*} [Field F] (Ω : Type*) [Field Ω] [Algebra F Ω] [IsAlgClosure F Ω]
  {n : ℕ} [NeZero n] [HasEnoughRootsOfUnity F n]

/-- **The Kummer correspondence preserves and reflects inclusions** (Lang, Chapter VI,
Theorem 8.2, p. 295): for subgroups `B, B'` of `F^×` containing `F^{×n}`,
`F(B^{1/n}) ⊆ F(B'^{1/n})` exactly when `B ⊆ B'`. Inside a finite Kummer field this follows from
Tau Ceti's `TauCeti.finrank_eq_relIndex_inf_comap`
(`TauCeti/FieldTheory/Kummer/IntermediateField.lean`); here `B` and `B'` are arbitrary. -/
theorem kummerField_le_kummerField_iff {B B' : Subgroup Fˣ}
    (hB : (powMonoidHom n : Fˣ →* Fˣ).range ≤ B) (hB' : (powMonoidHom n : Fˣ →* Fˣ).range ≤ B') :
    TauCeti.kummerField Ω n B ≤ TauCeti.kummerField Ω n B' ↔ B ≤ B' := by
  sorry

/-- **The image of the Kummer correspondence** (Lang, Chapter VI, Theorem 8.2, p. 295): an
intermediate field `L` of `Ω/F` is `F(B^{1/n})` for a subgroup `F^{×n} ⊆ B ⊆ F^×` exactly when
`L/F` is abelian and its Galois group has exponent dividing `n`. For `L` inside a finite Kummer
field this is Tau Ceti's `TauCeti.kummerField_inf_comap_eq`
(`TauCeti/FieldTheory/Kummer/IntermediateField.lean`); here `L` is any intermediate field of
`Ω/F`, finite or not. -/
theorem exists_eq_kummerField_iff (L : IntermediateField F Ω) :
    (∃ B : Subgroup Fˣ, (powMonoidHom n : Fˣ →* Fˣ).range ≤ B ∧
        L = TauCeti.kummerField Ω n B) ↔
      IsAbelianGalois F L ∧ Monoid.exponent (L ≃ₐ[F] L) ∣ n := by
  sorry

/-- **The Galois group of a Kummer extension and the Kummer pairing** (Lang, Chapter VI,
Theorem 8.1, pp. 294–295, which states the dual form `B/F^{×n} ≃ Hom(Gal, μₙ)`): if
`F^{×n} ⊆ B` and `B/F^{×n}` is finite, there is an isomorphism
`Gal(F(B^{1/n})/F) ≃* Hom(B/F^{×n}, μₙ)` sending `τ` to the character `b ↦ τ(β)/β`, for any
`β` with `βⁿ = b`. -/
theorem exists_algEquiv_kummerField_mulEquiv {B : Subgroup Fˣ}
    (hB : (powMonoidHom n : Fˣ →* Fˣ).range ≤ B)
    [Finite (B ⧸ (powMonoidHom n : Fˣ →* Fˣ).range.subgroupOf B)] :
    ∃ e : (TauCeti.kummerField Ω n B ≃ₐ[F] TauCeti.kummerField Ω n B) ≃*
        (B ⧸ (powMonoidHom n : Fˣ →* Fˣ).range.subgroupOf B →* rootsOfUnity n F),
      ∀ (τ : TauCeti.kummerField Ω n B ≃ₐ[F] TauCeti.kummerField Ω n B) (b : B)
        (β : TauCeti.kummerField Ω n B),
        β ^ n = algebraMap F (TauCeti.kummerField Ω n B) ((b : Fˣ) : F) →
          τ β = algebraMap F (TauCeti.kummerField Ω n B)
            (((e τ (QuotientGroup.mk b) : rootsOfUnity n F) : Fˣ) : F) * β := by
  sorry

-- Route tools of Layer 3: `n`-th roots in an algebraically closed field, the count of the
-- characters of a finite abelian group, and Tau Ceti's Kummer fields (inclusion criterion,
-- degree, abelian Galois group of exponent dividing `n`, the Kummer pairing).
#check @IsAlgClosed.exists_pow_nat_eq
#check @CommGroup.card_monoidHom_of_hasEnoughRootsOfUnity
#check @TauCeti.kummerField_le_iff
#check @TauCeti.finrank_kummerField
#check @TauCeti.isAbelianGalois_kummerField
#check @TauCeti.exponent_algEquiv_kummerField_dvd
#check @AlgEquiv.apply_div_self_eq_of_pow_eq

end Kummer

/-! ## Layer 4: cubic and quartic equations -/

section CubicQuartic

variable {K : Type*} [Field K]

/-- **Cardano's formula** (Stewart, §1.4, (1.3)–(1.8), pp. 25–26, and the three roots, p. 27,
where Stewart's `u`, `v` are the cubes of the `u`, `v` here): if `ω` is a primitive cube root of
unity, `u³ + v³ = -q` and `uv = -p/3`, then
`X³ + pX + q = (X - (u + v))(X - (ωu + ω²v))(X - (ω²u + ωv))`. The reduction of a general cubic to
this form keeps the splitting field, by Tau Ceti's `Polynomial.isSplittingField_comp_X_add_C_iff`
(`TauCeti/FieldTheory/GaloisGroups/Depression.lean`). -/
theorem cardano {ω p q u v : K} (hω : IsPrimitiveRoot ω 3) (huv₃ : u ^ 3 + v ^ 3 = -q)
    (huv : u * v = -p / 3) :
    X ^ 3 + C p * X + C q =
      (X - C (u + v)) * (X - C (ω * u + ω ^ 2 * v)) * (X - C (ω ^ 2 * u + ω * v)) := by
  sorry

/-- **Cardano's quantities exist** (Stewart, §1.4, (1.6)–(1.7), pp. 25–26, where `u`, `v` are
the cubes of the `u`, `v` here): over an algebraically closed field in which `3 ≠ 0`, every
`p, q` admit `u, v` with `u³ + v³ = -q` and `uv = -p/3`. -/
theorem exists_cardano [IsAlgClosed K] (h3 : (3 : K) ≠ 0) (p q : K) :
    ∃ u v : K, u ^ 3 + v ^ 3 = -q ∧ u * v = -p / 3 := by
  sorry

/-- **Cardano's formula from the Lagrange resolvents** (Escofier, §10.7, pp. 184–186): if
`X³ + pX + q = (X - α₀)(X - α₁)(X - α₂)` and `ω` is a primitive cube root of unity, then
`u = (α₀ + ωα₁ + ω²α₂)/3` and `v = (α₀ + ω²α₁ + ωα₂)/3` satisfy `u³ + v³ = -q` and
`uv = -p/3`, and `α₀ = u + v`, `α₁ = ω²u + ωv`, `α₂ = ωu + ω²v`. -/
theorem exists_cardano_of_roots {ω p q : K} (hω : IsPrimitiveRoot ω 3) {α : Fin 3 → K}
    (hf : X ^ 3 + C p * X + C q = ∏ i, (X - C (α i))) {u v : K}
    (hu : 3 * u = α 0 + ω * α 1 + ω ^ 2 * α 2) (hv : 3 * v = α 0 + ω ^ 2 * α 1 + ω * α 2) :
    u ^ 3 + v ^ 3 = -q ∧ u * v = -p / 3 ∧
      α 0 = u + v ∧ α 1 = ω ^ 2 * u + ω * v ∧ α 2 = ω * u + ω ^ 2 * v := by
  sorry

variable {R : Type*} [CommRing R] {b c d : R} {α : Fin 4 → R}

/-- **Vieta's formulas for the depressed quartic**, by comparing coefficients. -/
theorem vieta_of_X_pow_four_add (hf : X ^ 4 + C b * X ^ 2 + C c * X + C d = ∏ j, (X - C (α j))) :
    α 0 + α 1 + α 2 + α 3 = 0 ∧
      b = α 0 * α 1 + α 0 * α 2 + α 0 * α 3 + α 1 * α 2 + α 1 * α 3 + α 2 * α 3 ∧
      c = -(α 0 * α 1 * α 2 + α 0 * α 1 * α 3 + α 0 * α 2 * α 3 + α 1 * α 2 * α 3) ∧
      d = α 0 * α 1 * α 2 * α 3 := by
  have h : (∏ j, (X - C (α j)) : R[X]) =
      X ^ 4 - C (α 0 + α 1 + α 2 + α 3) * X ^ 3 +
        C (α 0 * α 1 + α 0 * α 2 + α 0 * α 3 + α 1 * α 2 + α 1 * α 3 + α 2 * α 3) * X ^ 2 -
        C (α 0 * α 1 * α 2 + α 0 * α 1 * α 3 + α 0 * α 2 * α 3 + α 1 * α 2 * α 3) * X +
        C (α 0 * α 1 * α 2 * α 3) := by
    simp only [Fin.prod_univ_four, map_add, map_mul]
    ring
  rw [h] at hf
  have h3 := congrArg (coeff · 3) hf
  have h2 := congrArg (coeff · 2) hf
  have h1 := congrArg (coeff · 1) hf
  have h0 := congrArg (coeff · 0) hf
  simp only [coeff_add, coeff_sub, coeff_C_mul_X_pow, coeff_C_mul_X, coeff_X_pow, coeff_C]
    at h3 h2 h1 h0
  norm_num at h3 h2 h1 h0
  refine ⟨?_, h2, ?_, h0⟩
  · linear_combination h3
  · linear_combination h1

/-- **Ferrari's cubic** (Escofier, §10.8, pp. 186–188): for the roots `αⱼ` of
`X⁴ + bX² + cX + d`, the squares `(αᵢ + αⱼ)²`, `j ≠ i`, are the roots of
`X³ + 2bX² + (b² - 4d)X - c²`. The cubic term of a quartic is removed by Tau Ceti's
`TauCeti.quartic_comp_X_sub_C` (`TauCeti/FieldTheory/GaloisGroups/Depression.lean`), and Ferrari's
cubic is Tau Ceti's `TauCeti.resolventCubic` shifted by `X ↦ X + b`, whose roots
`TauCeti.quarticD4Spec_specialize_depressed` gives
(`TauCeti/FieldTheory/GaloisGroups/Resolvent/Quartic/Basic.lean`). -/
theorem ferrari_prod_X_sub_C_sq
    (hf : X ^ 4 + C b * X ^ 2 + C c * X + C d = ∏ j, (X - C (α j))) (i : Fin 4) :
    ∏ j ∈ Finset.univ.erase i, (X - C ((α i + α j) ^ 2)) =
      X ^ 3 + C (2 * b) * X ^ 2 + C (b ^ 2 - 4 * d) * X - C (c ^ 2) := by
  sorry

/-- **Ferrari: the product of the square roots.** `∏_{j ≠ i} (αᵢ + αⱼ) = -c`, from Vieta's
formulas. -/
theorem ferrari_prod (hf : X ^ 4 + C b * X ^ 2 + C c * X + C d = ∏ j, (X - C (α j)))
    (i : Fin 4) :
    ∏ j ∈ Finset.univ.erase i, (α i + α j) = -c := by
  obtain ⟨h0, -, h3, -⟩ := vieta_of_X_pow_four_add hf
  have e0 : (Finset.univ : Finset (Fin 4)).erase 0 = {1, 2, 3} := by decide
  have e1 : (Finset.univ : Finset (Fin 4)).erase 1 = {0, 2, 3} := by decide
  have e2 : (Finset.univ : Finset (Fin 4)).erase 2 = {0, 1, 3} := by decide
  have e3 : (Finset.univ : Finset (Fin 4)).erase 3 = {0, 1, 2} := by decide
  fin_cases i
  · simp only [Fin.zero_eta, e0]
    rw [Finset.prod_insert (by decide), Finset.prod_pair (by decide)]
    linear_combination (α 0) ^ 2 * h0 + h3
  · simp only [Fin.mk_one, e1]
    rw [Finset.prod_insert (by decide), Finset.prod_pair (by decide)]
    linear_combination (α 1) ^ 2 * h0 + h3
  · simp only [Fin.reduceFinMk, e2]
    rw [Finset.prod_insert (by decide), Finset.prod_pair (by decide)]
    linear_combination (α 2) ^ 2 * h0 + h3
  · simp only [Fin.reduceFinMk, e3]
    rw [Finset.prod_insert (by decide), Finset.prod_pair (by decide)]
    linear_combination (α 3) ^ 2 * h0 + h3

/-- **Ferrari: the root from the square roots.** `∑_{j ≠ i} (αᵢ + αⱼ) = 2αᵢ`, from Vieta's
formulas. -/
theorem ferrari_sum (hf : X ^ 4 + C b * X ^ 2 + C c * X + C d = ∏ j, (X - C (α j)))
    (i : Fin 4) :
    ∑ j ∈ Finset.univ.erase i, (α i + α j) = 2 * α i := by
  obtain ⟨h0, -⟩ := vieta_of_X_pow_four_add hf
  rw [Finset.sum_erase_eq_sub (Finset.mem_univ i), Fin.sum_univ_four]
  linear_combination h0

/-- **Ferrari's factorization** (Stewart, §1.4, (1.11)–(1.12), pp. 28–29): if `2 ≠ 0`,
`w² = 2u`, `w ≠ 0` and `8u³ + 8pu² + (2p² - 8r)u - q² = 0`, then `X⁴ + pX² + qX + r` is the
product of `X² - wX + (p/2 + u + q/(2w))` and `X² + wX + (p/2 + u - q/(2w))`. The coefficient
`2p² - 8r` is the one Stewart's derivation gives; the printed (1.12) has `2p - 8r`. -/
theorem ferrari_factorization (h2 : (2 : K) ≠ 0) {p q r u w : K} (hw : w ^ 2 = 2 * u)
    (hw0 : w ≠ 0) (hu : 8 * u ^ 3 + 8 * p * u ^ 2 + (2 * p ^ 2 - 8 * r) * u - q ^ 2 = 0) :
    X ^ 4 + C p * X ^ 2 + C q * X + C r =
      (X ^ 2 - C w * X + C (p / 2 + u + q / (2 * w))) *
        (X ^ 2 + C w * X + C (p / 2 + u - q / (2 * w))) := by
  sorry

end CubicQuartic

/-! ## Layer 5: the general polynomial and the theorem of Abel and Ruffini -/

section RationalFunctions

variable (F : Type*) [Field F] (n : ℕ)

/-- The action of `Sₙ` on `F(t₁, …, tₙ)` by permuting the variables. On polynomials, the
stabilizer of a polynomial under this renaming is Tau Ceti's `MvPolynomial.renameStabilizer`
(`TauCeti/FieldTheory/GaloisGroups/Resolvent/Symmetric.lean`). -/
def MvPolynomial.permAlgEquivHom : Equiv.Perm (Fin n) →*
    (FractionRing (MvPolynomial (Fin n) F) ≃ₐ[F]
      FractionRing (MvPolynomial (Fin n) F)) :=
  (IsFractionRing.fieldEquivOfAlgEquivHom F (FractionRing (MvPolynomial (Fin n) F))).comp
    { toFun := fun σ ↦ MvPolynomial.renameEquiv F σ
      map_one' := MvPolynomial.renameEquiv_refl F
      map_mul' := fun σ τ ↦ by
        rw [Equiv.Perm.mul_def, ← MvPolynomial.renameEquiv_trans]
        rfl }

/-- The subfield `F(s₁, …, sₙ)` of `F(t₁, …, tₙ)` generated by the elementary symmetric
polynomials. -/
def MvPolynomial.symmetricSubfield :
    IntermediateField F (FractionRing (MvPolynomial (Fin n) F)) :=
  adjoin F (Set.range fun i : Fin n ↦
    algebraMap (MvPolynomial (Fin n) F) _
      (MvPolynomial.esymm (Fin n) F ((i : ℕ) + 1)))

/-- The action of `Sₙ` on `F(t₁, …, tₙ)` is faithful. -/
theorem MvPolynomial.permAlgEquivHom_injective : Function.Injective (permAlgEquivHom F n) := by
  sorry

/-- **The fixed field of `Sₙ` is `F(s₁, …, sₙ)`** (Lang, Chapter VI, §2, Example 4, p. 272;
Escofier, §12.5.4, p. 211). -/
theorem MvPolynomial.fixedField_range_permAlgEquivHom :
    fixedField (permAlgEquivHom F n).range = symmetricSubfield F n := by
  sorry

/-- **`F(t₁, …, tₙ)/F(s₁, …, sₙ)` is Galois of degree `n!`** (Stewart, Theorem 18.15, p. 210). -/
theorem MvPolynomial.isGalois_symmetricSubfield :
    IsGalois (symmetricSubfield F n) (FractionRing (MvPolynomial (Fin n) F)) ∧
      Module.finrank (symmetricSubfield F n) (FractionRing (MvPolynomial (Fin n) F)) =
        n.factorial := by
  sorry

end RationalFunctions

variable (F : Type*) [Field F] (n : ℕ)

/-- The **general polynomial** `Xⁿ + a₁Xⁿ⁻¹ + ⋯ + aₙ` over `F(a₁, …, aₙ)`: Mathlib's free monic
polynomial `Polynomial.freeMonic F n`, read over the field of fractions. The coefficient of `Xᵏ`
is the variable `k : Fin n`, so that `aⱼ` is the variable `n - j`. -/
def genericPolynomial : (FractionRing (MvPolynomial (Fin n) F))[X] :=
  (Polynomial.freeMonic F n).map
    (algebraMap (MvPolynomial (Fin n) F) (FractionRing (MvPolynomial (Fin n) F)))

/-- **The general polynomial is irreducible** for `n ≥ 1`, over every field (Lang, Chapter VI,
§2, Example 4, p. 272, where it follows from the Galois group). The route here is direct:
setting the variables `k ≥ 1` to `0` gives `Xⁿ + t₀`, which is Eisenstein at `t₀`.

That the general polynomial has Galois group `Sₙ` is not stated here. For `n ≥ 2` and
`(n, char F) ≠ (2, 2)` it is the first level of Odoni's theorem, ArithmeticDynamics 5.59. For
`n ≤ 1` there is at most one root. For `n = 2` the polynomial is irreducible and separable, so the
group is transitive on the two roots, by Tau Ceti's `TauCeti.isPretransitive_iff_irreducible`
(`TauCeti/FieldTheory/GaloisGroups/Orbits.lean`). -/
theorem irreducible_genericPolynomial (hn : 1 ≤ n) : Irreducible (genericPolynomial F n) := by
  sorry

/-- **The theorem of Abel and Ruffini** (Stewart, Theorem 18.16, p. 211; Escofier, §12.5.4,
p. 211): for `n ≥ 5` no root of the general polynomial in an algebraic closure of
`F(a₁, …, aₙ)` is expressible by radicals, over every field. The route takes the Galois group `Sₙ`
from ArithmeticDynamics 5.59 and the irreducibility from `irreducible_genericPolynomial`. For
`n ≤ 4` the Galois group is solvable, by Tau Ceti's `TauCeti.isSolvable_gal_of_natDegree_le_four`
(`TauCeti/FieldTheory/GaloisGroups/Degree.lean`). -/
theorem notMem_solvableByRad_of_mem_rootSet_genericPolynomial (hn : 5 ≤ n)
    {x : AlgebraicClosure (FractionRing (MvPolynomial (Fin n) F))}
    (hx : x ∈ (genericPolynomial F n).rootSet
      (AlgebraicClosure (FractionRing (MvPolynomial (Fin n) F)))) :
    x ∉ solvableByRad (FractionRing (MvPolynomial (Fin n) F))
      (AlgebraicClosure (FractionRing (MvPolynomial (Fin n) F))) := by
  sorry

/-- **A family of quintics with Galois group `S₅`** (Stewart, Lemma 15.9, p. 176, and
Theorem 15.10, p. 177; Lang, Chapter VI, §2, Example 6, p. 273): if a prime `p` divides the
natural numbers `a` and `b`, `p²` does not divide `b`, and `b < a`, then `X⁵ - aX + b` over `ℚ`
has Galois group `S₅`. -/
theorem hasFullSymmetricGaloisGroup_X_pow_five_sub_C_mul_X_add_C {a b p : ℕ} (hp : p.Prime)
    (hpa : p ∣ a) (hpb : p ∣ b) (hp2b : ¬p ^ 2 ∣ b) (hab : b < a) :
    (X ^ 5 - C (a : ℚ) * X + C (b : ℚ)).HasFullSymmetricGaloisGroup := by
  sorry

-- Route tools of Layer 5: the fundamental theorem of symmetric polynomials and the criterion for
-- algebraic independence (5.1), Artin's theorem, the three steps of the irreducibility of the
-- general polynomial (Gauss's lemma, reduction along a ring homomorphism, Eisenstein), the
-- separability of an irreducible polynomial, Tau Ceti's criterion for Galois group `Sₙ` and the
-- isomorphism with the permutations of the roots, Mathlib's direction of Galois's theorem with
-- the non-solvability of `Sₙ`, and the criterion for prime degree.
#check @MvPolynomial.esymmAlgHom_injective
#check @algebraicIndependent_iff_injective_aeval
#check @FixedPoints.finrank_eq_card
#check @Polynomial.Monic.irreducible_iff_irreducible_map_fraction_map
#check @Polynomial.Monic.irreducible_of_irreducible_map
#check @Polynomial.irreducible_of_eisenstein_criterion
#check @Polynomial.separable_iff_derivative_ne_zero
#check @Polynomial.hasFullSymmetricGaloisGroup_iff_natCard_gal_eq_factorial_natDegree
#check @Polynomial.HasFullSymmetricGaloisGroup.nonempty_mulEquiv
#check @isSolvable_gal_of_irreducible
#check @Equiv.Perm.not_isSolvable
#check @Polynomial.Gal.galActionHom_bijective_of_prime_degree'

/-! ## Layer 6: constructible numbers and the theorem of Gauss and Wantzel -/

/-- **Points constructible with ruler and compass** from `0` and `1` (Stewart, Definitions 7.2
and 7.4, pp. 91–92; Escofier, §5.1, p. 79): a new point is an intersection of two distinct lines
through constructed points, of such a line with a circle centred at a constructed point whose
radius is the distance of two distinct constructed points, or of two distinct such circles. -/
inductive IsRulerCompassConstructible : ℂ → Prop
  | zero : IsRulerCompassConstructible 0
  | one : IsRulerCompassConstructible 1
  | lineLine {a b c d z : ℂ} :
      IsRulerCompassConstructible a → IsRulerCompassConstructible b →
      IsRulerCompassConstructible c → IsRulerCompassConstructible d → a ≠ b → c ≠ d →
      line[ℝ, a, b] ≠ line[ℝ, c, d] → z ∈ line[ℝ, a, b] → z ∈ line[ℝ, c, d] →
      IsRulerCompassConstructible z
  | lineCircle {a b c d e z : ℂ} :
      IsRulerCompassConstructible a → IsRulerCompassConstructible b →
      IsRulerCompassConstructible c → IsRulerCompassConstructible d →
      IsRulerCompassConstructible e → a ≠ b → d ≠ e → z ∈ line[ℝ, a, b] →
      z ∈ Metric.sphere c (dist d e) → IsRulerCompassConstructible z
  | circleCircle {c d e c' d' e' z : ℂ} :
      IsRulerCompassConstructible c → IsRulerCompassConstructible d →
      IsRulerCompassConstructible e → IsRulerCompassConstructible c' →
      IsRulerCompassConstructible d' → IsRulerCompassConstructible e' → d ≠ e → d' ≠ e' →
      (c, dist d e) ≠ (c', dist d' e') → z ∈ Metric.sphere c (dist d e) →
      z ∈ Metric.sphere c' (dist d' e') → IsRulerCompassConstructible z

/-- The field of **constructible numbers**, the smallest subfield of `ℂ` that contains a square
root of each of its elements (Stewart's Pythagorean closure of `ℚ`, Definition 7.6, p. 92). -/
def constructibleField : Subfield ℂ :=
  sInf {K : Subfield ℂ | ∀ z : ℂ, z ^ 2 ∈ K → z ∈ K}

/-- `constructibleField` contains the square roots of its elements. -/
theorem mem_constructibleField_of_sq_mem {z : ℂ} (hz : z ^ 2 ∈ constructibleField) :
    z ∈ constructibleField :=
  Subfield.mem_sInf.2 fun K hK ↦ hK z (Subfield.mem_sInf.1 hz K hK)

/-- `constructibleField` lies in every subfield closed under square roots. -/
theorem constructibleField_le {K : Subfield ℂ} (hK : ∀ z : ℂ, z ^ 2 ∈ K → z ∈ K) :
    constructibleField ≤ K :=
  sInf_le hK

/-- **Ruler-and-compass constructibility is membership in `constructibleField`** (Stewart,
Theorem 7.7, p. 93; Escofier, §5.5, p. 83, and §5.7, p. 85). -/
theorem isRulerCompassConstructible_iff {z : ℂ} :
    IsRulerCompassConstructible z ↔ z ∈ constructibleField := by
  sorry

/-- **Constructible numbers are the elements of towers of quadratic extensions** (Stewart,
Theorem 7.11, p. 97): `z ∈ constructibleField` exactly when there are `β₀, …, β_{r-1}` with
`βᵢ² ∈ ℚ(β₀, …, β_{i-1})` and `z ∈ ℚ(β₀, …, β_{r-1})`. The towers are iterated; Tau Ceti's
`TauCeti.Multiquadratic.sqrtTower` (`TauCeti/NumberTheory/Multiquadratic/SquareClass/Basic.lean`)
is the field generated by square roots of elements of the base field. -/
theorem mem_constructibleField_iff_exists_tower {z : ℂ} :
    z ∈ constructibleField ↔ ∃ (r : ℕ) (β : Fin r → ℂ),
      (∀ i, β i ^ 2 ∈ adjoin ℚ (β '' {j | j < i})) ∧ z ∈ adjoin ℚ (Set.range β) := by
  sorry

/-- **Constructible numbers have degree a power of `2`** (Stewart, Theorem 7.12, p. 98;
Escofier, §5.5, p. 83). -/
theorem exists_natDegree_minpoly_eq_two_pow {z : ℂ} (hz : z ∈ constructibleField) :
    IsIntegral ℚ z ∧ ∃ k : ℕ, (minpoly ℚ z).natDegree = 2 ^ k := by
  sorry

/-- **A Galois extension of degree `2ᵏ` consists of constructible numbers** (Stewart,
Proposition 20.4, p. 231, stated for normal extensions, which are the Galois extensions in
characteristic `0`). Each quadratic step of the tower is generated by a square root, by Tau Ceti's
`TauCeti.IntermediateField.exists_sq_mem_range_adjoin_simple_eq_of_finrank_eq_two`
(`TauCeti/FieldTheory/IntermediateField/Quadratic.lean`). -/
theorem le_constructibleField_of_finrank_eq_two_pow (L : IntermediateField ℚ ℂ)
    [FiniteDimensional ℚ L] [IsGalois ℚ L] {k : ℕ} (hk : Module.finrank ℚ L = 2 ^ k) :
    L.toSubfield ≤ constructibleField := by
  sorry

/-- **Gauss–Wantzel, algebraic form**: for `n ≠ 0`, `e^{2πi/n}` is constructible exactly when
`φ(n)` is a power of `2`. Stewart, Theorem 20.13, p. 234, states the Fermat-prime form; the route
differs from Stewart's proof by passing through the totient. -/
theorem exp_mem_constructibleField_iff_totient {n : ℕ} (hn : n ≠ 0) :
    Complex.exp (2 * Real.pi * Complex.I / n) ∈ constructibleField ↔
      ∃ k : ℕ, n.totient = 2 ^ k := by
  sorry

/-- **Integers with totient a power of `2`**: `φ(n)` is a power of `2` exactly when
`n = 2ᵏ p₁ ⋯ p_r` for distinct Fermat primes `pᵢ = 2^{2^m} + 1`, `m ≥ 0`. This is the number
theory behind Stewart, Theorem 20.13, p. 234, in totient form; Stewart's proof argues prime by
prime without the totient. -/
theorem Nat.totient_eq_two_pow_iff (n : ℕ) :
    (∃ k : ℕ, n.totient = 2 ^ k) ↔
      ∃ (k : ℕ) (s : Finset ℕ), (∀ p ∈ s, p.Prime ∧ ∃ m : ℕ, p = Nat.fermatNumber m) ∧
        n = 2 ^ k * ∏ p ∈ s, p := by
  sorry

/-- **The theorem of Gauss and Wantzel** (Stewart, Theorem 20.13, p. 234, with the exponent
`m = 0` allowed): for `n ≠ 0`, the vertex `e^{2πi/n}` of the regular `n`-gon is constructible with
ruler and compass exactly when `n = 2ᵏ p₁ ⋯ p_r` for distinct Fermat primes `pᵢ`. Proved here
from the three admitted statements it composes. -/
theorem isRulerCompassConstructible_exp_iff {n : ℕ} (hn : n ≠ 0) :
    IsRulerCompassConstructible (Complex.exp (2 * Real.pi * Complex.I / n)) ↔
      ∃ (k : ℕ) (s : Finset ℕ), (∀ p ∈ s, p.Prime ∧ ∃ m : ℕ, p = Nat.fermatNumber m) ∧
        n = 2 ^ k * ∏ p ∈ s, p := by
  rw [isRulerCompassConstructible_iff, exp_mem_constructibleField_iff_totient hn,
    Nat.totient_eq_two_pow_iff]

-- Route tools of Layer 6: subgroups of every order in a `2`-group, the degree and the
-- irreducibility of cyclotomic fields over `ℚ`, and primes of the form `2ʲ + 1`.
#check @Sylow.exists_subgroup_card_pow_succ
#check @IsCyclotomicExtension.finrank
#check @Polynomial.cyclotomic.irreducible_rat
#check @Nat.pow_of_pow_add_prime

/-! ## Layer 7: densities of factorization patterns -/

open Filter Topology IsDedekindDomain
open scoped NumberField

/-- **Natural density over `ℚ` as a proportion of rational primes.** If the primes of `𝓞 ℚ` whose
norm satisfies `P` have natural density `δ`, the proportion of the primes `p ≤ N` with `P p`
tends to `δ`; `P` is satisfied only by primes. The density is defined through Tau Ceti's count
`TauCeti.primeCount` (`TauCeti/NumberTheory/ArithmeticDirichletSeries/Counting.lean`). -/
theorem tendsto_card_filter_div_of_hasNaturalDensity (P : ℕ → Prop) [DecidablePred P]
    (hP : ∀ p, P p → p.Prime) {δ : ℝ}
    (h : NumberField.Set.HasNaturalDensity
      {𝔭 : HeightOneSpectrum (𝓞 ℚ) | P (Ideal.absNorm 𝔭.asIdeal)} δ) :
    Tendsto (fun N : ℕ ↦ (((Finset.range (N + 1)).filter P).card : ℝ) /
      ((Finset.range (N + 1)).filter Nat.Prime).card) atTop (𝓝 δ) := by
  sorry

/-- **Class functions summed over conjugacy classes.** Summing the sizes of the classes on which a
class function takes the value `b` counts the elements where it takes the value `b`. -/
theorem sum_natCard_carrier_filter {G β : Type*} [Group G] [Finite G] [Fintype (ConjClasses G)]
    (φ : G → β) (hφ : ∀ g h, IsConj g h → φ g = φ h) (b : β)
    [DecidablePred fun C : ConjClasses G ↦ φ C.out = b] :
    ∑ C ∈ Finset.univ.filter (fun C : ConjClasses G ↦ φ C.out = b), Nat.card C.carrier =
      Nat.card {g : G // φ g = b} := by
  sorry

attribute [local instance] Polynomial.Gal.splits_ℚ_ℂ

open scoped Classical in
/-- **The Frobenius density theorem for factorization patterns** (Pohst–Zassenhaus, p. 130;
Prasolov, p. 218, for irreducible `f` and without the density value): if `f ∈ ℤ[X]` is monic and
separable over `ℚ`, then for every multiset `λ` the proportion of the primes `p ≤ N` for which
`f mod p` is separable with factor degrees `λ` tends to the proportion of elements of `Gal(f/ℚ)`
of full cycle type `λ` on the complex roots of `f`. The route takes Chebotarev's theorem from
`TauCeti/NumberTheory/Chebotarev/` (`NumberField.Chebotarev.hasNaturalDensity_frobeniusPrimeSet`
for the sets `NumberField.Chebotarev.frobeniusPrimeSet`, with
`NumberField.Chebotarev.pairwise_disjoint_frobeniusPrimeSet`,
`NumberField.Chebotarev.mem_frobeniusPrimeSet_iff_artinSymbol_eq` and
`NumberField.Chebotarev.ramifiedPrimes`) and Dedekind's theorem from
`TauCeti/NumberTheory/NumberField/Frobenius/CycleType.lean`
(`TauCeti.NumberField.fullCycleType_galActionHom_restrict_eq_factorDegrees`, the form for an
arithmetic Frobenius of `TauCeti.NumberField.exists_gal_fullCycleType_eq_factorizationType`). -/
theorem tendsto_card_primes_factorDegrees {f : ℤ[X]} (hf : f.Monic)
    (hsep : (f.map (Int.castRingHom ℚ)).Separable) (lam : Multiset ℕ) :
    Tendsto (fun N : ℕ ↦
        (((Finset.range (N + 1)).filter fun p ↦ ∃ hp : p.Prime,
            haveI := Fact.mk hp
            (f.map (Int.castRingHom (ZMod p))).Separable ∧ f.factorDegrees p = lam).card : ℝ) /
          ((Finset.range (N + 1)).filter Nat.Prime).card)
      atTop
      (𝓝 ((Nat.card {g : (f.map (Int.castRingHom ℚ)).Gal //
          (Gal.galActionHom _ ℂ g).fullCycleType =
            lam} : ℝ) /
        Nat.card (f.map (Int.castRingHom ℚ)).Gal)) := by
  sorry

-- Route tools of Layer 7: the primes of `𝓞 ℚ`, finite unions and finite changes of sets with a
-- natural density, and the conjugation invariance of the full cycle type.
#check @Rat.HeightOneSpectrum.primesEquiv
#check @NumberField.Set.hasNaturalDensity_biUnion_finset
#check @NumberField.Set.HasNaturalDensity.of_finite_symmDiff
#check @Equiv.Perm.fullCycleType_eq_of_isConj

end TauCetiRoadmap.SolvingPolynomialEquationsByRadicals
