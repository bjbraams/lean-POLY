/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import Mathlib.Algebra.MvPolynomial.Degrees
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.RingTheory.Localization.FractionRing
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
import Mathlib.LinearAlgebra.Matrix.Rank
import POLY.Groebner.GenericCoordinates
import POLY.Groebner.MonicDivision
import POLY.Groebner.MonicStep

/-!
# Degree bounds for linear systems over polynomial rings

Let `A` be an `m × k` matrix over `K[x₁, …, x_N]` with entries of total degree at most `d`, and
let `b` have entries of total degree at most `D`. If `A y = b` is solvable, then it has a solution
with entries of total degree at most `D + hermannBound N m d`, where `hermannBound N m d` depends
on `N`, `m` and `d` alone, not on `k`, the coefficients, or the field (G. Hermann, 1926;
A. Seidenberg, *Constructions in algebra*, 1974).

The proof is by induction on `N`. One first passes to a maximal set of rows that are linearly
independent over the field of fractions and to a nonzero maximal minor `Δ` on them; the remaining
equations follow from these. Over an infinite field a linear change of coordinates makes `Δ`
monic in `x₀` with respect to total degree, and the reduction step
`POLY.MvPolynomial.exists_solution_of_coeff_single_det_ne_zero` turns the system into one over
`K[x₁, …, x_N]` whose size is bounded in terms of `m` and `d`. A finite field is handled by
solving over its algebraic closure `L` and applying an `F`-linear retraction `L → F` to the
coefficients of the solution.

## Main results

* `POLY.Matrix.exists_submatrix_det_ne_zero`: a nonzero maximal minor on rows that imply all the
  equations of a solvable system.
* `POLY.MvPolynomial.exists_mulVec_eq_totalDegree_le`: Hermann's degree bound for linear
  systems.
-/

public section

namespace POLY

open _root_.MvPolynomial Finsupp Matrix Module

namespace Matrix

/-- Equations implied over the fraction field: if every row of `A` lies in the span of the rows
indexed by `a` over the field of fractions, and `A y = b` is solvable, then every solution of the
equations in the rows `a` solves the whole system. -/
theorem mulVec_eq_of_mem_span_rows {R : Type*} [CommRing R] [IsDomain R] {ι κ κ₁ : Type*}
    [Fintype κ] [Fintype κ₁] {A : Matrix ι κ R} {b : ι → R} (hb : ∃ y, A *ᵥ y = b) {a : κ₁ → ι}
    (hspan : ∀ i, A.map (algebraMap R (FractionRing R)) i ∈ Submodule.span (FractionRing R)
      (Set.range fun k ↦ A.map (algebraMap R (FractionRing R)) (a k)))
    {y : κ → R} (hy : ∀ k, (A *ᵥ y) (a k) = b (a k)) : A *ᵥ y = b := by
  set f := algebraMap R (FractionRing R)
  obtain ⟨y0, hy0⟩ := hb
  funext i
  apply IsFractionRing.injective R (FractionRing R)
  obtain ⟨μ, hμ⟩ := (Submodule.mem_span_range_iff_exists_fun _).mp (hspan i)
  have hμ' : ∀ j, f (A i j) = ∑ k, μ k * f (A (a k) j) := fun j ↦ by
    have := congrFun hμ j
    simpa [f, Finset.sum_apply] using this.symm
  have key : ∀ z : κ → R, f ((A *ᵥ z) i) = ∑ k, μ k * f ((A *ᵥ z) (a k)) := fun z ↦ by
    simp only [Matrix.mulVec, dotProduct, map_sum, map_mul, hμ', Finset.sum_mul,
      Finset.mul_sum, mul_assoc]
    exact Finset.sum_comm
  rw [key y, ← hy0, key y0]
  simp only [hy, hy0]

/-- **Maximal minors of a solvable system.** For a solvable system `A y = b` over a domain there
are rows `ρ` and columns `c`, equally many, such that the minor of `A` on them is nonzero and
every solution of the equations in the rows `ρ` solves the whole system. -/
theorem exists_submatrix_det_ne_zero {R : Type*} [CommRing R] [IsDomain R] {ι κ : Type*}
    [Fintype ι] [Fintype κ] (A : Matrix ι κ R) (b : ι → R) (hb : ∃ y, A *ᵥ y = b) :
    ∃ (r : ℕ) (ρ : Fin r → ι) (c : Fin r → κ), r ≤ Fintype.card ι ∧
      (A.submatrix ρ c).det ≠ 0 ∧ ∀ y, (∀ t, (A *ᵥ y) (ρ t) = b (ρ t)) → A *ᵥ y = b := by
  classical
  set L := FractionRing R
  set f := algebraMap R L
  set AL := A.map f
  obtain ⟨κ₁, a, ha, hspan, hli⟩ := exists_linearIndependent' L (fun i ↦ AL i)
  have : Finite κ₁ := Finite.of_injective a ha
  have : Fintype κ₁ := Fintype.ofFinite κ₁
  set r := Fintype.card κ₁
  set e₁ := (Fintype.equivFin κ₁).symm
  set ρ : Fin r → ι := a ∘ e₁
  set B : Matrix (Fin r) κ L := AL.submatrix ρ id
  have hBli : LinearIndependent L B.row := hli.comp e₁ e₁.injective
  have hBrank : B.rank = r := by
    rw [Matrix.rank_eq_finrank_span_row, finrank_span_eq_card hBli, Fintype.card_fin]
  have hBtop : Submodule.span L (Set.range B.col) = ⊤ := by
    apply Submodule.eq_top_of_finrank_eq
    rw [← Matrix.rank_eq_finrank_span_cols, hBrank, finrank_fin_fun]
  obtain ⟨κ₂, a₂, ha₂, hspan₂, hli₂⟩ := exists_linearIndependent' L B.col
  have : Finite κ₂ := Finite.of_injective a₂ ha₂
  have : Fintype κ₂ := Fintype.ofFinite κ₂
  have hcard : Fintype.card κ₂ = r := by
    rw [← finrank_span_eq_card hli₂, hspan₂, hBtop, finrank_top, finrank_fin_fun]
  set e₂ : Fin r ≃ κ₂ := (Fintype.equivFinOfCardEq hcard).symm
  set c : Fin r → κ := a₂ ∘ e₂
  refine ⟨r, ρ, c, by simpa using Fintype.card_le_of_injective ρ (ha.comp e₁.injective), ?_, ?_⟩
  · have hM : LinearIndependent L (B.submatrix id c).col := hli₂.comp e₂ e₂.injective
    rw [Matrix.linearIndependent_col_iff_isUnit, Matrix.isUnit_iff_isUnit_det] at hM
    have hdet : (B.submatrix id c).det = f (A.submatrix ρ c).det := by rw [RingHom.map_det]; rfl
    intro h0
    rw [hdet, h0, map_zero] at hM
    exact not_isUnit_zero hM
  · refine fun y hy ↦ mulVec_eq_of_mem_span_rows hb (a := a) (fun i ↦ ?_) fun k ↦ ?_
    · exact hspan ▸ Submodule.subset_span ⟨i, rfl⟩
    · simpa [ρ] using hy (e₁.symm k)

end Matrix

namespace MvPolynomial

/-- The degree bound in Hermann's theorem for systems of at most `m` equations in `N` variables
with entries of total degree at most `d`. -/
def hermannBound : ℕ → ℕ → ℕ → ℕ
  | 0, _, _ => 0
  | N + 1, m, d => hermannBound N (m * (m * d)) (d + m * d) + (m + 1) * d

/-- `hermannBound` in no variables. -/
theorem hermannBound_zero (m d : ℕ) : hermannBound 0 m d = 0 := by
  rw [hermannBound]

/-- The recursion for `hermannBound`. -/
theorem hermannBound_succ (N m d : ℕ) :
    hermannBound (N + 1) m d = hermannBound N (m * (m * d)) (d + m * d) + (m + 1) * d := by
  rw [hermannBound]

/-- A polynomial in no variables has total degree zero. -/
theorem totalDegree_eq_zero_of_isEmpty {R σ : Type*} [CommSemiring R] [IsEmpty σ]
    (p : MvPolynomial σ R) : p.totalDegree = 0 := by
  rw [eq_C_of_isEmpty p, totalDegree_C]

variable {K : Type*} [Field K]

/-- **Hermann's degree bound over an infinite field.** -/
theorem exists_mulVec_eq_totalDegree_le_of_infinite [Infinite K] (N : ℕ) {ι : Type} {κ : Type*}
    [Fintype ι] [Fintype κ] (A : Matrix ι κ (MvPolynomial (Fin N) K))
    (b : ι → MvPolynomial (Fin N) K) {m d D : ℕ} (hm : Fintype.card ι ≤ m)
    (hA : ∀ i j, (A i j).totalDegree ≤ d) (hb : ∀ i, (b i).totalDegree ≤ D)
    (hsolv : ∃ y, A *ᵥ y = b) :
    ∃ y, A *ᵥ y = b ∧ ∀ j, (y j).totalDegree ≤ D + hermannBound N m d := by
  classical
  induction N generalizing ι κ m d D with
  | zero =>
    obtain ⟨y, hy⟩ := hsolv
    exact ⟨y, hy, fun j ↦ by rw [totalDegree_eq_zero_of_isEmpty]; exact Nat.zero_le _⟩
  | succ N ih =>
    obtain ⟨r, ρ, c, hr, hdet, hred⟩ := Matrix.exists_submatrix_det_ne_zero A b hsolv
    obtain ⟨β, hβ, hcoeff⟩ := exists_coeff_single_shear_ne_zero hdet
    set φ := shear β
    set ψ := shear (-(1 + β 0)⁻¹ • β)
    have hψφ : ∀ p, ψ (φ p) = p := shear_shear_inv hβ
    have hdet₂ : ((A.submatrix ρ id).map φ |>.submatrix id c).det =
        φ (A.submatrix ρ c).det := by
      rw [AlgHom.map_det]; rfl
    have he : (φ (A.submatrix ρ c).det).totalDegree ≤ m * d := by
      grw [totalDegree_shear_le, totalDegree_det_le (A.submatrix ρ c) (d := d) fun i j ↦ hA _ _,
        Fintype.card_fin, hr, hm]
    obtain ⟨y, hy, hydeg⟩ := exists_solution_of_coeff_single_det_ne_zero
      ((A.submatrix ρ id).map φ) c (by rw [hdet₂]; exact hcoeff) (fun i ↦ φ (b (ρ i)))
      (d := d) (D := D) (B := hermannBound N (m * (m * d)) (d + m * d))
      (fun i j ↦ (totalDegree_shear_le _ _).trans (hA _ _))
      (fun i ↦ (totalDegree_shear_le _ _).trans (hb _))
      (hsolv.elim fun y hy ↦ ⟨fun j ↦ φ (y j), funext fun i ↦ by
        rw [← congrFun hy (ρ i)]; exact (RingHom.map_mulVec φ.toRingHom A y (ρ i)).symm⟩)
      (fun A' b' hA' hb' hs ↦ by
        have he' : (((A.submatrix ρ id).map φ).submatrix id c).det.totalDegree ≤ m * d := by
          rw [hdet₂]; exact he
        refine ih A' b' ?_ (fun i j ↦ (hA' i j).trans (by omega)) hb' hs
        rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]
        exact Nat.mul_le_mul (hr.trans hm) he')
    refine ⟨fun j ↦ ψ (y j), hred _ fun t ↦ ?_, fun j ↦ ?_⟩
    · have h1 := RingHom.map_mulVec ψ.toRingHom ((A.submatrix ρ id).map φ) y t
      have h2 : ((A.submatrix ρ id).map φ).map ψ.toRingHom = A.submatrix ρ id := by
        exact Matrix.ext fun i j ↦ hψφ _
      rw [h2] at h1
      have h3 := congrArg ψ (congrFun hy t)
      rw [hψφ] at h3
      exact h1.symm.trans h3
    · grw [totalDegree_shear_le, hydeg, hermannBound_succ, hr, hm]
      omega

/-- A closed upper bound for `hermannBound`, doubly exponential in the number of variables. -/
theorem hermannBound_le (N m d : ℕ) : hermannBound N m d ≤ (m + d + 2) ^ (4 ^ N) := by
  induction N generalizing m d with
  | zero => rw [hermannBound_zero]; exact Nat.zero_le _
  | succ N ih =>
    rw [hermannBound_succ]
    set x := m + d + 2
    have h1 : m * (m * d) + (d + m * d) + 2 ≤ x ^ 3 := by
      have : x ^ 3 = m * (m * d) + (d + m * d) + 2 + (m ^ 3 + d ^ 3 + 2 * m ^ 2 * d +
          3 * m * d ^ 2 + 6 * m ^ 2 + 6 * d ^ 2 + 11 * m * d + 12 * m + 11 * d + 6) := by ring
      omega
    have h2 : (m + 1) * d ≤ x ^ 2 := by
      have : x ^ 2 = (m + 1) * d + (m ^ 2 + d ^ 2 + m * d + 4 * m + 3 * d + 4) := by ring
      omega
    have hpos : 1 ≤ 4 ^ N := Nat.one_le_pow _ _ (by norm_num)
    have h3 : x ^ 2 ≤ x ^ (3 * 4 ^ N) := Nat.pow_le_pow_right (by omega) (by omega)
    calc hermannBound N (m * (m * d)) (d + m * d) + (m + 1) * d
        ≤ (x ^ 3) ^ (4 ^ N) + x ^ 2 := add_le_add ((ih _ _).trans (Nat.pow_le_pow_left h1 _)) h2
      _ ≤ x * x ^ (3 * 4 ^ N) := by
        rw [← pow_mul]
        nlinarith [show 2 ≤ x by omega]
      _ = x ^ (3 * 4 ^ N + 1) := by ring
      _ ≤ x ^ (4 ^ (N + 1)) := Nat.pow_le_pow_right (by omega) (by rw [pow_succ]; omega)

/-- The bound for a single equation: `hermannBound n 1 d ≤ (d + 2) ^ (8 ^ n)`. -/
theorem hermannBound_one_le (n d : ℕ) : hermannBound n 1 d ≤ (d + 2) ^ (8 ^ n) := by
  rcases n with _ | n
  · rw [hermannBound_zero]; exact Nat.zero_le _
  · refine (hermannBound_le _ _ _).trans ?_
    calc (1 + d + 2) ^ 4 ^ (n + 1) ≤ ((d + 2) ^ 2) ^ 4 ^ (n + 1) :=
          Nat.pow_le_pow_left (by nlinarith) _
      _ = (d + 2) ^ (2 * 4 ^ (n + 1)) := by rw [← pow_mul]
      _ ≤ (d + 2) ^ (8 ^ (n + 1)) := by
        refine Nat.pow_le_pow_right (by omega) ?_
        rw [show 8 = 2 * 4 by rfl, mul_pow]
        exact Nat.mul_le_mul_right _ (Nat.le_self_pow (by omega) 2)

section Descent

variable {F L σ : Type*} [Field F] [Field L] [Algebra F L]

/-- Mapping the coefficients does not raise total degree. -/
theorem totalDegree_map_le {R S : Type*} [CommSemiring R] [CommSemiring S] (f : R →+* S)
    (p : MvPolynomial σ R) : (map f p).totalDegree ≤ p.totalDegree :=
  Finset.sup_le fun _ hα ↦ le_totalDegree (support_map_subset f p hα)

/-- The polynomial obtained by applying an `F`-linear map `L → F` to the coefficients. -/
noncomputable def mapCoeffs (π : L →ₗ[F] F) (q : MvPolynomial σ L) : MvPolynomial σ F :=
  ∑ α ∈ q.support, monomial α (π (q.coeff α))

/-- The coefficients of `mapCoeffs π q` are the images under `π` of those of `q`. -/
theorem coeff_mapCoeffs (π : L →ₗ[F] F) (q : MvPolynomial σ L) (α : σ →₀ ℕ) :
    (mapCoeffs π q).coeff α = π (q.coeff α) := by
  classical
  rw [mapCoeffs, coeff_sum]
  simp only [coeff_monomial, Finset.sum_ite_eq', MvPolynomial.mem_support_iff]
  split_ifs with h
  · rfl
  · rw [not_not.mp h, map_zero]

/-- `mapCoeffs π` is additive. -/
theorem mapCoeffs_add (π : L →ₗ[F] F) (p q : MvPolynomial σ L) :
    mapCoeffs π (p + q) = mapCoeffs π p + mapCoeffs π q := by
  ext α; simp [coeff_mapCoeffs]

/-- `mapCoeffs π` commutes with finite sums. -/
theorem mapCoeffs_sum (π : L →ₗ[F] F) {ι : Type*} (s : Finset ι) (q : ι → MvPolynomial σ L) :
    mapCoeffs π (∑ i ∈ s, q i) = ∑ i ∈ s, mapCoeffs π (q i) := by
  ext α; simp [coeff_mapCoeffs]

/-- For a retraction `π` of `F → L`, mapping coefficients is `F[x]`-linear. -/
theorem mapCoeffs_map_mul {π : L →ₗ[F] F} (a : MvPolynomial σ F) (q : MvPolynomial σ L) :
    mapCoeffs π (map (algebraMap F L) a * q) = a * mapCoeffs π q := by
  classical
  ext α
  rw [coeff_mapCoeffs, coeff_mul, coeff_mul, map_sum]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  rw [coeff_map, ← Algebra.smul_def, map_smul, coeff_mapCoeffs, smul_eq_mul]

/-- A retraction `π` of `F → L` recovers polynomials over `F`. -/
theorem mapCoeffs_map {π : L →ₗ[F] F} (hπ : ∀ x, π (algebraMap F L x) = x)
    (a : MvPolynomial σ F) : mapCoeffs π (map (algebraMap F L) a) = a := by
  ext α; rw [coeff_mapCoeffs, coeff_map, hπ]

/-- Mapping the coefficients by `π` does not raise total degree. -/
theorem totalDegree_mapCoeffs_le (π : L →ₗ[F] F) (q : MvPolynomial σ L) :
    (mapCoeffs π q).totalDegree ≤ q.totalDegree := by
  refine Finset.sup_le fun α hα ↦ le_totalDegree ?_
  rw [MvPolynomial.mem_support_iff, coeff_mapCoeffs] at hα
  exact MvPolynomial.mem_support_iff.mpr fun h ↦ hα (by rw [h, map_zero])

end Descent

/-- **Hermann's degree bound for linear systems.** Over any field `F`, a solvable system `A y = b`
over `F[x₁, …, x_N]` with at most `m` equations, entries of total degree at most `d` and
right-hand side of total degree at most `D` has a solution of total degree at most
`D + hermannBound N m d`. -/
theorem exists_mulVec_eq_totalDegree_le {F : Type*} [Field F] (N : ℕ) {ι : Type} {κ : Type*}
    [Fintype ι] [Fintype κ] (A : Matrix ι κ (MvPolynomial (Fin N) F))
    (b : ι → MvPolynomial (Fin N) F) {m d D : ℕ} (hm : Fintype.card ι ≤ m)
    (hA : ∀ i j, (A i j).totalDegree ≤ d) (hb : ∀ i, (b i).totalDegree ≤ D)
    (hsolv : ∃ y, A *ᵥ y = b) :
    ∃ y, A *ᵥ y = b ∧ ∀ j, (y j).totalDegree ≤ D + hermannBound N m d := by
  classical
  set L := AlgebraicClosure F
  obtain ⟨π, hπ⟩ := (Algebra.linearMap F L).exists_leftInverse_of_injective
    (LinearMap.ker_eq_bot.mpr (algebraMap F L).injective)
  have hπ' : ∀ x, π (algebraMap F L x) = x := fun x ↦ LinearMap.congr_fun hπ x
  set f : MvPolynomial (Fin N) F →+* MvPolynomial (Fin N) L := map (algebraMap F L)
  obtain ⟨yL, hyL, hdeg⟩ := exists_mulVec_eq_totalDegree_le_of_infinite N (A.map f)
    (fun i ↦ f (b i)) hm (fun i j ↦ (totalDegree_map_le _ _).trans (hA i j))
    (fun i ↦ (totalDegree_map_le _ _).trans (hb i))
    (hsolv.elim fun y hy ↦ ⟨fun j ↦ f (y j), funext fun i ↦ by
      rw [← hy]; exact (RingHom.map_mulVec f A y i).symm⟩)
  refine ⟨fun j ↦ mapCoeffs π (yL j), funext fun i ↦ ?_,
    fun j ↦ (totalDegree_mapCoeffs_le _ _).trans (hdeg j)⟩
  have := congrArg (mapCoeffs π) (congrFun hyL i)
  rw [mapCoeffs_map hπ'] at this
  rw [← this]
  simp only [mulVec, dotProduct, mapCoeffs_sum, Matrix.map_apply, f, mapCoeffs_map_mul]

end MvPolynomial

end POLY
