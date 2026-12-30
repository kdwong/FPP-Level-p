import SharedGK.Modules.Basic
import ClassicalFPP.SectionFourSignCompactMultiplicity
import ClassicalFPP.SectionFourSignExteriorIntegrals
import LanglandsLean.RepresentationTheory.RealCoveringGroups.TypeACayleyRotations
import LanglandsLean.RepresentationTheory.RealCoveringGroups.OrthogonalExteriorPrescribedWeights

/-! The literal coordinate-plane rotations and diagonal sign subgroup
give the actual compact operator on the exterior detecting spaces. -/

noncomputable section
open Matrix Module Set Langlands.RealCoveringGroups
open scoped Manifold ContDiff TensorProduct SpecialOrthogonalCayley Matrix.Norms.Operator

set_option maxHeartbeats 3000000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.SectionFour

attribute [local instance] LieRing.ofAssociativeRing

variable {J B : Type*} [Fintype J] [LinearOrder J] [Fintype B] [DecidableEq B]

local notation "K" => (Matrix.specialOrthogonalGroup J ℝ : Type _)
local notation "S" => LieSubalgebra.toSubmodule (LieAlgebra.Orthogonal.so J ℝ)
local notation "I" => 𝓘(ℝ, ↥S)
local notation "C" => MonoidHom.range (diagonalSignsToSpecialOrthogonal (ι := J))
local notation "E[" j "," k "]" => ((⋀[ℂ]^j (J → ℂ)) ⊗[ℂ] (⋀[ℂ]^k (J → ℂ)))

/-- The half turn is an actual determinant-one diagonal sign. -/
theorem signCoordinate_half_turn_mem (e : Fin 2 ⊕ B ≃ J) :
    typeACompactPlaneRotation e Real.pi ∈ C := by
  apply (mem_diagonalSignsToSpecialOrthogonal_range_iff _).mpr
  intro a _ _
  let d : J → ℝ := fun i ↦ Sum.elim (fun _ : Fin 2 ↦ -1) (fun _ : B ↦ 1) (e.symm i)
  have he : (typeACompactPlaneRotation e Real.pi).val = Matrix.diagonal d := by
    ext i l
    obtain ⟨i, rfl⟩ := e.surjective i
    obtain ⟨l, rfl⟩ := e.surjective l
    cases i with
    | inl i => cases l with
      | inl l => fin_cases i <;> fin_cases l <;>
          simp [d, typeACompactPlaneRotation_matrix, sl2Rotation, Matrix.diagonal_apply]
      | inr l => simp [d, typeACompactPlaneRotation_matrix, Matrix.diagonal_apply]
    | inr i => cases l with
      | inl l => simp [d, typeACompactPlaneRotation_matrix, Matrix.diagonal_apply]
      | inr l => simp [d, typeACompactPlaneRotation_matrix, Matrix.diagonal_apply, Matrix.one_apply]
  change (typeACompactPlaneRotation e Real.pi).val * Matrix.diagonal a =
    Matrix.diagonal a * (typeACompactPlaneRotation e Real.pi).val
  rw [he, Matrix.diagonal_mul_diagonal, Matrix.diagonal_mul_diagonal]
  congr 1
  funext i
  exact mul_comm _ _

/-- Every actual diagonal sign either commutes with the coordinate-plane
rotations or reverses their angles. -/
theorem signCoordinate_signed_conjugation (e : Fin 2 ⊕ B ≃ J) (m : C) :
    (∀ t : ℝ, typeACompactPlaneRotation e t * (m : K) =
      (m : K) * typeACompactPlaneRotation e t) ∨
    (∀ t : ℝ, typeACompactPlaneRotation e t * (m : K) =
      (m : K) * typeACompactPlaneRotation e (-t)) := by
  obtain ⟨d, hd⟩ := m.property
  have hm : (m : K) = diagonalSignsToSpecialOrthogonal d := hd.symm
  let σ : ℝ := ((d.val (e (.inl 0)) : ℤ) : ℝ) * ((d.val (e (.inl 1)) : ℤ) : ℝ)
  have hσ : σ = 1 ∨ σ = -1 := by
    rcases Int.units_eq_one_or (d.val (e (.inl 0))) with h₀ | h₀ <;>
      rcases Int.units_eq_one_or (d.val (e (.inl 1))) with h₁ | h₁ <;>
      norm_num [σ, h₀, h₁]
  have hmat (t : ℝ) :
      (diagonalSignsToSpecialOrthogonal d).val * (typeACompactPlaneRotation e t).val =
        (typeACompactPlaneRotation e (σ*t)).val * (diagonalSignsToSpecialOrthogonal d).val := by
    let R := Matrix.diagonal (fun i ↦ ((d.val i : ℤ) : ℝ))
    change R * _ = _ * R
    ext i j
    obtain ⟨i, rfl⟩ := e.surjective i
    obtain ⟨j, rfl⟩ := e.surjective j
    simp only [R, Matrix.diagonal_mul, Matrix.mul_diagonal, typeACompactPlaneRotation_matrix,
      Matrix.submatrix_apply, Equiv.symm_apply_apply]
    rcases i with i | i <;> rcases j with j | j
    · rcases Int.units_eq_one_or (d.val (e (.inl 0))) with h₀ | h₀ <;>
        rcases Int.units_eq_one_or (d.val (e (.inl 1))) with h₁ | h₁ <;>
        fin_cases i <;> fin_cases j <;>
        simp [σ, h₀, h₁, sl2Rotation, Real.cos_neg, Real.sin_neg]
    · simp
    · simp
    · by_cases h : i = j
      · subst j
        simp
      · simp [h]
  rcases hσ with hσ | hσ
  · left
    intro t
    rw [hm]
    apply Subtype.ext
    have he := hmat t
    rw [hσ, one_mul] at he
    exact he.symm
  · right
    intro t
    rw [hm]
    apply Subtype.ext
    have he := hmat (-t)
    rw [hσ, neg_one_mul, neg_neg] at he
    exact he.symm

variable {W : Type*} [NormedAddCommGroup W] [NormedSpace ℂ W]
  [NormedSpace ℝ W] [IsScalarTower ℝ ℂ W] [Module.Finite ℂ W] [CompleteSpace W]

/-- On the actual diagonal-sign compact induction, the coordinate-plane
operator exists, is normalized on the minimal compact type, and is injective
on all multiplicities of the actual exterior tensor above parameter one. -/
theorem exists_signCoordinate_operator_injective_on_exterior_multiplicities
    (e : Fin 2 ⊕ B ≃ J) (j k : ℕ) (μ₀ : Representation ℂ K W)
    (κ : ℝ) (hκ : κ = 0 ∨ κ = 1) {s : ℝ} (hs : 1 < s)
    (hweights : ∀ v : W, ∃ p m : W, v = p + m ∧
      (∀ t : ℝ, μ₀ (typeACompactPlaneRotation e t) p =
        Complex.exp (((κ * t : ℝ) : ℂ) * Complex.I) • p) ∧
      ∀ t : ℝ, μ₀ (typeACompactPlaneRotation e t) m =
        Complex.exp (((-κ * t : ℝ) : ℂ) * Complex.I) • m) :
    let P := smoothFiniteCoinducedSubrepresentation I (MonoidHom.id K)
      (C).subtype (μ₀.comp (C).subtype)
    ∃ T : P.toRepresentation.IntertwiningMap P.toRepresentation,
      (∀ (f : P.toSubmodule) (u : K), (T f).val.val u =
        (centeredSineKernelMoment s κ)⁻¹ • μ₀ (typeACompactPlaneRotation e (-(Real.pi / 2)))
          (∫ t in (0 : ℝ)..Real.pi, ((Real.sin t ^ (s - 1) : ℝ) : ℂ) •
            f.val.val (typeACompactPlaneRotation e t * u))) ∧
      (∀ (f : P.toSubmodule) (v : W),
        (∀ u : K, f.val.val u = μ₀ u v) → T f = f) ∧
      Function.Injective (fun F : (signExteriorCompactRepresentation j k).IntertwiningMap
        P.toRepresentation ↦ T.comp F) := by
  intro P
  have hC : centeredSineKernelMoment s κ ≠ 0 := by
    rcases hκ with rfl | rfl
    · exact centeredSineKernelMoment_ne_zero (by linarith) (by norm_num)
    · rw [centeredSineKernelMoment_eq]
      exact mul_ne_zero (Complex.exp_ne_zero _)
        (firstOdd_rankOne_fourier_moments (by linarith : 0 < s)).1
  obtain ⟨T, hT, hnorm⟩ := exists_signCompact_normalized_integral I C
    (typeACompactPlaneRotation e) (contMDiff_typeACompactPlaneRotation_cayley e).continuous
    (typeACompactPlaneRotation_zero e) (typeACompactPlaneRotation_add e)
    (signCoordinate_half_turn_mem e) (signCoordinate_signed_conjugation e) μ₀
    (by linarith : 0 < s) hC hweights
  refine ⟨T, hT, hnorm, ?_⟩
  apply signCompactIntegral_multiplicity_injective (V := E[j,k]) I C μ₀
    (signExteriorCompactRepresentation j k) (typeACompactPlaneRotation e) κ s T hT
  exact signExteriorCompact_rankOne_integral_injective j k e μ₀ κ hκ hs

end ClassicalFPP.SectionFour
