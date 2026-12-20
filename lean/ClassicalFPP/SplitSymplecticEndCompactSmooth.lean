import ClassicalFPP.SplitSymplecticEndCompactSource
import ClassicalFPP.RealMatrixLogDet
import LanglandsLean.RepresentationTheory.RealCoveringGroups.SmoothLocallyFinitePart

/-! The prescribed end compact maps take values in smooth locally finite induction. -/

noncomputable section
open Matrix Representation Langlands.RealCoveringGroups ClassicalFPP.MatrixNormalization
open scoped Manifold ContDiff Matrix.Norms.Operator

set_option autoImplicit false
set_option maxHeartbeats 1400000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.SplitSymplecticEnd

private local instance compactSmoothReal (V : Type*) [AddCommGroup V] [Module ℂ V] :
    Module ℝ V := Module.restrictScalars ℝ ℂ V

private local instance compactSmoothTower (V : Type*) [AddCommGroup V] [Module ℂ V] :
    IsScalarTower ℝ ℂ V := IsScalarTower.restrictScalars ℝ ℂ V

private local instance compactSmoothMultiply : ContMDiffMul 𝓘(ℝ, ℂ) ∞ ℂ := ⟨by
  rw [← modelWithCornersSelf_prod, chartedSpaceSelf_prod]
  exact contDiff_mul.contMDiff⟩

section Smoothness

variable {I E F : Type*} [Fintype I] [DecidableEq I]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace F]
  (Iₖ : ModelWithCorners ℝ E F)
  [ChartedSpace F (Matrix.unitaryGroup I ℂ)]
  (hK : ContMDiff Iₖ 𝓘(ℝ, Matrix I I ℂ) ∞
    (fun g : Matrix.unitaryGroup I ℂ ↦ g.val))

private local instance compactSmoothScalarAction :
    ContMDiffSMul 𝓘(ℝ, ℂ) 𝓘(ℝ, I → ℂ) ∞ ℂ (I → ℂ) := ⟨by
  rw [← modelWithCornersSelf_prod, chartedSpaceSelf_prod]
  exact (contDiff_smul (𝕜 := ℝ) (𝕜' := ℂ) (F := I → ℂ)).contMDiff⟩

private def vectorEvaluation (w : I → ℂ) : Matrix I I ℂ →L[ℝ] (I → ℂ) :=
  ({ toFun := fun M ↦ M *ᵥ w
     map_add' := fun M N ↦ Matrix.add_mulVec M N w
     map_smul' := fun c M ↦ by simp [Matrix.smul_mulVec] } :
    Matrix I I ℂ →ₗ[ℂ] (I → ℂ)).restrictScalars ℝ |>.toContinuousLinearMap

include hK in
theorem endCompactSourceRepresentation_smooth (A : ℕ) :
    IsSmoothFiniteRepresentation (I := Iₖ) inferInstance
      (endCompactSourceRepresentation (I := I) A) := by
  apply (isSmoothFiniteRepresentation_iff_contMDiff inferInstance _
    (LinearEquiv.refl ℂ (I → ℂ))).mpr
  intro w
  let C : Matrix I I ℂ →L[ℝ] Matrix I I ℂ :=
    Complex.conjCLE.toLinearMap.mapMatrix.toContinuousLinearMap
  have hd : ContMDiff Iₖ 𝓘(ℝ, ℂ) ∞
      (fun g : Matrix.unitaryGroup I ℂ ↦ g.val.det ^ A) :=
    (((contDiff_det (𝕜 := ℂ) (n := I)).restrict_scalars ℝ).contMDiff.comp hK).pow A
  have hv := (vectorEvaluation w).contMDiff.comp (C.contMDiff.comp hK)
  exact hd.smul hv

include hK in
theorem endCompactTargetRepresentation_smooth (A : ℕ) :
    IsSmoothFiniteRepresentation (I := Iₖ) inferInstance
      (endCompactTargetRepresentation (I := I) A) := by
  apply (isSmoothFiniteRepresentation_iff_contMDiff inferInstance _
    (LinearEquiv.refl ℂ (I → ℂ))).mpr
  intro w
  have hd : ContMDiff Iₖ 𝓘(ℝ, ℂ) ∞
      (fun g : Matrix.unitaryGroup I ℂ ↦ g.val.det ^ A) :=
    (((contDiff_det (𝕜 := ℂ) (n := I)).restrict_scalars ℝ).contMDiff.comp hK).pow A
  exact hd.smul ((vectorEvaluation w).contMDiff.comp hK)

end Smoothness

section Occurrence

variable {J E F H : Type*} [Fintype J] [DecidableEq J]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace F]
  [AddCommGroup H] [Module ℂ H]
  (Iₖ : ModelWithCorners ℝ E F)
  [ChartedSpace F (Matrix.unitaryGroup (Unit ⊕ J) ℂ)]
  (hK : ContMDiff Iₖ 𝓘(ℝ, Matrix (Unit ⊕ J) (Unit ⊕ J) ℂ) ∞
    (fun g : Matrix.unitaryGroup (Unit ⊕ J) ℂ ↦ g.val))

local notation "a₀" => (Sum.inl () : Unit ⊕ J)

include hK in
/-- The constructed source map takes values in the smooth locally finite compact induction. -/
theorem exists_endSmoothCompactSourceOccurrence (n : ℕ)
    (ρ : Representation ℂ (Matrix.unitaryGroup J ℂ) H)
    (h : H) (hh : h ≠ 0) (hlow : ∀ B, ρ B h = B.val.det ^ (n + 1) • h) :
    ∃ T : (endCompactSourceRepresentation (I := Unit ⊕ J) (n + 1)).IntertwiningMap
        (smoothLocallyFinitePart Iₖ
          (coind endCompactIntersectionInclusion (endCompactFibreRepresentation n ρ))).toRepresentation,
      T ≠ 0 ∧ ∀ w, (T w).val.val 1 = w a₀ • h := by
  obtain ⟨T, hT, hε⟩ := exists_endCompactSourceOccurrence n ρ h hh hlow
  let e := smoothLocallyFinitePartIntertwiningEquiv (I := Iₖ)
    (coind endCompactIntersectionInclusion (endCompactFibreRepresentation n ρ)) inferInstance
      (endCompactSourceRepresentation_smooth Iₖ hK (n + 1))
  refine ⟨e.symm T, ?_, hε⟩
  intro hz
  apply hT
  have he := congrArg e hz
  simpa only [LinearEquiv.apply_symm_apply, map_zero] using he

include hK in
/-- The constructed target map takes values in the same smooth locally finite compact induction. -/
theorem exists_endSmoothCompactTargetOccurrence (n : ℕ)
    (ρ : Representation ℂ (Matrix.unitaryGroup J ℂ) H)
    (h : H) (hh : h ≠ 0) (hlow : ∀ B, ρ B h = B.val.det ^ (n + 1) • h) :
    ∃ T : (endCompactTargetRepresentation (I := Unit ⊕ J) (n + 1)).IntertwiningMap
        (smoothLocallyFinitePart Iₖ
          (coind endCompactIntersectionInclusion (endCompactFibreRepresentation n ρ))).toRepresentation,
      T ≠ 0 ∧ ∀ w, (T w).val.val 1 = w a₀ • h := by
  obtain ⟨T, hT, hε⟩ := exists_endCompactTargetOccurrence n ρ h hh hlow
  let e := smoothLocallyFinitePartIntertwiningEquiv (I := Iₖ)
    (coind endCompactIntersectionInclusion (endCompactFibreRepresentation n ρ)) inferInstance
      (endCompactTargetRepresentation_smooth Iₖ hK (n + 1))
  refine ⟨e.symm T, ?_, hε⟩
  intro hz
  apply hT
  have he := congrArg e hz
  simpa only [LinearEquiv.apply_symm_apply, map_zero] using he

end Occurrence

end ClassicalFPP.SplitSymplecticEnd
