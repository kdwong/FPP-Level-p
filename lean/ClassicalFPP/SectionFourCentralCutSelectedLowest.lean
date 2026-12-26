import ClassicalFPP.SectionFourCentralCutSelected
import ClassicalFPP.SectionFourZeroFactorLowest

/-! The prescribed lowest type of the central selected representation. -/

noncomputable section

open LieAlgebra Langlands.RealCoveringGroups
open scoped TensorProduct

set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 950000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.SectionFour

private local instance (n : ℕ) : IsKilling ℝ (LieAlgebra.Symplectic.sp (Fin n) ℝ) := isKilling_sp
private local instance (n : ℕ) : IsKilling ℂ (ℂ ⊗[ℝ] LieAlgebra.Symplectic.sp (Fin n) ℝ) :=
  isKilling_complexification

variable {n : ℕ} (μ : Fin n → ℤ) (hμ : Antitone μ)
  (hc : centralContentValue ∘ signedContent μ ≠ 0)
  {V : Type} [AddCommGroup V] [Module ℂ V]
  (X : HarishChandraAction (originalSymplecticCartanPair n) V)
  (τ : CompactType (compactSymplecticCoordinateAlgebra n)) (hX : X.IsIrreducible)
  (hτ : (originalNativeCompactWeightData n).IsLowest X.compactAction τ)
  (hwt : (originalNativeCompactWeightData n).IsHighestWeight τ
    (originalNativeCompactWeight n (fun i ↦ (μ i : ℂ))))
  (h23 : Theorem23Statement (originalSymplecticCartanPair n))

local notation "c" => centralContentValue ∘ signedContent μ
local notation "C" => centralContentBottomLayerCartan n μ hμ hc
local notation "I" => centralContentBottomLayerInput n μ hμ hc X τ hX hτ hwt
local notation "Z" => (I).selectedLevi h23
local notation "e" => zeroContentProductAxes c
local notation "r" => (contentLevelIndexSet c 0).card
local notation "c₂" => c ∘ (e).symm ∘ Sum.inr
local notation "h₂" => zeroContentProductAxes_zero_grading c
local notation "D₀" => originalNativeCompactWeightData r

variable (S : CentralContentSelectedFactors μ hμ hc
  ((centralContentBottomLayerInput n μ hμ hc X τ hX hτ hwt).selectedLevi h23))

local notation "Y₀" => zeroGradeHarishChandraAction (c₂) (h₂) S.W S.W_harishChandra

/-- The actual selected central factor is irreducible and has a lowest
compact type of the prescribed central weight on the original zero axes. -/
theorem centralContentSelectedFactor_prescribed_lowest :
    (Y₀).IsIrreducible ∧ ∃ δ : CompactType (compactSymplecticCoordinateAlgebra r),
      (D₀).IsLowest (Y₀).compactAction δ ∧
      (D₀).IsHighestWeight δ
        (originalNativeCompactWeight r (fun i ↦ (centralContentFactorWeight μ i : ℂ))) := by
  have hmin := originalAdapted_zeroFactor_lowest (U := S.Y.V) (W := S.W.V) n μ hμ c hc
    (originalContentTransform_adapted n μ hμ centralContentValue centralContentValue_monotone
      centralContentValue_odd) (C) S.Y.coaction S.W.coaction (Z).inducing S.E S.E_bijective
    (Z).lowestType (Z).lowestWeight (Z).lowest
  obtain ⟨σ, _, hlow, hhighest⟩ := hmin
  refine ⟨zeroGradeHarishChandraAction_irreducible (c₂) (h₂) S.W S.W_harishChandra S.W_irreducible,
    zeroGradeCompactType (c₂) (h₂) σ, ?_, ?_⟩
  · exact Eq.mpr (congrArg (fun d ↦ (D₀).IsLowest d (zeroGradeCompactType (c₂) (h₂) σ))
      (zeroGradeHarishChandraAction_compactAction (c₂) (h₂) S.W S.W_harishChandra)) hlow
  · have hw : originalNativeCompactWeightCoordinates n (Z).lowestWeight ∘ (e).symm ∘ Sum.inr =
        (fun i : Fin r ↦ (centralContentFactorWeight μ i : ℂ)) := by
      funext i
      rw [Function.comp_apply, Function.comp_apply, zeroContentProductAxes_zero]
      let j := Fin.cast (centralContentValue_zero_card μ) i
      have hj : contentLevelIndex c 0 i = centralIndex μ j := by
        simpa only [j, Fin.cast_cast, Fin.cast_eq_self] using centralContentValue_zero_axis μ hμ j
      rw [hj]
      exact centralSelectedLevi_lowestWeight_coordinates n μ hμ hc X τ hX hτ hwt h23 j
    exact Eq.mp (congrArg (fun a : Fin r → ℂ ↦
      (D₀).IsHighestWeight (zeroGradeCompactType (c₂) (h₂) σ) (originalNativeCompactWeight r a)) hw)
      hhighest

end ClassicalFPP.SectionFour
