import ClassicalFPP.CompactQuotientLeviType
import ClassicalFPP.LeviCompactTypeExistence

noncomputable section

open LieAlgebra LieModule Langlands.RealCoveringGroups
open ClassicalFPP.RationalComodule
open ClassicalFPP.SectionFour (characterTwistLeviType characterTwistLeviType_cancel)
open scoped TensorProduct

set_option maxHeartbeats 500000
set_option maxRecDepth 4000
set_option backward.isDefEq.respectTransparency false
set_option autoImplicit false

namespace ClassicalFPP.BottomLayerCartan

attribute [local instance 100] LieRing.ofAssociativeRing

universe u
variable {A₀ B g₀ : Type u} [CommRing A₀] [HopfAlgebra ℝ A₀]
  [LieRing g₀] [LieAlgebra ℝ g₀] [FiniteDimensional ℝ g₀] [IsSemisimple ℝ g₀]
  [IsKilling ℂ (ℂ ⊗[ℝ] g₀)] [CommRing B] [HopfAlgebra ℂ B]
  {P : CartanPair A₀ g₀} [P.pairCoordinates.Presentation] {Q : ProperThetaStableParabolic P B} [Q.ambientPair.Presentation]
  {D : CompactWeightData P} (C : BottomLayerCartan D Q)

/-- Untwisting a simple Levi type by the determinant subtracts the weight
of the noncompact determinant and retains the prescribed realization. -/
private theorem exists_untwisted_leviType {W : Type u}
    [AddCommGroup W] [Module ℂ W] [FiniteDimensional ℂ W]
    (c : TauCeti.Comodule ℂ B W)
    (hs : letI := c
      Nontrivial W ∧ ∀ S : TauCeti.Subcomodule ℂ B W, S = ⊥ ∨ S = ⊤)
    (μ : C.Weight) (hW : C.HasLeviHighestWeight c μ) :
    let χ := Q.noncompactDeterminantCharacter C.ambientPoints C.leviPoints
    ∃ (τ : LeviCompactType B) (ξ : C.Weight),
      C.IsLeviHighestWeight τ ξ ∧ μ = ξ + C.noncompactShift ∧
      ∃ e : (Fin (characterTwistLeviType χ τ).dim → ℂ) ≃ₗ[ℂ] W,
        (e.toLinearMap.rTensor B).comp (characterTwistLeviType χ τ).action.coact =
          c.coact.comp e.toLinearMap := by
  intro χ
  obtain ⟨σ, hσ, e, he⟩ := C.exists_leviCompactType_of_simple_highest c hs μ hW
  let τ := characterTwistLeviType χ⁻¹ σ
  let ξ := μ - C.noncompactShift
  have hshift : μ = ξ + C.noncompactShift := by simp only [ξ, sub_add_cancel]
  have hcancel : characterTwistLeviType χ τ = σ := characterTwistLeviType_cancel χ σ
  have htwist : C.IsLeviHighestWeight (characterTwistLeviType χ τ)
      (ξ + C.noncompactShift) := by
    rw [hcancel, ← hshift]
    exact hσ
  have hτ : C.IsLeviHighestWeight τ ξ :=
    (Q.noncompactDeterminantTwist_highestWeight_iff C τ ξ).mp htwist
  refine ⟨τ, ξ, hτ, hshift, ?_⟩
  rw [hcancel]
  exact ⟨e, he⟩

set_option maxHeartbeats 1800000 in
/-- The actual quotient constructs its determinant-untwisted irreducible
Levi type and the corresponding highest weight. Neither is supplied as
an additional hypothesis. -/
theorem compactPair_exists_determinantUntwistedLeviType
    (T : Representations.{u} (P.compactLiePair C.ambientPoints)) [FiniteDimensional ℂ T.V]
    (hT : T.IsIrreducible) (μ : C.Weight) (v : T.V) (hv : v ≠ 0)
    (hcart : ∀ H : D.h, T.action (H : P.k) v = μ H • v)
    (hpos : ∀ Y : positiveRootSubalgebra D.h D.positiveElement,
      T.action (Y : P.k) v = 0) :
    let OT := Q.compactOppositeTypeCoefficient C.ambientPoints C.leviPoints T
    let W := Q.CompactOppositeNilradicalCoinvariants C.ambientPoints C.leviPoints OT
    let χ := Q.noncompactDeterminantCharacter C.ambientPoints C.leviPoints
    letI := Q.compactOppositeNilradicalCoinvariantCoaction C.ambientPoints C.leviPoints OT
    ∃ (τ : LeviCompactType B) (ξ : C.Weight),
      C.IsLeviHighestWeight τ ξ ∧ μ = ξ + C.noncompactShift ∧
      ∃ e : (Fin (characterTwistLeviType χ τ).dim → ℂ) ≃ₗ[ℂ] W,
        (e.toLinearMap.rTensor B).comp (characterTwistLeviType χ τ).action.coact =
          (TauCeti.Comodule.coact (R := ℂ) (C := B)).comp e.toLinearMap := by
  let OT := Q.compactOppositeTypeCoefficient C.ambientPoints C.leviPoints T
  let W := Q.CompactOppositeNilradicalCoinvariants C.ambientPoints C.leviPoints OT
  letI := Q.compactOppositeNilradicalCoinvariantCoaction C.ambientPoints C.leviPoints OT
  letI : FiniteDimensional ℂ OT.V := inferInstanceAs (FiniteDimensional ℂ T.V)
  letI : FiniteDimensional ℂ W := by infer_instance
  have hg := C.compactType_grading_of_highestWeight T hT μ v hv hcart hpos
  have hs : Nontrivial W ∧ ∀ S : TauCeti.Subcomodule ℂ B W, S = ⊥ ∨ S = ⊤ :=
    Q.compactType_nilradicalCoinvariants_simple_of_grading C.ambientPoints C.leviPoints
      T C.ambientConnected hT (μ C.compactGrading) hg.1 hg.2.2 hg.2.1
  have hG : Q.compactGradingElement = (C.compactGrading : P.k) := by
    apply Subtype.ext
    exact (congrArg Subtype.val C.grading_eq).symm.trans (C.include_eq C.compactGrading)
  have hHv : T.action Q.compactGradingElement v = μ C.compactGrading • v :=
    (congrArg (fun X : P.k ↦ T.action X v) hG).trans (hcart C.compactGrading)
  have hW : C.HasLeviHighestWeight (inferInstance : TauCeti.Comodule ℂ B W) μ :=
    Q.compactType_nilradicalProjection_highest C.ambientPoints C.leviPoints T C μ v
      (Q.compactType_nilradicalProjection_ne_zero_of_maximal C.ambientPoints C.leviPoints
        T (μ C.compactGrading) hg.1 hg.2.2 v hv hHv) hcart hpos
  exact C.exists_untwisted_leviType (inferInstance : TauCeti.Comodule ℂ B W) hs μ hW

end ClassicalFPP.BottomLayerCartan
