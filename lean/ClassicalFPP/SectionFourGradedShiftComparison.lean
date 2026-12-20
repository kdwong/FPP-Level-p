import ClassicalFPP.SectionFourOriginalNoncompactTrace

noncomputable section
open LieAlgebra Langlands.RealCoveringGroups
open scoped TensorProduct

set_option quotPrecheck false
set_option maxHeartbeats 500000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.SectionFour

attribute [local instance] LieRing.ofAssociativeRing

variable (n : ℕ)
private local instance : IsKilling ℝ (LieAlgebra.Symplectic.sp (Fin n) ℝ) := isKilling_sp
private local instance : IsKilling ℂ (ℂ ⊗[ℝ] LieAlgebra.Symplectic.sp (Fin n) ℝ) :=
  isKilling_complexification

local notation "P" => originalSymplecticCartanPair n
local notation "D" => originalNativeCompactWeightData n
local notation "g" => ℂ ⊗[ℝ] LieAlgebra.Symplectic.sp (Fin n) ℝ

/-- The original Cartan shift for any actual parabolic whose noncompact
radical has the specified graded coordinates. The trace calculation is
the existing arbitrary-grading calculation. -/
theorem originalGraded_noncompactShift
    {B : Type} [CommRing B] [HopfAlgebra ℂ B]
    (Q : ProperThetaStableParabolic (P) B) (C : BottomLayerCartan (D) Q)
    (c : Fin n → ℝ)
    (e : Q.noncompactRadicalSubspace ≃ₗ[ℂ] originalNoncompactGradedRadical n c)
    (he : ∀ X, (e X).val = ((X : Q.u) : g)) (T : (D).h) :
    C.noncompactShift T = ∑ i, (symplecticRadicalWeightCoefficient c i : ℂ) *
      originalNativeCompactCartanCoordinates n T i := by
  letI := Q.noncompactRadicalCoaction C.ambientPoints C.leviPoints
  let A := RationalComodule.lieAction (B := B) Q.noncompactRadicalSubspace (C.tangent T)
  let v := originalNativeCompactCartanCoordinates n T
  have hT : ((originalNativeFullCartanCoordinates n).symm v).val =
      ((T.val : (P).k) : g) := by
    change ((originalNativeFullCartanCoordinates n).symm
      (originalNativeCompactCartanCoordinates n T)).val = _
    rw [← originalNativeCartanEquiv_coordinates n T,
      (originalNativeFullCartanCoordinates n).symm_apply_apply]
    rfl
  have hint (X : Q.noncompactRadicalSubspace) :
      e (A X) = originalNoncompactRadicalCartanAction n c v (e X) := by
    apply Subtype.ext
    calc
      (e (A X)).val = ((A X : Q.u) : g) := he _
      _ = ⁅Q.leviPair.inclusion (C.tangent T), ((X : Q.u) : g)⁆ :=
        SectionSix.noncompact_lieAction_bracket Q C.ambientPoints C.leviPoints (C.tangent T) X
      _ = ⁅((T.val : (P).k) : g), ((X : Q.u) : g)⁆ :=
        congrArg (fun z : g ↦ ⁅z, ((X : Q.u) : g)⁆) (C.tangent_eq T)
      _ = ⁅((originalNativeFullCartanCoordinates n).symm v).val, (e X).val⁆ :=
        congrArg₂ (fun z x : g ↦ ⁅z, x⁆) hT.symm (he X).symm
      _ = (originalNoncompactRadicalCartanAction n c v (e X)).val :=
        (originalNoncompactRadicalCartanAction_bracket n c v (e X)).symm
  have hconj : e.conj A = originalNoncompactRadicalCartanAction n c v := by
    apply LinearMap.ext
    intro X
    change e (A (e.symm X)) = _
    simpa only [e.apply_symm_apply] using hint (e.symm X)
  change LinearMap.trace ℂ Q.noncompactRadicalSubspace A = _
  rw [← LinearMap.trace_conj' A e, hconj, originalNoncompactRadicalCartanAction_trace]

end ClassicalFPP.SectionFour
