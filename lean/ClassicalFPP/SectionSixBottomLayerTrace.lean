import ClassicalFPP.SectionSixCoordinates

/-! Identification of the original determinant weight with the matrix Cartan trace. -/

noncomputable section
open LieAlgebra Langlands.RealCoveringGroups
open scoped Classical TensorProduct
set_option maxRecDepth 2048
set_option maxHeartbeats 300000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.SectionSix

open ClassicalFPP.RationalComodule
attribute [local instance 100] LieRing.ofAssociativeRing

universe u
variable {A₀ B g₀ : Type u} [CommRing A₀] [HopfAlgebra ℝ A₀]
  [LieRing g₀] [LieAlgebra ℝ g₀] [FiniteDimensional ℝ g₀] [IsSemisimple ℝ g₀]
  [IsKilling ℂ (ℂ ⊗[ℝ] g₀)] [CommRing B] [HopfAlgebra ℂ B]
  {P : CartanPair A₀ g₀} (Q : ProperThetaStableParabolic P B)
  {D : CompactWeightData P} (C : BottomLayerCartan D Q)
  {J : Type*} [Fintype J] [DecidableEq J]

local notation "𝔤" => ℂ ⊗[ℝ] g₀
local notation "V" => Q.noncompactRadicalSubspace

theorem bottomLayer_noncompactShift_eq_matrix_trace
    (opp : J → J) (a : J → ℝ) (c : J → Bool)
    (F : 𝔤 →ₗ⁅ℂ⁆ Matrix J J ℂ)
    (E : V ≃ₗ[ℂ] positiveNoncompactMatrices opp a c)
    (hE : ∀ M : V, (E M).val = F (M.val : 𝔤))
    (T : D.h) (d : J → ℂ) (hd : ∀ i, d (opp i) = -d i)
    (hT : F ((T : P.k) : 𝔤) = Matrix.diagonal d) :
    C.noncompactShift T =
      LinearMap.trace ℂ (positiveNoncompactMatrices opp a c) (nilradicalCartanAction opp a c d hd) := by
  letI := Q.noncompactRadicalCoaction C.ambientPoints C.leviPoints
  let A := RationalComodule.lieAction (B := B) V (C.tangent T)
  let A' := nilradicalCartanAction opp a c d hd
  have hint (M : V) : E (A M) = A' (E M) := by
    apply Subtype.ext
    calc
      (E (A M)).val = F (((A M : V) : Q.u) : 𝔤) := hE _
      _ = F ⁅((T : P.k) : 𝔤), (M.val : 𝔤)⁆ := by
        congr 1
        rw [noncompact_lieAction_bracket Q C.ambientPoints C.leviPoints, C.tangent_eq]
      _ = ⁅F ((T : P.k) : 𝔤), F (M.val : 𝔤)⁆ := F.map_lie _ _
      _ = Matrix.diagonal d * (E M).val - (E M).val * Matrix.diagonal d := by
        rw [hT, ← hE M]
        rfl
      _ = (A' (E M)).val := (nilradicalCartanAction_eq_bracket opp a c d hd (E M)).symm
  have hconj : E.conj A = A' := by
    apply LinearMap.ext
    intro N
    change E (A (E.symm N)) = A' N
    simpa only [LinearEquiv.apply_symm_apply] using hint (E.symm N)
  change LinearMap.trace ℂ V A = _
  rw [← LinearMap.trace_conj' A E, hconj]

theorem orthogonal_bottomLayer_shift_trace
    (opp : J → J) (ho : Function.Involutive opp)
    (a : J → ℝ) (ha : ∀ i, a (opp i) = -a i) (c : J → Bool)
    (F : 𝔤 ≃ₗ⁅ℂ⁆ skewAdjointMatricesLieSubalgebra (orthogonalPairingMatrix opp))
    (hgrading : (F (Q.grading : 𝔤)).val = Matrix.diagonal (fun i ↦ (a i : ℂ)))
    (hθ : ∀ X : 𝔤, (F (complexificationLieEquiv P.theta X)).val = matrixTheta c (F X).val)
    (T : D.h) (d : J → ℂ) (hd : ∀ i, d (opp i) = -d i)
    (hT : (F ((T : P.k) : 𝔤)).val = Matrix.diagonal d) :
    C.noncompactShift T =
      LinearMap.trace ℂ (positiveNoncompactMatrices opp a c) (nilradicalCartanAction opp a c d hd) := by
  let E := orthogonalNilradicalCoordinateEquiv Q opp ho a ha c F hgrading hθ
  let f := (skewAdjointMatricesLieSubalgebra (orthogonalPairingMatrix opp)).incl.comp F.toLieHom
  exact bottomLayer_noncompactShift_eq_matrix_trace Q C opp a c f E (fun _ ↦ rfl) T d hd hT

end ClassicalFPP.SectionSix
