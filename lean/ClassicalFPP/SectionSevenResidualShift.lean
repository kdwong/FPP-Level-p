import ClassicalFPP.SectionSixRealCompactCartan
import ClassicalFPP.SectionSixSignatureCoordinates

/-! Vanishing of the determinant shift in the residual compact
coordinates. The grading is the actual grading of the parabolic. -/

noncomputable section
open Module Matrix LieAlgebra LieModule Langlands.RealCoveringGroups
open ClassicalFPP.SectionSix
open scoped Classical TensorProduct
set_option autoImplicit false
set_option quotPrecheck false
set_option maxRecDepth 2500
set_option maxHeartbeats 1350000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace ClassicalFPP.SectionSeven
attribute [local instance 100] LieRing.ofAssociativeRing

variable (E I F K : Type) [Fintype E] [DecidableEq E] [Fintype I] [DecidableEq I]
  [Fintype F] [DecidableEq F] [Fintype K] [DecidableEq K]
  {A₀ : Type} [CommRing A₀] [HopfAlgebra ℝ A₀]
  [FiniteDimensional ℝ (SignatureRealLieAlgebra E I F K)]
  [IsSemisimple ℝ (SignatureRealLieAlgebra E I F K)]
  (P : CartanPair A₀ (SignatureRealLieAlgebra E I F K)) (D : CompactWeightData P)
  (hθ : P.theta = signatureRealCartan E I F K)
  (hD : D.h = signatureStandardCompactCartan E I F K P)

local notation "J" => OrthogonalCompactIndex E I F K
local notation "opp" => orthogonalCompactOpposite E I F K
local notation "opinv" => orthogonalCompactOpposite_involutive E I F K
local notation "color" => orthogonalRowColor E I F K
local notation "𝔤" => ℂ ⊗[ℝ] SignatureRealLieAlgebra E I F K
local notation "Φ" => signaturePairedComplexificationEquiv E I F K
local notation "ψ" => signatureCompactLieHom E I F K P
local notation "coords" => signatureChosenCompactCartanEquiv E I F K P D hθ hD
local notation "e₀" => signatureChosenCompactDualBasis E I F K P D hθ hD
local notation "wt" => signatureChosenCompactWeight E I F K P D hθ hD

variable [IsKilling ℂ (ℂ ⊗[ℝ] SignatureRealLieAlgebra E I F K)]
  {B : Type} [CommRing B] [HopfAlgebra ℂ B]
  (Q : ProperThetaStableParabolic P B) (C : BottomLayerCartan D Q)

theorem compact_grading_real (i : I ⊕ K) :
    (coords C.compactGrading i).im = 0 := by
  obtain ⟨Y,hY⟩ := Q.imaginary_compact
  have he : signatureCompactCartanAmbient E I F K P D C.compactGrading =
      Complex.I ⊗ₜ[ℝ] (Y : SignatureRealLieAlgebra E I F K) := by
    change ((C.compactGrading : P.k) : 𝔤) = _
    rw [← C.include_eq, C.grading_eq, hY]
  exact signature_compact_coordinates_real_of_pure_imaginary E I F K P hθ D hD
    C.compactGrading Y he i

theorem real_direction_shift_zero (z : I ⊕ K → ℝ)
    (hz : ∀ i, (coords C.compactGrading i).re ≠ 0 → z i = 0) :
    C.noncompactShift ((coords).symm (fun i ↦ (z i : ℂ))) = 0 := by
  let t := fun i ↦ (coords C.compactGrading i).re
  have h : (coords).symm (fun i ↦ (t i : ℂ)) = C.compactGrading := by
    apply (coords).injective
    rw [LinearEquiv.apply_symm_apply]
    funext i
    exact Complex.ext rfl (compact_grading_real E I F K P D hθ hD Q C i).symm
  have he := signature_compact_real_coordinates_ambient E I F K P hθ D hD t
  rw [h] at he
  have hg : (Q.grading : 𝔤) =
      Complex.I ⊗ₜ[ℝ] signatureRotation E I F K (fun i ↦ t (.inl i)) (fun j ↦ t (.inr j)) := by
    rw [← C.grading_eq,C.include_eq]
    exact he
  exact signature_bottomLayer_shift_zero E I F K Q C hθ
    (fun i ↦ t (.inl i)) (fun i ↦ z (.inl i)) (fun j ↦ t (.inr j)) (fun j ↦ z (.inr j))
    hg _ (signature_compact_real_coordinates_ambient E I F K P hθ D hD z)
    (fun i ↦ hz (.inl i)) (fun j ↦ hz (.inr j))

theorem exterior_shift_zero (T : D.h)
    (hz : ∀ i, (coords C.compactGrading i).re ≠ 0 → coords T i = 0) :
    C.noncompactShift T = 0 := by
  let x := fun i ↦ (coords T i).re
  let y := fun i ↦ (coords T i).im
  have hx := real_direction_shift_zero E I F K P D hθ hD Q C x
    (fun i hi ↦ by simp [x,hz i hi])
  have hy := real_direction_shift_zero E I F K P D hθ hD Q C y
    (fun i hi ↦ by simp [y,hz i hi])
  have he : T = (coords).symm (fun i ↦ (x i : ℂ)) +
      Complex.I • (coords).symm (fun i ↦ (y i : ℂ)) := by
    apply (coords).injective
    rw [map_add,map_smul,LinearEquiv.apply_symm_apply,LinearEquiv.apply_symm_apply]
    funext i
    rw [Pi.add_apply,Pi.smul_apply,smul_eq_mul,mul_comm Complex.I]
    exact (Complex.re_add_im _).symm
  rw [he,map_add,map_smul,hx,hy,smul_zero,add_zero]

theorem exterior_shift_coordinate (i : I ⊕ K)
    (hz : ((e₀) i C.compactGrading).re = 0) :
    (e₀).repr C.noncompactShift i = 0 := by
  rw [signatureChosenCompactDualBasis,Basis.dualBasis_repr]
  apply exterior_shift_zero E I F K P D hθ hD Q C
  intro j hj
  rw [signatureChosenCompactDualBasis_apply] at hz
  have hne : j ≠ i := by rintro rfl; exact hj hz
  rw [← Basis.ofEquivFun_repr_apply,Basis.repr_self,Finsupp.single_eq_of_ne hne]

end ClassicalFPP.SectionSeven
