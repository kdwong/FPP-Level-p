import ClassicalFPP.SectionSixRealCompactCartan

/-! Recovery of the rotation matrix from the real compact grading. -/

noncomputable section
open Matrix Module LieAlgebra LieModule Langlands.RealCoveringGroups
open scoped Classical TensorProduct Matrix
set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option maxRecDepth 3200
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.OrthogonalReflection
open SectionSix
attribute [local instance 100] LieRing.ofAssociativeRing

variable (E I F K : Type) [Fintype E] [DecidableEq E] [Fintype I] [DecidableEq I]
  [Fintype F] [DecidableEq F] [Fintype K] [DecidableEq K]

local notation "𝔤₀" => SignatureRealLieAlgebra E I F K
local notation "𝔤" => ℂ ⊗[ℝ] (𝔤₀)
local notation "N" => OrthogonalCompactIndex E I F K


variable [Subsingleton E] [Subsingleton F]
  {A₀ : Type} [CommRing A₀] [HopfAlgebra ℝ A₀]
  [FiniteDimensional ℝ (SignatureRealLieAlgebra E I F K)] [IsSemisimple ℝ (SignatureRealLieAlgebra E I F K)] [IsKilling ℂ (ℂ ⊗[ℝ] (SignatureRealLieAlgebra E I F K))]
  (P : CartanPair A₀ (SignatureRealLieAlgebra E I F K)) (hθ : P.theta = signatureRealCartan E I F K)
  {B : Type} [CommRing B] [HopfAlgebra ℂ B]
  (D : CompactWeightData P) (Q : ProperThetaStableParabolic P B) (C : BottomLayerCartan D Q)
  (hD : D.h = signatureStandardCompactCartan E I F K P)

local notation "b₀" => signatureChosenCompactCartanEquiv E I F K P D hθ hD

local notation "e₀" => signatureChosenCompactDualBasis E I F K P D hθ hD

theorem actual_rotation (t : I ⊕ K → ℝ)
    (ht : ∀ p, ((e₀) p C.compactGrading).re = t p) :
    Q.grading.val = Complex.I ⊗ₜ[ℝ]
      signatureRotation E I F K (fun i ↦ t (.inl i)) (fun k ↦ t (.inr k)) := by
  have hc : signatureCompactCartanAmbient E I F K P D C.compactGrading = Q.grading.val :=
    (C.include_eq C.compactGrading).symm.trans (congrArg Subtype.val C.grading_eq)
  obtain ⟨Y,hY⟩ := Q.imaginary_compact
  have hi := signature_compact_coordinates_real_of_pure_imaginary E I F K P hθ D hD
    C.compactGrading Y.val (hc.trans hY)
  have he : (b₀) C.compactGrading = fun p ↦ (t p : ℂ) := by
    funext p
    have hr := ht p
    simp only [signatureChosenCompactDualBasis,Basis.dualBasis_apply,
      Basis.ofEquivFun_repr_apply] at hr
    exact Complex.ext (hr.trans (Complex.ofReal_re _).symm)
      ((hi p).trans (Complex.ofReal_im _).symm)
  have h := signature_compact_real_coordinates_ambient E I F K P hθ D hD t
  rw [← he,LinearEquiv.symm_apply_apply,hc] at h
  exact h

end ClassicalFPP.OrthogonalReflection
