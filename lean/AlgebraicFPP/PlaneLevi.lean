import AlgebraicFPP.PlaneCartan
import AlgebraicFPP.FrameCentralizer
import AlgebraicFPP.GradingAutomorphism
import ClassicalFPP.SectionSixOriginalLeviComplexification

/-! A plane reflection on the real centralizer and the associated
automorphism of the original Levi. -/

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
local notation "u" => firstAxis E I F K

variable {A₀ B : Type} [CommRing A₀] [HopfAlgebra ℝ A₀] [CommRing B] [HopfAlgebra ℂ B]
  [FiniteDimensional ℝ (SignatureRealLieAlgebra E I F K)] [IsSemisimple ℝ (SignatureRealLieAlgebra E I F K)] [IsKilling ℂ (ℂ ⊗[ℝ] (SignatureRealLieAlgebra E I F K))]
  {P : CartanPair A₀ (SignatureRealLieAlgebra E I F K)} (Q : ProperThetaStableParabolic P B)
  (a : I → ℝ) (b : K → ℝ)
  (hgrading : Q.grading.val = Complex.I ⊗ₜ[ℝ] signatureRotation E I F K a b)

local notation "L" => SignatureRotationCentralizer E I F K a b
local notation "ι" => signatureCentralizerRealInclusion E I F K a b
local notation "e" => signatureOriginalLeviComplexificationEquiv E I F K Q a b hgrading
local notation "f₁" => planeFlip E I F K
local notation "D₀" => realOrthogonalSignatureMatrix E I F K
local notation "T₀" => signatureRotationMatrix E I F K a b

theorem levi_tmul_ambient (c : ℂ) (X : L) :
    ((e) (c ⊗ₜ[ℝ] X)).val = c ⊗ₜ[ℝ] ((ι) X) := by
  change (signatureCentralizerOriginalLeviComplexification E I F K Q a b hgrading
    (c ⊗ₜ[ℝ] X)).val = _
  rw [signatureCentralizerOriginalLeviComplexification_ambient]
  change (ι).toLinearMap.baseChange ℂ (c ⊗ₜ[ℝ] X) = _
  rw [LinearMap.baseChange_tmul]
  rfl

variable {J M : Type} [Fintype J] [DecidableEq J] [Fintype M] [DecidableEq M]
  (A : Frame (OrthogonalCompactIndex E I F K) J M) (i : J) (p : I ⊕ K)
  (hi : A.reflection i = axisFlip ((firstAxis E I F K) p))

include hi hgrading in
theorem planeFlip_grading (hT : A.grading = T₀) :
    (f₁) p Q.grading.val = Q.grading.val := by
  rw [hgrading,planeFlip,complexificationLieEquiv_tmul]
  congr 1
  apply Subtype.ext
  rw [flipReal_val,← hi]
  exact A.reflected_grading hT i

include hi in
theorem planeFlip_acts (hg : (f₁) p Q.grading.val = Q.grading.val) :
    A.Acts (Frame.realInclusion (e)) i (Q.onLevi ((f₁) p) hg) := by
  intro X Y h
  apply Subtype.ext
  change (f₁) p ((e) ((1 : ℂ) ⊗ₜ[ℝ] X)).val = ((e) ((1 : ℂ) ⊗ₜ[ℝ] Y)).val
  rw [levi_tmul_ambient,levi_tmul_ambient,planeFlip,complexificationLieEquiv_tmul]
  congr 1
  apply Subtype.ext
  rw [flipReal_val,← hi]
  exact h.symm

include hi in
theorem planeFlip_ambient_acts :
    A.Acts (Frame.realInclusion («L» := skewAdjointMatricesLieSubalgebra (D₀))
      (LieEquiv.refl : (𝔤) ≃ₗ⁅ℂ⁆ (𝔤))) i ((f₁) p) := by
  intro X Y h
  change (f₁) p ((1 : ℂ) ⊗ₜ[ℝ] X) = (1 : ℂ) ⊗ₜ[ℝ] Y
  rw [planeFlip,complexificationLieEquiv_tmul]
  congr 1
  apply Subtype.ext
  rw [flipReal_val,← hi]
  exact h.symm

end ClassicalFPP.OrthogonalReflection
