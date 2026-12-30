import ClassicalFPP.SectionFourZeroFactorPositive
import ClassicalFPP.SectionFourPositiveRootTrace
import ClassicalFPP.PositiveFactorRho

/-! The actual positive Levi half-sum on the residual symplectic factor. -/

noncomputable section
open LieAlgebra Langlands.RealCoveringGroups
open scoped TensorProduct
set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 1200000
set_option backward.isDefEq.respectTransparency true
set_option backward.isDefEq.respectTransparency.types true

namespace ClassicalFPP.SectionFour
attribute [local instance] LieRing.ofAssociativeRing
private local instance (n : ℕ) : IsKilling ℝ (LieAlgebra.Symplectic.sp (Fin n) ℝ) := isKilling_sp
private local instance (n : ℕ) : IsKilling ℂ (ℂ ⊗[ℝ] LieAlgebra.Symplectic.sp (Fin n) ℝ) :=
  isKilling_complexification

variable {n : ℕ} (μ : Fin n → ℤ) (hμ : Antitone μ) (hc : signedContent μ ≠ 0)
local notation "c" => signedContent μ
local notation "r" => (contentLevelIndexSet c 0).card
local notation "Q" => originalContentParabolic n μ hμ hc
local notation "C₀" => originalLowestPositiveCartan r (zeroContentFibreWeight μ)
  (zeroContentFibreWeight_antitone μ hμ)

/-- The fine Levi half-sum restricts to the prescribed positive half-sum
of the same original residual symplectic factor. -/
theorem zeroFactor_rhoL (H : originalNativeFullCartan r) :
    (Q).rhoL (zeroFactorCartanInclusion c H) = (C₀).rho H :=
  positiveFactor_rhoL Q C₀ (zeroFactorProductLieEquiv c) (zeroFactorCartanInclusion c)
    (zeroFactorCartanInclusion_square c) (zeroFactor_positive_inclusion μ hμ hc)
    (zeroFactor_positive_projection μ hμ hc) H

end ClassicalFPP.SectionFour
