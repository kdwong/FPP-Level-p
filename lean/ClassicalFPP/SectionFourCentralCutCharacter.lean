import AlgebraicFPP.Symplectic.SplitFactorCharacter
import ClassicalFPP.SectionFourCentralCutPositive
import ClassicalFPP.SectionFourPositiveFactorCharacter
import ClassicalFPP.SectionFourTensorFactorCharacter
import ClassicalFPP.SectionFourZeroFactorRho

/-! The full character of the central factor of the actual coarse Levi. -/

noncomputable section

open LieAlgebra Langlands.RealCoveringGroups
open scoped TensorProduct

set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 900000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.SectionFour

attribute [local instance] LieRing.ofAssociativeRing

private local instance (n : ℕ) : IsKilling ℝ (LieAlgebra.Symplectic.sp (Fin n) ℝ) := isKilling_sp
private local instance (n : ℕ) : IsKilling ℂ (ℂ ⊗[ℝ] LieAlgebra.Symplectic.sp (Fin n) ℝ) :=
  isKilling_complexification

variable {n : ℕ} (μ : Fin n → ℤ) (hμ : Antitone μ)
variable (hc : centralContentValue ∘ signedContent μ ≠ 0)
local notation "c" => centralContentValue ∘ signedContent μ
local notation "r" => (contentLevelIndexSet c 0).card
local notation "k" => (nonzeroContentIndexSet c).card
local notation "g₀" => ℂ ⊗[ℝ] LieAlgebra.Symplectic.sp (Fin r) ℝ
local notation "S" => originalGradedLevi k (c ∘ (zeroFirstProductAxes c).symm ∘ Sum.inr)
local notation "E" => zeroFactorProductLieEquiv c
local notation "Q" => centralContentParabolic n μ hμ hc
local notation "C₀" => originalLowestPositiveCartan r (centralContentFactorWeight μ)
  (centralContentFactorWeight_antitone μ hμ)
local notation "N₀" => positiveRootSubalgebra (C₀).h (C₀).positiveElement

include hc in
/-- The full character of the actual central symplectic tensor factor
is obtained by restricting the restored ambient parameter to its Cartan.
The tensor map must intertwine inclusion of this same central factor. -/
theorem centralContentFactor_hasInfinitesimalCharacter
    (Z : Representations (Q).leviPair) (ψ : Module.Dual ℂ (Q).C.h)
    (hZ : (Q).HasLeviInfinitesimalCharacter Z ψ)
    {V W : Type*} [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
    (d : g₀ →ₗ⁅ℂ⁆ Module.End ℂ V)
    (T : V ⊗[ℂ] W →ₗ[ℂ] Z.V) (hT : Function.Injective T)
    (hLie : ∀ (x : g₀) (v : V) (w : W), T (d x v ⊗ₜ[ℂ] w) =
      Z.action ((E) (x, 0)) (T (v ⊗ₜ[ℂ] w)))
    (w : W) (hw : w ≠ 0) :
    HasInfinitesimalCharacter d ((C₀).centralCharacter (zeroFactorFullParameter c (ψ + (Q).rhoU))) :=
  Retained.factor_character μ hμ centralContentValue centralContentValue_monotone centralContentValue_odd
    hc (centralContentFactorWeight μ) (centralContentFactorWeight_antitone μ hμ)
    (centralContentFactorWeight_site μ hμ) Z ψ hZ d T hT hLie w hw

end ClassicalFPP.SectionFour
