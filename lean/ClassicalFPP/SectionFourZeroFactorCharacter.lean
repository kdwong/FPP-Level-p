import ClassicalFPP.SectionFourZeroFactorRho
import ClassicalFPP.SectionFourPositiveFactorCharacter
import ClassicalFPP.SectionFourTensorFactorCharacter

/-! The full character of the same actual residual symplectic factor. -/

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

variable (n : ℕ) (μ : Fin n → ℤ) (hμ : Antitone μ) (hc : signedContent μ ≠ 0)
local notation "c" => signedContent μ
local notation "r" => (contentLevelIndexSet (c) 0).card
local notation "p" => (nonzeroContentIndexSet (c)).card
local notation "g₀" => ℂ ⊗[ℝ] LieAlgebra.Symplectic.sp (Fin r) ℝ
local notation "e" => zeroFirstProductAxes (c)
local notation "S" => originalGradedLevi p ((c) ∘ (e).symm ∘ Sum.inr)
local notation "E" => zeroFactorProductLieEquiv (c)
local notation "Q" => originalContentParabolic n μ hμ hc
local notation "ν" => zeroContentFibreWeight μ
local notation "C₀" => originalLowestPositiveCartan r (ν) (zeroContentFibreWeight_antitone μ hμ)

/-- Restriction of the genuine full Levi character through the actual
injective tensor realization gives the full character of the same zero
factor, without an additional local parameter assertion. -/
theorem originalContent_zeroFactor_hasInfinitesimalCharacter
    (Z : Representations (Q).leviPair) (ψ : Module.Dual ℂ (Q).C.h)
    (hZ : (Q).HasLeviInfinitesimalCharacter Z ψ)
    {V W : Type*} [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
    (d : g₀ →ₗ⁅ℂ⁆ Module.End ℂ V)
    (T : V ⊗[ℂ] W →ₗ[ℂ] Z.V) (hT : Function.Injective T)
    (hLie : ∀ (x : g₀) (v : V) (w : W), T (d x v ⊗ₜ[ℂ] w) =
      Z.action ((E) (x, 0)) (T (v ⊗ₜ[ℂ] w)))
    (w : W) (hw : w ≠ 0) :
    HasInfinitesimalCharacter d ((C₀).centralCharacter (zeroFactorFullParameter (c) ψ)) := by
  let eL : (g₀ × S) ≃ₗ⁅ℂ⁆ (Q).l := E
  let f := eL.toLieHom.comp (LieHom.inl ℂ g₀ S)
  have hχ : HasInfinitesimalCharacter (Z.action.comp f)
      ((C₀).centralCharacter (zeroFactorFullParameter (c) ψ)) :=
    positiveFactor_hasInfinitesimalCharacter (Q) (C₀) eL (zeroFactorCartanInclusion (c))
      (zeroFactorCartanInclusion_square (c)) (zeroFactor_positive_inclusion μ hμ hc)
      (zeroFactor_rhoL μ hμ hc) Z ψ hZ
  exact tensorFactor_hasInfinitesimalCharacter d (Z.action.comp f) T hT hLie w hw _ hχ

end ClassicalFPP.SectionFour
