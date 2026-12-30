import ClassicalFPP.PairCharacterLine
import ClassicalFPP.OrdinaryCharacterDescent
import ClassicalFPP.OrdinaryLineLift

/-! The line with a specified normalized exponent before twisting by a split parameter. -/
noncomputable section
open CategoryTheory Langlands.HarishChandra Langlands.RealCoveringGroups
open scoped TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 760000
set_option maxRecDepth 2600
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace ClassicalFPP
open RationalComodule
attribute [local instance 100] LieRing.ofAssociativeRing

namespace OrdinaryInduction.NormalizedData
open LieAlgebra SectionFour
variable {A B g l : Type} [CommRing A] [HopfAlgebra ℂ A]
  [CommRing B] [HopfAlgebra ℂ B] [LieRing g] [LieAlgebra ℂ g]
  [LieRing l] [LieAlgebra ℂ l]
  {P : GKCoordinates A g} [P.Presentation] {L : GKCoordinates B l} [L.Presentation]
  (N : NormalizedData P L)

local notation "q" => N.parabolicData.parabolic
local notation "π" => N.parabolicData.projection
local notation "Q" => N.parabolicData.parabolicPair

theorem exists_inducing_line (H : q)
    (hr : LinearMap.range N.parabolicData.radicalEmbedding = positiveAdjointSpace H.val)
    (hs : Function.Surjective N.parabolicData.projection) (α : PairCharacter (Q)) :
    ∃ γ : PairCharacter L, γ.value = α.value ∧
      ∀ Y : q, N.fixedExponent γ.line γ.coordinate Y = α.differential Y := by
  obtain ⟨γ,hv,hγ⟩ := N.exists_levi_character H hr hs α
  refine ⟨γ,hv,fun Y ↦ ?_⟩
  rw [fixedExponent,γ.line_action,γ.coordinate.apply_symm_apply,mul_one,hγ]

end OrdinaryInduction.NormalizedData
end ClassicalFPP
