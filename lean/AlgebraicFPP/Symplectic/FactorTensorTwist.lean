import SharedGK.Modules.Basic
import AlgebraicFPP.Symplectic.FactorTensorEquiv
import AlgebraicFPP.Symplectic.ProductCharacterRestriction
import AlgebraicFPP.CharacterOnFirst

/-! Separate a common scalar twist into its two restrictions.
Only the first restriction enters the unitary principal series. -/

noncomputable section
open ClassicalFPP.RationalComodule
open scoped TensorProduct
set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 710000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types true
namespace ClassicalFPP.SectionFour.HermitianLeviTensorFactors
attribute [local instance 100] LieRing.ofAssociativeRing

variable {A A₁ A₂ g g₁ g₂ : Type}
  [CommRing A] [HopfAlgebra ℝ A]
  [CommRing A₁] [HopfAlgebra ℝ A₁]
  [CommRing A₂] [HopfAlgebra ℝ A₂]
  [LieRing g] [LieAlgebra ℂ g]
  [LieRing g₁] [LieAlgebra ℂ g₁]
  [LieRing g₂] [LieAlgebra ℂ g₂]
  {P : GKCoordinates (ℂ ⊗[ℝ] A) g} [P.Presentation]
  {P₁ : GKCoordinates (ℂ ⊗[ℝ] A₁) g₁} [P₁.Presentation]
  {P₂ : GKCoordinates (ℂ ⊗[ℝ] A₂) g₂} [P₂.Presentation]
  {Γ : PairConjugation P} {Γ₁ : PairConjugation P₁} {Γ₂ : PairConjugation P₂}
  {φ : (ℂ ⊗[ℝ] A) →ₗc[ℂ] (ℂ ⊗[ℝ] (A₁ ⊗[ℝ] A₂))}
  {j : g₁ × g₂ →ₗ⁅ℂ⁆ g} {Z : Representations.{0} P}
local notation "hK" => (inferInstance : (productPairCoordinates P₁ P₂).Presentation).separates

theorem second_twist (Y : Representations.{0} P₁) (W : Representations.{0} P₂)
    (θ : PairCharacter P₂) (z : g₁ × g₂) (v : Y.V ⊗[ℂ] W.V) :
    (productPairTensor P₁ P₂ (hK) Y (pairCharacterTwist θ W)).action z v =
      (show Y.V ⊗[ℂ] W.V from (productPairTensor P₁ P₂ (hK) Y W).action z v) +
        θ.differential z.2 • v := by
  induction v using TensorProduct.induction_on with
  | zero =>
    have hL := ((productPairTensor P₁ P₂ (hK) Y (pairCharacterTwist θ W)).action z).map_zero
    have hR := ((productPairTensor P₁ P₂ (hK) Y W).action z).map_zero
    exact hL.trans (by rw [hR, smul_zero, zero_add])
  | add u v hu hv =>
    simp only [map_add,smul_add,hu,hv]
    abel
  | tmul v w =>
    rw [productPairTensor_action_tmul,productPairTensor_action_tmul,
      pairCharacterTwist_action,TensorProduct.tmul_add,TensorProduct.tmul_smul,add_assoc]

variable (χ : PairCharacter P)
  (T : HermitianLeviTensorFactors P P₁ P₂ Γ Γ₁ Γ₂ φ j (pairCharacterTwist χ Z))

theorem first_action (η : PairCharacter P₁) (θ : PairCharacter P₂)
    (he : ∀ z, χ.differential (j z) = -η.differential z.1 - θ.differential z.2)
    (z : g₁ × g₂) (v : Z.V) :
    T.intertwiner.symm (Z.action (j z) v) +
        (inversePairCharacter (η.onFirst P₂)).differential z • T.intertwiner.symm v =
      (productPairTensor P₁ P₂ (hK) T.Y (pairCharacterTwist θ T.W)).action z
        (T.intertwiner.symm v) := by
  rw [second_twist,← T.intertwiner_action z v,pairCharacterTwist_action,map_add,map_smul,he,
    PairCharacter.inverse_onFirst_apply,sub_smul,add_assoc,sub_add_cancel]

end ClassicalFPP.SectionFour.HermitianLeviTensorFactors

namespace ClassicalFPP.PairCharacter
open SectionFour

variable {A A₁ A₂ g g₁ g₂ : Type}
  [CommRing A] [HopfAlgebra ℝ A]
  [CommRing A₁] [HopfAlgebra ℝ A₁]
  [CommRing A₂] [HopfAlgebra ℝ A₂]
  [LieRing g] [LieAlgebra ℂ g]
  [LieRing g₁] [LieAlgebra ℂ g₁]
  [LieRing g₂] [LieAlgebra ℂ g₂]
  {P : GKCoordinates (ℂ ⊗[ℝ] A) g} [P.Presentation]
  {P₁ : GKCoordinates (ℂ ⊗[ℝ] A₁) g₁} [P₁.Presentation]
  {P₂ : GKCoordinates (ℂ ⊗[ℝ] A₂) g₂} [P₂.Presentation]

variable (χ : PairCharacter P) (F : AlgebraicCover (A := ℂ ⊗[ℝ] A) (B := ℂ ⊗[ℝ] (A₁ ⊗[ℝ] A₂))
    P (productPairCoordinates P₁ P₂))

def inverseFirst : PairCharacter P₁ :=
  inversePairCharacter (firstFactor P₁ P₂ (χ.alongCover F))

def inverseSecond : PairCharacter P₂ :=
  inversePairCharacter (secondFactor P₁ P₂ (χ.alongCover F))

theorem split_twist (z : g₁ × g₂) : χ.differential (F.lie z) =
    -(χ.inverseFirst F).differential z.1 - (χ.inverseSecond F).differential z.2 := by
  change χ.differential (F.lie z) =
    -(-χ.differential (F.lie (z.1,0))) - (-χ.differential (F.lie (0,z.2)))
  rw [neg_neg,sub_neg_eq_add,← map_add,← map_add]
  simp

end ClassicalFPP.PairCharacter
