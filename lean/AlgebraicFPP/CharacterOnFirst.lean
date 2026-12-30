import ClassicalFPP.CanonicalProductPairTensor
import SharedGK.CharacterTwists.InverseCharacter

/-! Characters of a single factor in the product of algebraic pairs. -/
noncomputable section
open CategoryTheory LieAlgebra Langlands.RealCoveringGroups WithConv Matrix
open scoped Classical TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 790000
set_option maxRecDepth 3200
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace ClassicalFPP
namespace PairCharacter
open RationalComodule SectionFour TauCeti.Comodule
attribute [local instance 100] LieRing.ofAssociativeRing
variable {A : Type} [CommRing A] [HopfAlgebra ℝ A]
  {E : Type} [CommRing E] [HopfAlgebra ℝ E]
  {g h : Type} [LieRing g] [LieAlgebra ℂ g] [LieRing h] [LieAlgebra ℂ h]
  {P : GKCoordinates (ℂ ⊗[ℝ] A) g} (η : PairCharacter P) (S : GKCoordinates (ℂ ⊗[ℝ] E) h)

local notation "J" => ℂ ⊗[ℝ] (A ⊗[ℝ] E)
local notation "i" => productCoordinateInl A E

/-- Pull a character back along the first projection. -/
def onFirst : PairCharacter (B := J) (productPairCoordinates P S) where
  value := ⟨(i) η.value.val,η.value.isGroupLikeElem_val.map (i)⟩
  differential := η.differential.comp (LieHom.fst ℂ g h)
  adjoint z := by
    let d := corestrictRationalComodule (C := ℂ ⊗[ℝ] A) (D := J) (i).toCoalgHom P.adjoint
    let e := corestrictRationalComodule (C := ℂ ⊗[ℝ] E) (D := J) (productCoordinateInr A E).toCoalgHom S.adjoint
    letI := d
    letI := product d e
    have hfst : (LinearMap.fst ℂ g h).rTensor (J) ((productPairCoordinates P S).adjoint.coact z) =
        (i).toCoalgHom.toLinearMap.lTensor g (P.adjoint.coact z.1) :=
      (productFst d e).map_coact_apply z
    change (η.differential.toLinearMap.comp (LinearMap.fst ℂ g h)).rTensor (J)
      ((productPairCoordinates P S).adjoint.coact z) = η.differential z.1 ⊗ₜ[ℂ] (1 : J)
    rw [LinearMap.rTensor_comp_apply,hfst,← LinearMap.lTensor_rTensor_comm,η.adjoint,
      LinearMap.lTensor_tmul]
    exact congrArg (fun u ↦ η.differential z.1 ⊗ₜ[ℂ] u) (map_one (i))
  tangent D := by
    change η.differential (P.inclusion (coordinateTangentMap
      (A := ℂ ⊗[ℝ] A) (B := J) (i) D)) = _
    rw [η.tangent,coordinateTangentMap_functional]
    rfl

theorem inverse_onFirst_apply (x : g × h) :
    (inversePairCharacter (η.onFirst S)).differential x = -η.differential x.1 := rfl

end PairCharacter

end ClassicalFPP
