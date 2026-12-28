import ClassicalFPP.ExteriorLieAction
import ClassicalFPP.ExteriorTangent
import ClassicalFPP.PairTensor

noncomputable section

open CategoryTheory TauCeti.Comodule ClassicalFPP.RationalComodule ClassicalFPP.LieCochain
open scoped TensorProduct

namespace ClassicalFPP.Representations

attribute [local instance 100] LieRing.ofAssociativeRing

variable {A g : Type*} [CommRing A] [HopfAlgebra ℂ A]
  [LieRing g] [LieAlgebra ℂ g] {P : GKCoordinates A g} [R : P.Presentation]
  (hA : AlgebraicPointsSeparate A) (W : Representations P)

set_option backward.isDefEq.respectTransparency false in
/-- Exterior powers with the induced Lie action and rational coaction. -/
def exteriorPowerModule (n : ℕ) : Representations P :=
  Representations.ofCoefficients (ModuleCat.of ℂ (⋀[ℂ]^n W.V)) ((exteriorActionLieHom n).comp W.action)
    (exteriorPowerComodule W.coaction n) <| by
    refine (GKCoordinates.compatible_iff _ _ _).mpr ⟨?_, ?_⟩
    · intro D
      change exteriorAction (W.action (P.inclusion D)) n = _
      rw [W.differential]
      exact (differential_exteriorPower W.coaction D n).symm
    · let _ := P.adjoint
      let _ := exteriorPowerComodule W.coaction n
      let _ := tensor ℂ A g (⋀[ℂ]^n W.V)
      let F := TensorProduct.lift ((exteriorActionLieHom n).comp W.action).toLinearMap
      refine ⟨⟨F, ?_⟩, rfl⟩
      apply colinear_of_algebraicPoints hA
      intro p z
      have h : F.comp (atPoint p (tensor ℂ A g (⋀[ℂ]^n W.V))) =
          (atPoint p (exteriorPowerComodule W.coaction n)).comp F := by
        apply TensorProduct.ext'
        intro x v
        simp only [LinearMap.comp_apply, atPoint_tensor p P.adjoint (exteriorPowerComodule W.coaction n),
          exteriorPower_atPoint, F, TensorProduct.lift.tmul]
        exact (exteriorAction_natural _ _ _ (W.atPoint_action p x) n v).symm
      exact LinearMap.congr_fun h z

@[simp] theorem exteriorPowerModule_coaction (n : ℕ) :
    (exteriorPowerModule hA W n).coaction = exteriorPowerComodule W.coaction n :=
  R.action_injective (Representations.action_coaction (exteriorPowerModule hA W n))

end ClassicalFPP.Representations
