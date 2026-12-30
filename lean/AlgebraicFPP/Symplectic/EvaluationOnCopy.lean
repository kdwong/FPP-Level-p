import SharedGK.Modules.Basic
import AlgebraicFPP.Symplectic.TensorEvaluation

noncomputable section
open Module TauCeti.Comodule
open scoped TensorProduct
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace ClassicalFPP.SectionFour
attribute [local instance 100] LieRing.ofAssociativeRing
variable {A g M U V : Type} [CommRing A] [HopfAlgebra ℂ A]
  [LieRing g] [LieAlgebra ℂ g] {P : GKCoordinates A g} [P.Presentation]
  [AddCommGroup M] [Module ℂ M] [AddCommGroup U] [Module ℂ U]
  [AddCommGroup V] [Module ℂ V] (c : TauCeti.Comodule ℂ A U)
  (j : M →ₗ[ℂ] g) (X : Representations.{0} P) (ε : Dual ℂ X.V)
  (f : letI := c; letI := X.coaction; Hom ℂ A U X.V)

def evaluationOnCopy : Dual ℂ (M ⊗[ℂ] U) :=
  letI := c
  letI := X.coaction
  evaluatedActionTensor j X.action.toLinearMap ε f.toLinearMap

theorem evaluationOnCopy_tmul (B : M) (u : U) :
    letI := c
    letI := X.coaction
    evaluationOnCopy c j X ε f (B ⊗ₜ[ℂ] u) = ε (X.action (j B) (f u)) := rfl

theorem evaluationOnCopy_sub
    (Y : Representations.{0} P) (ε' : Dual ℂ Y.V)
    (f' : letI := c; letI := Y.coaction; Hom ℂ A U Y.V)
    (ζ : Dual ℂ g) (t : Dual ℂ M) (q : Dual ℂ V)
    (I : U →ₗ[ℂ] V) (a b : ℂ)
    (he : letI := c; letI := X.coaction; ∀ u, ε (f u) = q (I u))
    (hζ : ∀ B, ζ (j B) = b * t B)
    (h : letI := c; letI := X.coaction; letI := Y.coaction
         ∀ D u, ε' (Y.action D (f' u)) - ε (X.action D (f u)) = (a * ζ D) • ε (f u)) :
    evaluationOnCopy c j Y ε' f' - evaluationOnCopy c j X ε f =
      (a * b) • (TensorProduct.dualDistrib ℂ M V (t ⊗ₜ[ℂ] q)).comp
        (TensorProduct.map LinearMap.id I) := by
  letI := c
  letI := X.coaction
  letI := Y.coaction
  exact evaluatedActionTensor_sub j X.action.toLinearMap ε f.toLinearMap
    Y.action.toLinearMap ε' f'.toLinearMap ζ t q I a b he hζ h

end ClassicalFPP.SectionFour
