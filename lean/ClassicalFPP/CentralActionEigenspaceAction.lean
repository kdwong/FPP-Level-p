import ClassicalFPP.CentralActionEigenspace

/-! The scalar action on a central eigenspace coefficient. -/

noncomputable section
open scoped TensorProduct

namespace ClassicalFPP.GKModule

universe u
variable {B g : Type u} [CommRing B] [HopfAlgebra ℂ B]
  [LieRing g] [LieAlgebra ℂ g] {P : PairCoordinates B g}

/-- The original central element acts on its eigenspace coefficient
by the prescribed eigenvalue. -/
theorem centralActionEigenspace_self_action (X : GKModule.{u} P) (H : g)
    (hc : ∀ x : g, ⁅H, x⁆ = 0)
    (hf : P.adjoint.coact H = H ⊗ₜ[ℂ] (1 : B)) (z : ℂ)
    (v : (centralActionEigenspace X H hc hf z).asGKModule.V) :
    (centralActionEigenspace X H hc hf z).asGKModule.action H v = z • v := by
  apply Subtype.ext
  exact (OrdinaryInduction.mem_fixedActionEigenspace X H hf z v.val).mp v.property

end ClassicalFPP.GKModule
