import ClassicalFPP.CentralActionEigenspace

/-! The scalar action on a central eigenspace coefficient. -/

noncomputable section
open scoped TensorProduct

namespace ClassicalFPP.Representations

universe u
variable {B g : Type u} [CommRing B] [HopfAlgebra ℂ B]
  [LieRing g] [LieAlgebra ℂ g] {P : GKCoordinates B g} [P.Presentation]

/-- The original central element acts on its eigenspace coefficient
by the prescribed eigenvalue. -/
theorem centralActionEigenspace_self_action (X : Representations.{u} P) (H : g)
    (hc : ∀ x : g, ⁅H, x⁆ = 0)
    (hf : P.adjoint.coact H = H ⊗ₜ[ℂ] (1 : B)) (z : ℂ)
    (v : (centralActionEigenspace X H hc hf z).asGK.V) :
    (centralActionEigenspace X H hc hf z).asGK.action H v = z • v := by
  apply Subtype.ext
  exact (OrdinaryInduction.mem_fixedActionEigenspace X H hf z v.val).mp v.property

end ClassicalFPP.Representations
