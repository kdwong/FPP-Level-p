import ClassicalFPP.CentralActionEigenspace

/-! The scalar action on a central eigenspace coefficient. -/

noncomputable section
open scoped TensorProduct

namespace ClassicalFPP.PairModule

universe u
variable {B g : Type u} [CommRing B] [HopfAlgebra ℂ B]
  [LieRing g] [LieAlgebra ℂ g] {P : AlgebraicPair B g}

/-- The original central element acts on its eigenspace coefficient
by the prescribed eigenvalue. -/
theorem centralActionEigenspace_self_action (X : PairModule.{u} P) (H : g)
    (hc : ∀ x : g, ⁅H, x⁆ = 0)
    (hf : P.adjoint.coact H = H ⊗ₜ[ℂ] (1 : B)) (z : ℂ)
    (v : (centralActionEigenspace X H hc hf z).asPairModule.V) :
    (centralActionEigenspace X H hc hf z).asPairModule.action H v = z • v := by
  apply Subtype.ext
  exact (OrdinaryInduction.mem_fixedActionEigenspace X H hf z v.val).mp v.property

end ClassicalFPP.PairModule
