import ClassicalFPP.RationalFixedAdjointEigenspace

/-! Simultaneous eigenspaces of two rationally fixed adjoint elements. -/

noncomputable section
open LieAlgebra TauCeti.Comodule
open scoped TensorProduct

namespace ClassicalFPP.RationalComodule

variable {B g : Type*} [CommRing B] [HopfAlgebra ℂ B]
  [LieRing g] [LieAlgebra ℂ g]

/-- The simultaneous adjoint eigenspace of two rationally fixed vectors
carries the restricted rational coaction. -/
def fixedAdjointJointEigenspace (c : TauCeti.Comodule ℂ B g)
    (hbr : EnvelopingCoaction.PreservesBracket c)
    (Y Z : g)
    (hY : c.coact Y = Y ⊗ₜ[ℂ] (1 : B))
    (hZ : c.coact Z = Z ⊗ₜ[ℂ] (1 : B)) (a b : ℂ) :
    letI := c
    TauCeti.Subcomodule ℂ B g := by
  letI := c
  let f := fixedAdjointShiftHom c hbr Y hY a
  let k := fixedAdjointShiftHom c hbr Z hZ b
  letI := product c c
  exact kernel (productLift c c f k)

theorem fixedAdjointJointEigenspace_toSubmodule (c : TauCeti.Comodule ℂ B g)
    (hbr : EnvelopingCoaction.PreservesBracket c)
    (Y Z : g)
    (hY : c.coact Y = Y ⊗ₜ[ℂ] (1 : B))
    (hZ : c.coact Z = Z ⊗ₜ[ℂ] (1 : B)) (a b : ℂ) :
    letI := c
    (fixedAdjointJointEigenspace c hbr Y Z hY hZ a b).toSubmodule =
      (LieAlgebra.ad ℂ g Y).eigenspace a ⊓
        (LieAlgebra.ad ℂ g Z).eigenspace b := by
  letI := c
  ext x
  simp only [fixedAdjointJointEigenspace, kernel_toSubmodule,
    LinearMap.mem_ker, Submodule.mem_inf, Module.End.mem_eigenspace_iff]
  change (⁅Y, x⁆ - a • x, ⁅Z, x⁆ - b • x) = 0 ↔
    ⁅Y, x⁆ = a • x ∧ ⁅Z, x⁆ = b • x
  simp only [Prod.mk_eq_zero, sub_eq_zero]

end ClassicalFPP.RationalComodule
