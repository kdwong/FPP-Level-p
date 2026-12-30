import ClassicalFPP.RationalFixedLieAction
import ClassicalFPP.PairSubquotients

/-! Eigenspaces of rationally fixed central elements in a pair representation. -/

noncomputable section
open LieAlgebra
open scoped TensorProduct

set_option autoImplicit false
set_option maxHeartbeats 500000

namespace ClassicalFPP.Representations

attribute [local instance] LieRing.ofAssociativeRing

universe u
variable {B g : Type u} [CommRing B] [HopfAlgebra ℂ B]
  [LieRing g] [LieAlgebra ℂ g] {P : GKCoordinates B g} [P.Presentation]

/-- A rationally fixed central element has eigenspaces stable under both
the Lie action and the full rational compact action. -/
def centralActionEigenspace (X : Representations P) (H : g)
    (hc : ∀ x : g, ⁅H, x⁆ = 0)
    (hf : P.adjoint.coact H = H ⊗ₜ[ℂ] (1 : B)) (z : ℂ) : X.StableSubmodule := by
  letI := X.coaction
  let E := OrdinaryInduction.fixedActionEigenspace X H hf z
  refine ⟨E, ?_⟩
  intro x v hv
  have h (w : X.V) := OrdinaryInduction.mem_fixedActionEigenspace X H hf z w
  apply (h _).mpr
  have he := LinearMap.congr_fun (X.action.map_lie H x) v
  rw [hc, map_zero] at he
  change 0 = X.action H (X.action x v) - X.action x (X.action H v) at he
  rw [← (sub_eq_zero.mp he.symm).symm, (h v).mp hv, map_smul]

end ClassicalFPP.Representations
