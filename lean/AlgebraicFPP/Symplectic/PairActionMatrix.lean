import ClassicalFPP.PairTensor

/-! The adjoint action in the matrices of an algebraic representation. -/

noncomputable section
open Matrix LieAlgebra WithConv TauCeti.Comodule
open ClassicalFPP.RationalComodule
open scoped TensorProduct ComplexConjugate Classical

set_option quotPrecheck false
set_option maxHeartbeats 1200000
set_option backward.isDefEq.respectTransparency true
set_option backward.isDefEq.respectTransparency.types true

namespace ClassicalFPP.SectionFour

attribute [local instance] LieRing.ofAssociativeRing

theorem pairModule_point_adjoint_matrix
    {A G I : Type*} [CommRing A] [HopfAlgebra ℂ A]
    [LieRing G] [LieAlgebra ℂ G] {P : GKCoordinates A G} [P.Presentation]
    (X : Representations P) [Fintype I] [DecidableEq I] (b : Module.Basis I ℂ X.V)
    (k : WithConv (A →ₐ[ℂ] ℂ)) (Y : G) :
    LinearMap.toMatrix b b (X.action (atPoint k.ofConv P.adjoint Y)) =
      LinearMap.toMatrix b b (atPoint k.ofConv X.coaction) * LinearMap.toMatrix b b (X.action Y) *
        LinearMap.toMatrix b b (atPoint (k⁻¹).ofConv X.coaction) := by
  rw [← LinearMap.toMatrix_mul, ← LinearMap.toMatrix_mul]
  congr 1
  apply LinearMap.ext
  intro v
  change X.action (atPoint k.ofConv P.adjoint Y) v =
    atPoint k.ofConv X.coaction (X.action Y (atPoint (k⁻¹).ofConv X.coaction v))
  rw [X.atPoint_action, ← atPoint_convMul, mul_inv_cancel, atPoint_convOne]

end ClassicalFPP.SectionFour
