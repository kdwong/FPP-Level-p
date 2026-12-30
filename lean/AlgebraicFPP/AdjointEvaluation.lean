import SharedGK.Modules.Basic
import ClassicalFPP.SectionThreeAlgebraicCompactDerivatives
import ClassicalFPP.PairHermitianDual

/-! Regular functions from an invariant bilinear form and the adjoint action. -/
noncomputable section
open Representation CategoryTheory Langlands.HarishChandra Langlands.RealCoveringGroups
set_option autoImplicit false
set_option maxHeartbeats 620000
set_option maxRecDepth 2600
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace ClassicalFPP.ABPTV
attribute [local instance 100] LieRing.ofAssociativeRing

open WithConv RationalComodule TauCeti.Comodule Langlands.LinearAlgebraicGroups
open scoped ComplexConjugate
variable {A g : Type} [CommRing A] [HopfAlgebra ℂ A] [LieRing g] [LieAlgebra ℂ g]
  {P : GKCoordinates A g} [R : P.Presentation]
  (B : g →ₗ[ℂ] g →ₗ[ℂ] ℂ) (Z : g)

/-- The regular function whose value at `k` is `B X (Ad(k) Z)`. -/
def adjointEvaluation (P : GKCoordinates A g) [S : P.Presentation] : g →ₗ[ℂ] A := by
  letI := P.adjoint
  exact
    { toFun := fun X ↦ matrixCoefficient (C := A) (B X) Z
      map_add' := fun X Y ↦ by
        apply S.separates
        intro p
        change (toConv p).ofConv _ = (toConv p).ofConv _
        rw [map_add,map_add,matrixCoefficient_atPoint P.adjoint,
          matrixCoefficient_atPoint P.adjoint,matrixCoefficient_atPoint P.adjoint,
          LinearMap.add_apply]
      map_smul' := fun a X ↦ by
        apply S.separates
        intro p
        change (toConv p).ofConv _ = (toConv p).ofConv _
        rw [map_smul,RingHom.id_apply,map_smul,matrixCoefficient_atPoint P.adjoint,
          matrixCoefficient_atPoint P.adjoint,LinearMap.smul_apply] }

theorem adjointEvaluation_apply (P : GKCoordinates A g) [S : P.Presentation]
    (k : WithConv (A →ₐ[ℂ] ℂ)) (X : g) :
    k.ofConv (adjointEvaluation B Z P X) = B X (atPoint k.ofConv P.adjoint Z) :=
  matrixCoefficient_atPoint P.adjoint k (B X) Z

variable (hB : ∀ D X Y : g, B ⁅D,X⁆ Y = -B X ⁅D,Y⁆)

include R hB in
theorem adjointEvaluation_derivative
    (D : AlgebraicGroupLieAlgebra ℂ A) (X : g) :
    compactLeftDifferential D (adjointEvaluation B Z P X) =
      -adjointEvaluation B Z P ⁅P.inclusion D,X⁆ := by
  letI := P.adjoint
  apply R.separates
  intro p
  change p (compactLeftDifferential D (matrixCoefficient (C := A) (B X) Z)) = _
  rw [compactLeftDifferential_matrixCoefficient P.adjoint,map_neg]
  let k := toConv p
  change k.ofConv _ = -k.ofConv _
  have he (Y : g) : RationalComodule.lieAction g D Y = ⁅P.inclusion D,Y⁆ :=
    R.adjoint_differential D Y
  rw [matrixCoefficient_atPoint P.adjoint,adjointEvaluation_apply,LinearMap.comp_apply,
    he,hB,neg_neg]

end ClassicalFPP.ABPTV
