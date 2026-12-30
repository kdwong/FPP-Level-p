import AlgebraicFPP.ParabolicNegativeGrading
import AlgebraicFPP.NegativeMatrixBasis

/-! A diagonal matrix grading on a general linear pair. -/
noncomputable section
open CategoryTheory
open scoped TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 490000
set_option maxRecDepth 3100
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace ClassicalFPP
open Representations

variable {A B g h : Type} [CommRing A] [HopfAlgebra ℂ A] [CommRing B] [HopfAlgebra ℂ B]
  [LieRing g] [LieAlgebra ℂ g] [LieRing h] [LieAlgebra ℂ h]
namespace InductionStage
open NegativeMatrixEntries
attribute [local instance 100] LieRing.ofAssociativeRing
variable {P : GKCoordinates A g} [R : P.Presentation] (I : InductionStage P B)

/-- The strictly negative entries give the opposite radical when the
parabolic is defined by the degrees of the matrix units. -/
def matrixGrading {ι : Type} [Fintype ι] [DecidableEq ι]
    (ρ : g ≃ₗ⁅ℂ⁆ Matrix ι ι ℂ) (a : ι → ℝ)
    (hp : ∀ x, x ∈ I.parabolic ↔ ∀ i j, a i < a j → ρ x i j = 0)
    (z : I.parabolic) (hz : ρ z.val = Matrix.diagonal (fun i ↦ (a i : ℂ)))
    (D : AlgebraicGroupLieAlgebra ℂ B) (ht : I.ambientPair.inclusion D = z.val) :
    I.NegativeGrading where
  complement := (NegativeMatrixEntries.insert ρ a).range
  disjoint := NegativeMatrixEntries.complementary ρ a I.parabolic.toSubmodule hp
  index := Slot a
  basis := NegativeMatrixEntries.basis ρ a
  weight u := (a u.val.1 : ℂ) - (a u.val.2 : ℂ)
  grading := z
  eigen := NegativeMatrixEntries.eigen ρ a z.val hz
  negative u := by
    rw [Complex.sub_re,Complex.ofReal_re,Complex.ofReal_re]
    exact sub_neg.mpr u.property
  tangent := D
  compact := ht

end InductionStage

end ClassicalFPP
