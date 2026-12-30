import ClassicalFPP.UnitaryMatrixCoordinates
import SharedGK.Modules.Basic

/-! Comparison at a fixed infinitesimal translation. -/
noncomputable section
open LieAlgebra Langlands.RealCoveringGroups Langlands.HarishChandra CategoryTheory
open WithConv HopfAlgebra
open scoped Classical TensorProduct ComplexConjugate
set_option autoImplicit false
set_option maxHeartbeats 730000
set_option maxRecDepth 3100
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace ClassicalFPP
open RationalComodule

attribute [local instance 100] LieRing.ofAssociativeRing
variable {A B g h : Type} [CommRing A] [HopfAlgebra ℝ A]
  [CommRing B] [HopfAlgebra ℝ B] [LieRing g] [LieAlgebra ℂ g]
  [LieRing h] [LieAlgebra ℂ h]
  {P : GKCoordinates (ℂ ⊗[ℝ] A) g} [P.Presentation]
  {Q : GKCoordinates (ℂ ⊗[ℝ] B) h} [Q.Presentation]
  {p q : ℕ} {F : UnitarySignatureContext P p q} {γ : PairConjugation Q}

namespace UnitaryMatrixCoordinates
variable (C : UnitaryMatrixCoordinates F)
  (f : h ≃ₗ⁅ℂ⁆ UnitaryMatrixLie p q) (u : ℝ) (d : UnitaryBlockDatum p q)
  (Y : Representations.{0} Q)

/-- A nonzero homomorphism for the translated Lie action at the
specified unitary block parameter. This condition makes no choice of
a covering group homomorphism, character or Hermitian form. -/
def HasLieComparison : Prop :=
  ∃ T : (F.representation d).V →ₗ[ℂ] Y.V, T ≠ 0 ∧
    ∀ x v, T ((F.representation d).action (C.lie.symm (f x)) v) +
      (-(u : ℂ) * (f x).trace) • T v = Y.action x (T v)

end UnitaryMatrixCoordinates

end ClassicalFPP
