import AlgebraicFPP.UnitaryRowSupport
import AlgebraicFPP.UnitaryLowestGrade

/-! Extremal operators in the ambient enveloping algebra. -/
noncomputable section
open CategoryTheory LieAlgebra Langlands.RealCoveringGroups WithConv Matrix
open scoped Classical TensorProduct
set_option quotPrecheck false
set_option autoImplicit false
set_option maxHeartbeats 1401000
set_option maxRecDepth 3200
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace ClassicalFPP
namespace UnitaryMatrixCoordinates
open SectionFour RationalComodule Representations UnitarySection
attribute [local instance 100] LieRing.ofAssociativeRing

variable {A g : Type} [CommRing A] [HopfAlgebra ℝ A] [LieRing g] [LieAlgebra ℂ g]
  {P : GKCoordinates (ℂ ⊗[ℝ] A) g} [R : P.Presentation] {p q : ℕ}
  {F : UnitarySignatureContext P p q} (C : UnitaryMatrixCoordinates F)

local notation "Uₐ" => UniversalEnvelopingAlgebra ℂ g
local notation "ιₐ" => UniversalEnvelopingAlgebra.ι ℂ (L := g)
local notation "I" => Fin (p+q)

/-- The adjoint weight of the operator is the indicated difference.
In each compact root direction one of the opposite commutators vanishes. -/
def ExtremalOperator (μ ν : UnitaryWeight p q) (a : Uₐ) : Prop :=
  (∀ z : (I) → ℂ, ⁅ιₐ (C.lie.symm (diagonal z)),a⁆ =
    ((∑ i, ν.matrixEntry i * z i) - ∑ i, μ.matrixEntry i * z i) • a) ∧
  ∀ i j : I, i ≠ j → UnitarySection.row p q i = UnitarySection.row p q j →
    ⁅ιₐ (C.lie.symm (single i j 1)),a⁆ = 0 ∨ ⁅ιₐ (C.lie.symm (single j i 1)),a⁆ = 0

end UnitaryMatrixCoordinates

end ClassicalFPP
