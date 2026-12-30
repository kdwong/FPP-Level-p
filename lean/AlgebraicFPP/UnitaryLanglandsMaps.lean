import AlgebraicFPP.UnitaryAngularLine
import AlgebraicFPP.UnitaryLeviCharacter

/-! The ordinary principal series question for a product of unitary blocks. -/
noncomputable section
open CategoryTheory LieAlgebra Langlands.RealCoveringGroups WithConv Matrix
open scoped Classical TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 790000
set_option maxRecDepth 3200
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace ClassicalFPP
namespace UnitaryMatrixCoordinates
open SectionFour RationalComodule Representations
attribute [local instance 100] LieRing.ofAssociativeRing

variable {A g : Type} [CommRing A] [HopfAlgebra ℝ A] [LieRing g] [LieAlgebra ℂ g]
  {P : GKCoordinates (ℂ ⊗[ℝ] A) g} [R : P.Presentation] {p q : ℕ}
  {F : UnitarySignatureContext P p q} {C : UnitaryMatrixCoordinates F}

/-- The ordinary minimal principal series assertion for the unitary
block Levi. For a simple Lie module with the specified scalar compact
type and labelled central characters one requires a nonzero map from
the principal series, up to a common translation by the trace. -/
def BlockLanglandsMaps (C : UnitaryMatrixCoordinates F) : Prop :=
  ∀ {d : UnitaryBlockDatum p q}, d.IsValid →
    ∀ {B D : Type} [CommRing B] [HopfAlgebra ℂ B] [CommRing D] [HopfAlgebra ℂ D]
      (Q : C.BlockInductionCoordinates d B D) (u : ℝ)
      {V : Type} [AddCommGroup V] [Module ℂ V] (ρ : Q.levi →ₗ⁅ℂ⁆ Module.End ℂ V),
      (∀ N : Submodule ℂ V, (∀ x v, v ∈ N → ρ x v ∈ N) → N = ⊥ ∨ N = ⊤) →
      Q.HasAngularLine u ρ → Q.HasBlockCharacter u ρ →
      ∃ Z : Representations.{0} Q.leviPair, Q.IsPrincipalSeries Z ∧
        ∃ f : Z.V →ₗ[ℂ] V, f ≠ 0 ∧
          ∀ x v, f (Z.action x v) + (-(u : ℂ) * (C.lie x.val).trace) • f v = ρ x (f v)

end UnitaryMatrixCoordinates

end ClassicalFPP
