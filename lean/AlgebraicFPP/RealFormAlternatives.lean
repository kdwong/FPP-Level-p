import SharedGK.Modules.Basic
import AlgebraicFPP.MatrixAlternatives
import AlgebraicFPP.ClassicalComplexification
import AlgebraicFPP.Main

noncomputable section
open LieAlgebra Matrix Langlands.RealCoveringGroups Langlands.LinearAlgebraicGroups
open scoped Classical TensorProduct
set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 680000
set_option maxRecDepth 3200
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.ABPTV
attribute [local instance 100] LieRing.ofAssociativeRing
open SectionSix SectionNine

namespace Complexification

/-- The four classical families of irreducible root systems, in ranks
for which the Dynkin symbol is unique. -/
def ClassicalRootSystem (l : Type) [LieRing l] [LieAlgebra ℂ l] [FiniteDimensional ℂ l] : Prop :=
  (∃ r, 1 ≤ r ∧ HasType l (.A r)) ∨
  (∃ r, 2 ≤ r ∧ HasType l (.B r)) ∨
  (∃ r, 3 ≤ r ∧ HasType l (.C r)) ∨
  (∃ r, 4 ≤ r ∧ HasType l (.D r))

variable {g : Type} [LieRing g] [LieAlgebra ℝ g] [FiniteDimensional ℝ g]
  [IsSimple ℝ g] [IsKilling ℂ (ℂ ⊗[ℝ] g)]

/-- The real classification used in §10, stated solely in terms of the
Lie algebra, a Cartan involution and a classical root system. -/
def RealFormClassification : Prop :=
  ∀ {g : Type} [LieRing g] [LieAlgebra ℝ g] [FiniteDimensional ℝ g]
    [IsSimple ℝ g] [IsKilling ℂ (ℂ ⊗[ℝ] g)]
    {A : Type} [CommRing A] [HopfAlgebra ℝ A] (P : CartanPair A g),
    IsSimple ℂ (ℂ ⊗[ℝ] g) →
    ∀ (l : Type) [LieRing l] [LieAlgebra ℂ l] [FiniteDimensional ℂ l] [IsSimple ℂ l],
    ClassicalRootSystem l → ((ℂ ⊗[ℝ] g) ≃ₗ⁅ℂ⁆ l) → MatrixAlternatives P

/-- An algebra simple over the reals either is the underlying real
algebra of a simple complex algebra or has one of the real matrix forms. -/
theorem real_or_complex (hforms : RealFormClassification)
    (hc : HasClassicalComplexLieAlgebra (ℂ ⊗[ℝ] g))
    {A : Type} [CommRing A] [HopfAlgebra ℝ A] (P : CartanPair A g) :
    MatrixAlternatives P ∨
      ∃ J : LieIdeal ℂ (ℂ ⊗[ℝ] g), IsAtom J ∧ IsSimple ℂ J ∧
        ClassicalRootSystem J ∧ Nonempty (g ≃ₗ⁅ℝ⁆ RestrictScalars ℝ ℂ J) := by
  obtain ⟨J,hJ,hS,h,hT⟩ := classical_alternatives hc
  letI := hS
  rcases h with ⟨hs,⟨e⟩⟩|he
  · exact Or.inl (hforms P hs J hT e)
  · exact Or.inr ⟨J,hJ,hS,hT,he⟩

end Complexification
end ClassicalFPP.ABPTV
