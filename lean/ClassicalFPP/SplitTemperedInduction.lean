import AlgebraicFPP.Symplectic.LocalDecomposition
import AlgebraicFPP.Symplectic.SplitUnitarity
import AlgebraicFPP.Symplectic.DiscreteFibre
import AlgebraicFPP.Symplectic.OrdinaryMultiplicity
import ClassicalFPP.SectionFourTrivialRelativeCompactSpan
import ClassicalFPP.UnitaryPairProjection
import ClassicalFPP.SplitDiscreteSeries
import ClassicalFPP.UnitaryPairDecomposition
import ClassicalFPP.ExternalOrdinaryInduction

/-! Normalized unitary induction in a split Levi. -/

noncomputable section

open CategoryTheory CategoryTheory.Limits LieAlgebra Langlands.RealCoveringGroups
open ClassicalFPP.RationalComodule
open scoped TensorProduct ComplexConjugate

set_option autoImplicit false
set_option quotPrecheck false
set_option cleanup.letToHave false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency true
set_option backward.isDefEq.respectTransparency.types true
set_option maxHeartbeats 1850000
set_option maxRecDepth 3000

namespace ClassicalFPP.SectionFour
open OrdinaryInduction
attribute [local instance 100] LieRing.ofAssociativeRing

private local instance (n : ℕ) : IsKilling ℝ (LieAlgebra.Symplectic.sp (Fin n) ℝ) := isKilling_sp
private local instance (n : ℕ) :
    IsKilling ℂ (ℂ ⊗[ℝ] LieAlgebra.Symplectic.sp (Fin n) ℝ) := isKilling_complexification

variable {n : ℕ}
local notation "Ax" => Fin n ⊕ Fin n
local notation "w" => splitDiagonalWeights (R := ℝ) («I» := Fin n)
local notation:max "B" a:arg => (ℂ ⊗[ℝ] lemma47SplitCompactCoordinate a)
local notation:max "r" a:arg => lemma47SplitCompactComplexRestriction a
local notation:max "l" a:arg => lemma47OriginalSplitLeviLie n a
local notation:max "p" a:arg => lemma47OriginalSplitParabolicLie n a
local notation:max "L" a:arg => lemma47SplitLeviPair a
local notation "P₀" => originalSymplecticCartanPair n

variable {C h : Type} [CommRing C] [HopfAlgebra ℂ C] [LieRing h] [LieAlgebra ℂ h]
  {Q : GKCoordinates C h} [Q.Presentation]

variable {d c : Fin n → ℝ} {M : NormalizedData (lemma47SplitLeviPair c) Q}
    {χ : PairCharacter M.parabolicData.parabolicPair} {Z : Representations.{0} Q}
    (hP : EnvelopingCoaction.PreservesBracket (lemma47SplitLeviPair c).adjoint)

/-- Evaluation at the identity embeds each compact multiplicity space
into that of the inducing fibre, since the relative parabolic and the
compact tangent algebra span the coarser Levi. -/
theorem RelativeSplitInduction.compactAdmissible
    (h : RelativeSplitInduction d c M χ Z) :
    ((M.parameterFunctor χ hP).obj Z).CompactAdmissible := by
  obtain ⟨j, hZ, _⟩ := h.discrete
  refine M.compactAdmissible_induction hP χ h.compact Z hZ.compactAdmissible ?_
  rw [h.parabolic]
  exact lemma47Split_relative_compact_span d c

/-- Every finite set in normalized induction at the unitary parameter
is contained in a finite sum of irreducible direct summands. -/
theorem RelativeSplitInduction.decomposition
    (h : RelativeSplitInduction d c M χ Z) :
    ((M.parameterFunctor χ hP).obj Z).LocallyFiniteSum :=
  Representations.locallyFiniteSum_of_unitary
    (inferInstance : (lemma47SplitLeviPair c).Presentation).separates
    (h.unitarizable hP) (h.compactAdmissible hP)

end ClassicalFPP.SectionFour
