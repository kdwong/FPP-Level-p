import ClassicalFPP.UnitaryPairDecomposition
import ClassicalFPP.OrdinaryCompactMultiplicityFinite
import ClassicalFPP.OrdinaryAlgebraicCharacterTwist
import ClassicalFPP.RationalComoduleHomModule

/-! Admissibility of normalized parabolic induction with compact tangent span. -/

noncomputable section
open CategoryTheory LieAlgebra Langlands.RealCoveringGroups TauCeti.Comodule
open ClassicalFPP.RationalComodule
open scoped TensorProduct
set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 800000

namespace ClassicalFPP.OrdinaryInduction.NormalizedData

/-- Frobenius evaluation embeds each compact multiplicity space into the
multiplicity space for the restriction of the same finite-dimensional module. -/
theorem compactAdmissible_induction
    {A B g l : Type} [CommRing A] [HopfAlgebra ℂ A] [CommRing B] [HopfAlgebra ℂ B]
    [LieRing g] [LieAlgebra ℂ g] [LieRing l] [LieAlgebra ℂ l]
    {P : GKCoordinates A g} [P.Presentation] {L : GKCoordinates B l} [L.Presentation]
    (N : NormalizedData P L) (hP : EnvelopingCoaction.PreservesBracket P.adjoint)
    (χ : PairCharacter N.parabolicData.parabolicPair) (hχ : (χ.value : B) = 1)
    (Z : Representations.{0} L) (hZ : Z.CompactAdmissible)
    (hspan : N.parabolicData.parabolic.toSubmodule ⊔ P.inclusion.range.toSubmodule = ⊤) :
    ((N.parameterFunctor χ hP).obj Z).CompactAdmissible := by
  intro V _ _ _ c
  let _ := c
  let S := (N.parameterFunctor χ hP).obj Z
  let W := pairCharacterTwist χ (N.inflationFunctor.obj Z)
  let _ := S.coaction
  let c' : TauCeti.Comodule ℂ B V := Corestrict N.parabolicData.compact.coordinate.toCoalgHom
  let _ := c'
  let _ := W.coaction
  have hw : W.coaction = Z.coaction :=
    N.parameterFibre_coaction_eq χ Z hχ
  have hf : Module.Finite ℂ (Hom ℂ B V W.V) := by
    change Module.Finite ℂ (homModule (A := B) (V := V) (W := Z.V) c' W.coaction)
    rw [hw]
    exact hZ V c'
  let _ : IsNoetherian ℂ (Hom ℂ B V W.V) := comoduleHom_isNoetherian_of_finite
  exact Module.Finite.of_injective (N.parameterEvaluationCompactHom hP χ Z c)
    (N.parameterEvaluationCompactHom_injective hP χ Z hspan c)

end ClassicalFPP.OrdinaryInduction.NormalizedData
