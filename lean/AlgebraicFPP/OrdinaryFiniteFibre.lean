import ClassicalFPP.OrdinaryCompactEvaluation

noncomputable section

open CategoryTheory Langlands.HarishChandra Langlands.RealCoveringGroups WithConv LieAlgebra Representation
open ClassicalFPP.RationalComodule ClassicalFPP.SectionFour
open scoped TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 1100000
set_option maxRecDepth 3600
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.OrdinaryInduction.NormalizedData


variable {A B g l : Type} [CommRing A] [HopfAlgebra ℂ A] [CommRing B] [HopfAlgebra ℂ B]
  [LieRing g] [LieAlgebra ℂ g] [LieRing l] [LieAlgebra ℂ l]
  {P : GKCoordinates A g} [R : P.Presentation] {L : GKCoordinates B l} [T : L.Presentation]
  (N : NormalizedData P L) (hP : EnvelopingCoaction.PreservesBracket P.adjoint)
  (χ : PairCharacter N.parabolicData.parabolicPair) (Z : Representations.{0} L)

local notation "D" => N.parabolicData.parabolic

local notation "W" => (pairCharacterTwist χ (N.inflationFunctor.obj Z))
local notation "ε" => N.parameterEvaluation hP χ Z
local notation "r₀" => N.parabolicData.compact.coordinate

open TauCeti.Comodule

/-- The compact multiplicities of ordinary induction from a
finite-dimensional representation are finite. The spanning hypothesis
alone suffices for this direction of Frobenius reciprocity. -/
theorem finite_of_finite_fibre
    (hspan : (D).toSubmodule ⊔ P.inclusion.range.toSubmodule = ⊤)
    [Module.Finite ℂ Z.V] :
    FiniteTypeMultiplicities (((N.parameterFunctor χ hP).obj Z)).coaction := by
  letI := (((N.parameterFunctor χ hP).obj Z)).coaction
  intro n c
  letI := c
  intro _
  letI : TauCeti.Comodule ℂ B (Fin n → ℂ) := Corestrict (r₀).toCoalgHom
  letI := (W).coaction
  let j := N.parameterEvaluationCompactHom hP χ Z c
  let forget : Hom ℂ B (Fin n → ℂ) (W).V →ₗ[ℂ] ((Fin n → ℂ) →ₗ[ℂ] Z.V) :=
    { toFun := fun f ↦ f.toLinearMap
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  have hi : Function.Injective forget := fun f g h ↦ Hom.ext fun v ↦ LinearMap.congr_fun h v
  exact Module.Finite.of_injective (forget.comp j)
    (hi.comp (N.parameterEvaluationCompactHom_injective hP χ Z hspan c))

/-- If the ordinary induced module is finitely generated, the preceding
admissibility argument makes it an object of the ABPTV category. -/
def finiteFibreHC
    (hspan : (D).toSubmodule ⊔ P.inclusion.range.toSubmodule = ⊤)
    [Module.Finite ℂ Z.V] (hf : IsFinitelyGeneratedLieAction (((N.parameterFunctor χ hP).obj Z)).lieAction) : HC.{0} R.pair :=
  ⟨((N.parameterFunctor χ hP).obj Z),(((N.parameterFunctor χ hP).obj Z)).isHC_iff.mpr ((((N.parameterFunctor χ hP).obj Z)).isHarishChandra_iff.mpr
    ⟨hf,N.finite_of_finite_fibre hP χ Z hspan⟩)⟩

end ClassicalFPP.OrdinaryInduction.NormalizedData
