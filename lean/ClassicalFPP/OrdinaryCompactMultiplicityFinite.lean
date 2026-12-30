import ClassicalFPP.OrdinaryCompactMultiplicity

/-! Finiteness of compact multiplicities from the existing Frobenius evaluation. -/

noncomputable section
open TauCeti.Comodule ClassicalFPP.SectionFour
set_option autoImplicit false
set_option quotPrecheck false
set_option Elab.async false
set_option maxHeartbeats 600000
set_option maxRecDepth 4096
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.OrdinaryInduction.NormalizedData

universe u
variable {A B g l : Type u} [CommRing A] [HopfAlgebra ℂ A]
  [CommRing B] [HopfAlgebra ℂ B] [LieRing g] [LieAlgebra ℂ g]
  [LieRing l] [LieAlgebra ℂ l] {P : GKCoordinates A g} [P.Presentation] {L : GKCoordinates B l} [L.Presentation]

/-- A finite-dimensional inducing coefficient gives finite compact
multiplicities whenever Frobenius evaluation is injective. -/
theorem parameterEvaluation_compactHom_finite
    (N : OrdinaryInduction.NormalizedData P L)
    (hP : EnvelopingCoaction.PreservesBracket P.adjoint)
    (χ : PairCharacter N.parabolicData.parabolicPair)
    (Z : Representations.{u} L) [Module.Finite ℂ Z.V]
    {V : Type u} [AddCommGroup V] [Module ℂ V] [Module.Finite ℂ V]
    (c : TauCeti.Comodule ℂ A V)
    (hinj : Function.Injective (N.parameterEvaluationCompactHom hP χ Z c)) :
    letI := c
    let S := (N.parameterFunctor χ hP).obj Z
    letI := S.coaction
    Module.Finite ℂ (Hom ℂ A V S.V) := by
  letI := c
  let S := (N.parameterFunctor χ hP).obj Z
  let W := pairCharacterTwist χ (N.inflationFunctor.obj Z)
  letI := S.coaction
  letI : TauCeti.Comodule ℂ B V := Corestrict N.parabolicData.compact.coordinate.toCoalgHom
  letI := W.coaction
  let T := Hom ℂ A V S.V
  letI : AddCommGroup T := Module.addCommMonoidToAddCommGroup ℂ
  let F := N.parameterEvaluationCompactHom hP χ Z c
  let J : T →ₗ[ℂ] (V →ₗ[ℂ] Z.V) :=
    { toFun := fun f ↦ (F f).toLinearMap
      map_add' f g := congrArg Hom.toLinearMap (map_add F f g)
      map_smul' a f := congrArg Hom.toLinearMap (map_smul F a f) }
  exact Module.Finite.of_injective J (fun f g h ↦ hinj (Hom.toLinearMap_injective h))

end ClassicalFPP.OrdinaryInduction.NormalizedData
