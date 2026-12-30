import ClassicalFPP.OrdinaryCompactReciprocity

/-! The compact multiplicity deduction in Section 4. -/

noncomputable section
open ClassicalFPP.SectionFour TauCeti.Comodule

set_option autoImplicit false
set_option maxHeartbeats 600000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.OrdinaryInduction.NormalizedData

universe u
variable {A B g l : Type u} [CommRing A] [HopfAlgebra ℂ A]
  [CommRing B] [HopfAlgebra ℂ B] [LieRing g] [LieAlgebra ℂ g]
  [LieRing l] [LieAlgebra ℂ l] {P : GKCoordinates A g} [P.Presentation] {L : GKCoordinates B l} [L.Presentation]
  (N : OrdinaryInduction.NormalizedData P L)
  (hP : EnvelopingCoaction.PreservesBracket P.adjoint)

/-- The Section 4 multiplicity argument: bijective Frobenius evaluation
and a compact-trivial parameter identify the two compact multiplicities. -/
theorem parameterEvaluation_finrank
    (χ : PairCharacter N.parabolicData.parabolicPair) (hχ : (χ.value : B) = 1)
    (Z : Representations.{u} L) {V : Type u} [AddCommGroup V] [Module ℂ V]
    (c : TauCeti.Comodule ℂ A V)
    (hbij : Function.Bijective (N.parameterEvaluationCompactHom hP χ Z c)) :
    letI := c
    letI : TauCeti.Comodule ℂ B V := Corestrict N.parabolicData.compact.coordinate.toCoalgHom
    let S := (N.parameterFunctor χ hP).obj Z
    letI := S.coaction
    letI := Z.coaction
    Module.finrank ℂ (Hom ℂ A V S.V) = Module.finrank ℂ (Hom ℂ B V Z.V) := by
  let _ := c
  let _ : TauCeti.Comodule ℂ B V := Corestrict N.parabolicData.compact.coordinate.toCoalgHom
  let S := (N.parameterFunctor χ hP).obj Z
  let W := pairCharacterTwist χ (N.inflationFunctor.obj Z)
  let _ := S.coaction
  let _ := W.coaction
  let f : Hom ℂ A V S.V →ₗ[ℂ] Hom ℂ B V W.V :=
    N.parameterEvaluationCompactHom hP χ Z c
  let dim (δ : TauCeti.Comodule ℂ B Z.V) : ℕ :=
    letI := δ
    Module.finrank ℂ (Hom ℂ B V Z.V)
  have he : Module.finrank ℂ (Hom ℂ A V S.V) = dim W.coaction :=
    (LinearEquiv.ofBijective f hbij).finrank_eq
  exact he.trans (congrArg dim (N.parameterFibre_coaction_eq χ Z hχ))

end ClassicalFPP.OrdinaryInduction.NormalizedData
