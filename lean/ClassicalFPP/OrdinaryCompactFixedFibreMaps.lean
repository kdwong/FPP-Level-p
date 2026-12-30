import ClassicalFPP.OrdinaryCompactFixedFibre

/-! The fixed-fibre equivalence on compact multiplicity spaces preserves actual induction evaluation. -/

noncomputable section
open TauCeti.Comodule
set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 250000
namespace ClassicalFPP.OrdinaryInduction.NormalizedData
open ClassicalFPP.SectionFour
universe u
variable {A B g l : Type u} [CommRing A] [HopfAlgebra ℂ A]
  [CommRing B] [HopfAlgebra ℂ B] [LieRing g] [LieAlgebra ℂ g]
  [LieRing l] [LieAlgebra ℂ l] {P : GKCoordinates A g} [P.Presentation] {L : GKCoordinates B l} [L.Presentation]
  (N : NormalizedData P L) (hP : EnvelopingCoaction.PreservesBracket P.adjoint)
  (χ χ' : PairCharacter N.parabolicData.parabolicPair) (Z : Representations.{u} L)
  {U : Type u} [AddCommGroup U] [Module ℂ U] (c : TauCeti.Comodule ℂ A U)
local notation "S" => ((N.parameterFunctor χ hP).obj Z)
local notation "T" => ((N.parameterFunctor χ' hP).obj Z)

/-- Fixed-fibre reciprocity identifies compact multiplicity spaces for
one prescribed compact source. Reciprocity is required only for that source. -/
def parameterCompactHomEquiv_of_fixed_fibre
    (hχ : (χ.value : B) = 1) (hχ' : (χ'.value : B) = 1)
    (h : Function.Bijective (N.parameterEvaluationCompactHom hP χ Z c))
    (h' : Function.Bijective (N.parameterEvaluationCompactHom hP χ' Z c)) :
    letI := c
    letI := (S).coaction
    letI := (T).coaction
    Hom ℂ A U (S).V ≃ₗ[ℂ] Hom ℂ A U (T).V := by
  letI := c
  letI := (S).coaction
  letI := (T).coaction
  letI : TauCeti.Comodule ℂ B U := Corestrict N.parabolicData.compact.coordinate.toCoalgHom
  letI := Z.coaction
  exact (LinearEquiv.ofBijective (N.parameterEvaluationFixedFibre hP χ Z c hχ)
    (N.parameterEvaluationFixedFibre_bijective hP χ Z c hχ h)).trans
    (LinearEquiv.ofBijective (N.parameterEvaluationFixedFibre hP χ' Z c hχ')
      (N.parameterEvaluationFixedFibre_bijective hP χ' Z c hχ' h')).symm

/-- The equivalence of compact multiplicity spaces matches the original
induction evaluations at every vector of the prescribed compact source. -/
theorem parameterCompactHomEquiv_of_fixed_fibre_apply
    (hχ : (χ.value : B) = 1) (hχ' : (χ'.value : B) = 1)
    (h : Function.Bijective (N.parameterEvaluationCompactHom hP χ Z c))
    (h' : Function.Bijective (N.parameterEvaluationCompactHom hP χ' Z c)) :
    letI := c
    letI := (S).coaction
    ∀ (j : Hom ℂ A U (S).V) (u : U),
      N.parameterEvaluation hP χ' Z
        (N.parameterCompactHomEquiv_of_fixed_fibre hP χ χ' Z c hχ hχ' h h' j u) =
      N.parameterEvaluation hP χ Z (j u) := by
  letI := c
  letI := (S).coaction
  letI := (T).coaction
  letI : TauCeti.Comodule ℂ B U := Corestrict N.parabolicData.compact.coordinate.toCoalgHom
  letI := Z.coaction
  intro j u
  let F := N.parameterEvaluationFixedFibre hP χ Z c hχ
  let F' := N.parameterEvaluationFixedFibre hP χ' Z c hχ'
  let E' := LinearEquiv.ofBijective F'
    (N.parameterEvaluationFixedFibre_bijective hP χ' Z c hχ' h')
  have he : F' (N.parameterCompactHomEquiv_of_fixed_fibre hP χ χ' Z c hχ hχ' h h' j) = F j :=
    E'.apply_symm_apply (F j)
  have hv := congrArg (fun f : Hom ℂ B U Z.V ↦ f u) he
  exact (N.parameterEvaluationFixedFibre_apply hP χ' Z c hχ'
    (N.parameterCompactHomEquiv_of_fixed_fibre hP χ χ' Z c hχ hχ' h h' j) u).symm.trans
    (hv.trans (N.parameterEvaluationFixedFibre_apply hP χ Z c hχ j u))

end ClassicalFPP.OrdinaryInduction.NormalizedData
