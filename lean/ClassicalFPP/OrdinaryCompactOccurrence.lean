import ClassicalFPP.OrdinaryCompactFixedFibre

/-! Compact occurrence under the Section 4 Frobenius correspondence. -/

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

/-- Frobenius reciprocity identifies occurrence with a nonzero map to
the fixed inducing coefficient when the parameter is compact-trivial. -/
theorem parameterEvaluation_nonzero_iff
    (N : OrdinaryInduction.NormalizedData P L)
    (hP : EnvelopingCoaction.PreservesBracket P.adjoint)
    (χ : PairCharacter N.parabolicData.parabolicPair) (hχ : (χ.value : B) = 1)
    (Z : Representations.{u} L) {V : Type u} [AddCommGroup V] [Module ℂ V]
    (c : TauCeti.Comodule ℂ A V)
    (hbij : Function.Bijective (N.parameterEvaluationCompactHom hP χ Z c)) :
    letI := c
    letI : TauCeti.Comodule ℂ B V := Corestrict N.parabolicData.compact.coordinate.toCoalgHom
    let S := (N.parameterFunctor χ hP).obj Z
    letI := S.coaction
    letI := Z.coaction
    (∃ f : Hom ℂ A V S.V, f.toLinearMap ≠ 0) ↔
      ∃ f : Hom ℂ B V Z.V, f ≠ 0 := by
  letI := c
  letI : TauCeti.Comodule ℂ B V := Corestrict N.parabolicData.compact.coordinate.toCoalgHom
  let S := (N.parameterFunctor χ hP).obj Z
  letI := S.coaction
  letI := Z.coaction
  let F := N.parameterEvaluationFixedFibre hP χ Z c hχ
  have hF : Function.Bijective F :=
    N.parameterEvaluationFixedFibre_bijective hP χ Z c hχ hbij
  constructor
  · rintro ⟨f, hf⟩
    refine ⟨F f, fun hz ↦ ?_⟩
    exact hf (congrArg Hom.toLinearMap (hF.1 (hz.trans (map_zero F).symm)))
  · rintro ⟨g, hg⟩
    obtain ⟨f, hf⟩ := hF.2 g
    refine ⟨f, fun hz ↦ ?_⟩
    have he : f = 0 := Hom.toLinearMap_injective hz
    exact hg (hf.symm.trans ((congrArg F he).trans (map_zero F)))

end ClassicalFPP.OrdinaryInduction.NormalizedData
