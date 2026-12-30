import ClassicalFPP.OrdinaryCompactFixedFibre

/-! Transfer of a property of nonzero compact maps to the inducing fibre
under normalized evaluation. -/

noncomputable section

open TauCeti.Comodule

set_option autoImplicit false
set_option quotPrecheck false

namespace ClassicalFPP.OrdinaryInduction.NormalizedData

open ClassicalFPP.SectionFour

universe u

variable {A B g l : Type u} [CommRing A] [HopfAlgebra ℂ A]
  [CommRing B] [HopfAlgebra ℂ B] [LieRing g] [LieAlgebra ℂ g]
  [LieRing l] [LieAlgebra ℂ l] {P : GKCoordinates A g} [P.Presentation] {L : GKCoordinates B l} [L.Presentation]
  (N : NormalizedData P L) (hP : EnvelopingCoaction.PreservesBracket P.adjoint)
  (χ : PairCharacter N.parabolicData.parabolicPair) (Z : Representations.{u} L)
  {U : Type u} [AddCommGroup U] [Module ℂ U] (c : TauCeti.Comodule ℂ A U)

local notation "S" => ((N.parameterFunctor χ hP).obj Z)

open ClassicalFPP.RationalComodule

theorem detection_of_fixed_fibre
    (r : A →ₐc[ℂ] B) (hr : N.parabolicData.compact.coordinate = r)
    (hχ : (χ.value : B) = 1)
    (hb : Function.Bijective (N.parameterEvaluationCompactHom hP χ Z c))
    (D : (U →ₗ[ℂ] Z.V) → Prop)
    (hd : letI := corestrictRationalComodule r.toCoalgHom c
          letI := Z.coaction
          ∀ f : Hom ℂ B U Z.V, f ≠ 0 → D f.toLinearMap) :
    letI := c
    letI := (S).coaction
    ∀ j : Hom ℂ A U (S).V, j ≠ 0 →
      D ((N.parameterEvaluation hP χ Z).comp j.toLinearMap) := by
  subst r
  letI := c
  letI := (S).coaction
  intro j hj
  let F := N.parameterEvaluationFixedFibre hP χ Z c hχ
  have hF := N.parameterEvaluationFixedFibre_bijective hP χ Z c hχ hb
  letI := corestrictRationalComodule N.parabolicData.compact.coordinate.toCoalgHom c
  letI := Z.coaction
  have hf : F j ≠ 0 := by
    intro hz
    exact hj (hF.1 (hz.trans F.map_zero.symm))
  have he : (F j).toLinearMap = (N.parameterEvaluation hP χ Z).comp j.toLinearMap :=
    LinearMap.ext (N.parameterEvaluationFixedFibre_apply hP χ Z c hχ j)
  exact (congrArg D he).mp (hd _ hf)

end ClassicalFPP.OrdinaryInduction.NormalizedData
