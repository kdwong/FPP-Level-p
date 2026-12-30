import ClassicalFPP.OrdinaryCompactFixedFibre
import ClassicalFPP.SectionFourPairCoordinateTransport
import ClassicalFPP.RationalPointSeparation

noncomputable section

open TauCeti.Comodule
open ClassicalFPP.RationalComodule

set_option autoImplicit false
set_option quotPrecheck false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.SectionFour

variable {A B g l : Type} [CommRing A] [HopfAlgebra ℂ A] [CommRing B] [HopfAlgebra ℂ B]
    [LieRing g] [LieAlgebra ℂ g] [LieRing l] [LieAlgebra ℂ l]
    {P : GKCoordinates A g} [P.Presentation] {L : GKCoordinates B l} [L.Presentation]
    (N : OrdinaryInduction.NormalizedData P L)
    (hP : EnvelopingCoaction.PreservesBracket P.adjoint)
    (χ : PairCharacter N.parabolicData.parabolicPair) (Z : Representations.{0} L)

local notation "Std" => ((N.parameterFunctor χ hP).obj Z)
local notation "ε" => N.parameterEvaluation hP χ Z
local notation "r" => N.parabolicData.compact.coordinate

theorem normalizedEvaluation_atPoint_fixedFibre
    (hχ : (χ.value : B) = 1) (q : B →ₐ[ℂ] ℂ) (u : (Std).V) :
    ε (atPoint (q.comp (r).toAlgHom) (Std).coaction u) =
      atPoint q Z.coaction (ε u) := by
  letI := (Std).coaction
  letI := corestrictRationalComodule (r).toCoalgHom (Std).coaction
  letI := Z.coaction
  let j : Hom ℂ A (Std).V (Std).V := Hom.id ℂ A (Std).V
  let E := N.parameterEvaluationFixedFibre hP χ Z (Std).coaction hχ j
  have hE (v : (Std).V) : E v = ε v :=
    N.parameterEvaluationFixedFibre_apply hP χ Z (Std).coaction hχ j v
  have h := atPoint_natural q E.toLinearMap E.map_coact u
  change atPoint q Z.coaction (E u) =
    E (atPoint q (corestrictRationalComodule (r).toCoalgHom (Std).coaction) u) at h
  rw [pairCoordinate_corestrict_atPoint r (Std).coaction, hE, hE] at h
  exact h.symm

theorem exists_normalizedEvaluation_lift_fixedFibre
    {U : Type} [AddCommGroup U] [Module ℂ U] (c : TauCeti.Comodule ℂ A U)
    (hχ : (χ.value : B) = 1)
    (hbij : Function.Bijective (N.parameterEvaluationCompactHom hP χ Z c))
    (hB : AlgebraicPointsSeparate B)
    (f : U →ₗ[ℂ] Z.V)
    (hf : ∀ q : B →ₐ[ℂ] ℂ, ∀ u,
      f (atPoint (q.comp (r).toAlgHom) c u) = atPoint q Z.coaction (f u)) :
    let _ := c
    let _ := (Std).coaction
    ∃ F : Hom ℂ A U (Std).V, ∀ u, ε (F u) = f u := by
  letI := c
  letI := (Std).coaction
  let c₀ := corestrictRationalComodule (r).toCoalgHom c
  letI := c₀
  letI := Z.coaction
  have hf₀ (q : B →ₐ[ℂ] ℂ) (u : U) :
      f (atPoint q c₀ u) = atPoint q Z.coaction (f u) := by
    rw [pairCoordinate_corestrict_atPoint]
    exact hf q u
  let j : Hom ℂ B U Z.V := ⟨f, colinear_of_algebraicPoints hB f hf₀⟩
  obtain ⟨F, hF⟩ := (N.parameterEvaluationFixedFibre_bijective hP χ Z c hχ hbij).surjective j
  refine ⟨F, fun u ↦ ?_⟩
  exact (N.parameterEvaluationFixedFibre_apply hP χ Z c hχ F u).symm.trans (DFunLike.congr_fun hF u)

end ClassicalFPP.SectionFour
