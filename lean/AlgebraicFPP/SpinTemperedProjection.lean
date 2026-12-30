import AlgebraicFPP.SpinTemperedStage

/-! Constancy of the induced projection under compact identification. -/

noncomputable section
open CategoryTheory LieAlgebra Langlands.RealCoveringGroups
open ClassicalFPP.RationalComodule
open scoped TensorProduct Classical
set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 620000
set_option maxRecDepth 2800
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.SectionSeven
open SectionFour SectionFive
attribute [local irreducible] OrdinaryInduction.NormalizedData.parameterFunctor
  OrdinaryInduction.NormalizedData.parameterEvaluation

variable {A g : Type} [CommRing A] [HopfAlgebra ℝ A]
  [LieRing g] [LieAlgebra ℝ g] [FiniteDimensional ℝ g] [IsSemisimple ℝ g]
  [IsKilling ℂ (ℂ ⊗[ℝ] g)] {P : CartanPair A g} [P.pairCoordinates.Presentation]
  {E : Type} [AddCommGroup E] [Module ℂ E]

namespace TemperedStage
open private compactEvaluationHom from ClassicalFPP.SectionFiveQuaternionicStagedEvaluationMaps

variable {X : Ray → Representations.{0} P.pairCoordinates}
  {ev : ∀ t, (X t).V →ₗ[ℂ] E} (D : TemperedStage (P := P) X ev)

theorem partial_colinear {W : Type} [AddCommGroup W] [Module ℂ W] (t : Ray)
    (c : TauCeti.Comodule ℂ (ℂ ⊗[ℝ] A) W) :
    letI := c
    letI := (X t).coaction
    ∀ f : TauCeti.Comodule.Hom ℂ (ℂ ⊗[ℝ] A) W (X t).V,
      (TensorProduct.map ((D.partialEvaluation t).comp f.toLinearMap) LinearMap.id).comp
        (corestrictRationalComodule D.N.parabolicData.compact.coordinate.toCoalgHom c).coact =
      D.Z.coaction.coact.comp ((D.partialEvaluation t).comp f.toLinearMap) := by
  letI := c
  letI := (X t).coaction
  intro f
  letI := ((D.inductionAt t).obj D.Z).coaction
  let j := (Representations.toComoduleHom
    (Representations.morphism_intertwines (D.stages t).hom)).comp f
  letI := corestrictRationalComodule D.N.parabolicData.compact.coordinate.toCoalgHom c
  letI := D.Z.coaction
  exact (compactEvaluationHom D.N P.preservesBracket (D.χ t) D.Z (D.trivial t) c j).map_coact

/-- Any compact identification preserving total evaluation intertwines
the two endomorphisms induced from the same operator on the fixed Levi. -/
theorem stationary (h : ∀ t, CompactEvaluationDetermines (X t) (ev t))
    (q : D.Z ⟶ D.Z) (t : Ray) :
    letI := (X t).coaction
    letI := (X origin).coaction
    ∀ j : TauCeti.Comodule.Hom ℂ (ℂ ⊗[ℝ] A) (X t).V (X origin).V,
      (∀ z, ev origin (j z) = ev t z) → ∀ z,
        Representations.linearMap (D.induce q origin) (j z) =
          j (Representations.linearMap (D.induce q t) z) :=
  compactEvaluation_intertwines_projectors X D.Z D.N.parabolicData.compact.coordinate
    ev D.eval (LinearEquiv.refl ℂ E) D.partialEvaluation h D.separates
    D.evaluation (fun t c ↦ D.partial_colinear t c)
    (fun u (_ : Unit) ↦ D.induce q u) (fun _ ↦ q)
    (fun u _ ↦ D.partial_induce q u) t origin ()

end TemperedStage
end ClassicalFPP.SectionSeven
