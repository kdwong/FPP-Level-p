import AlgebraicFPP.SpinTemperedStage
import AlgebraicFPP.Symplectic.InducedLowestProjection

/-! Selection of a single inducing summand on the face. -/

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
variable {X : Ray → Representations.{0} P.pairCoordinates}
  {ev : ∀ t, (X t).V →ₗ[ℂ] E} (D : TemperedStage (P := P) X ev)

/-- A lowest compact type selects a simple summand of the inducing
representation already at the initial parameter. -/
theorem select {W : CompactWeightData P} {μ : CompactType A}
    (h : CompactEvaluationDetermines (X origin) (ev origin))
    (hμ : W.IsLowest (X origin).coaction μ) :
    ∃ (U : Representations.{0} D.M) (i : U ⟶ D.Z) (p : D.Z ⟶ U),
      U.IsIrreducible ∧ i ≫ p = 𝟙 U ∧ W.IsLowest ((D.inductionAt origin).obj U).coaction μ := by
  refine select_induced_lowest hμ D.tempered (D.inductionAt origin) (D.stages origin)
    (D.N.parameterEvaluation P.preservesBracket (D.χ origin))
    (fun f ↦ D.N.parameterEvaluation_map P.preservesBracket (D.χ origin) D.Z f) D.eval ?_
  rw [D.evaluation origin]
  exact h

variable {U : Representations.{0} D.M} (i : U ⟶ D.Z) (p : D.Z ⟶ U)

def inclusion (t : Ray) : (D.inductionAt t).obj U ⟶ X t :=
  (D.inductionAt t).map i ≫ (D.stages t).inv

def projection (t : Ray) : X t ⟶ (D.inductionAt t).obj U :=
  (D.stages t).hom ≫ (D.inductionAt t).map p

theorem split (h : i ≫ p = 𝟙 U) (t : Ray) :
    D.inclusion i t ≫ D.projection p t = 𝟙 ((D.inductionAt t).obj U) :=
  QuaternionicRay.induced_split (D.inductionAt t) (D.stages t) i p h

theorem projector (t : Ray) :
    D.projection p t ≫ D.inclusion i t = D.induce (p ≫ i) t := by
  simp only [projection,inclusion,induce,Category.assoc,Functor.map_comp]

end TemperedStage
end ClassicalFPP.SectionSeven
