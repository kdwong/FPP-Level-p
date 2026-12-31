import SharedGK.Modules.Basic
import AlgebraicFPP.PlaneFlagOccurrence
import AlgebraicFPP.PlaneSingleMultiplicity
import AlgebraicFPP.PlaneCutLowest
import AlgebraicFPP.PlaneSortedOrigin
import ClassicalFPP.RationalFirstLevelTransport

/-! A nonzero initial compact coefficient from the prescribed subquotient. -/
noncomputable section
open Module LieAlgebra Langlands.RealCoveringGroups
open scoped Classical TensorProduct ComplexConjugate
set_option autoImplicit false
set_option quotPrecheck false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 750000

namespace ClassicalFPP.SectionSeven
open SectionSix
open SectionFive (prefixSum)
open Representation Langlands.HarishChandra CategoryTheory OrdinaryInduction RationalComodule
open SectionFour SignedOrder Representations

variable {r : ℕ} {A g : Type} [CommRing A] [HopfAlgebra ℝ A]
  [LieRing g] [LieAlgebra ℝ g] [FiniteDimensional ℝ g] [IsSemisimple ℝ g]
  [IsKilling ℂ (ℂ ⊗[ℝ] g)] {P : CartanPair A g} [ρ : P.pairCoordinates.Presentation]
  {B m : Type} [CommRing B] [HopfAlgebra ℂ B] [LieRing m] [LieAlgebra ℂ m]
  {M : GKCoordinates B m} [M.Presentation] (Z : Representations.{0} M)
  {U : Type} [AddCommGroup U] [Module ℂ U] (ν ξ : Dual ℂ U) {μ τ : CompactType A}
  (K : ABPTV.CompactRealization A)

attribute [local instance 100] LieRing.ofAssociativeRing
attribute [local irreducible] OrdinaryInduction.NormalizedData.parameterFunctor
  OrdinaryInduction.NormalizedData.parameterEvaluation
set_option maxRecDepth 2700

namespace PlaneFlags
open TauCeti.Comodule
variable [MeasurableSpace K.K] [BorelSpace K.K]
variable (F : PlaneFlags P M U r)




include K in
theorem coefficient_at_origin (d a : Grade r) (X : Representations.{0} P.pairCoordinates)
    (hi : IsSubquotient X (F.member Z ν ξ origin d)) (ho : μ.Occurs X.coaction) :
    letI := planeSource (F.flag a) μ
    letI := Z.coaction
    ∃ f : Hom ℂ B (Fin μ.dim → ℂ) Z.V, f ≠ 0 := by
  let t := origin
  let _ := μ.action
  let _ := (F.member Z ν ξ t a).coaction
  let _ := planeSource (F.flag a) μ
  let _ := Z.coaction
  obtain ⟨f,hf⟩ := F.occurs Z ν ξ K d a origin t X hi ho
  have rec₀ := P.allParameterEvaluations_of_relative M (F.flag a)
    (F.flag a).parabolicData rfl ρ.separates (F.span a) (F.intersection a)
  have hc : ((F.character ν ξ a t).value : B) = 1 := (F.split a).compact_trivial _
  let p := (F.flag a).parameterEvaluationFixedFibre P.preservesBracket
    (F.character ν ξ a t) Z μ.action hc
  have hp : Function.Bijective p := (F.flag a).parameterEvaluationFixedFibre_bijective
    P.preservesBracket (F.character ν ξ a t) Z μ.action hc (rec₀ _ Z μ.action)

  refine ⟨p f,fun he ↦ hf ?_⟩
  have hzero : f = 0 := hp.1 (he.trans p.map_zero.symm)
  rw [hzero];rfl

#print axioms coefficient_at_origin
end PlaneFlags
end ClassicalFPP.SectionSeven
