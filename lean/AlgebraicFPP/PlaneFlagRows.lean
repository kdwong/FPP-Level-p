import SharedGK.Modules.Basic
import AlgebraicFPP.PlaneFlags
import AlgebraicFPP.PlaneInitialMultiplicity

/-! Compact rows and the infinitesimal character determine the selected family. -/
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
variable [MeasurableSpace K.K] [BorelSpace K.K] [PreconnectedSpace K.K]
variable (F : PlaneFlags P M U r) {l : Fin r → ℕ} {I : Finset (Fin r)} {j : Fin r}

/-- All the moving compact realizations use the same admissible
coefficient, independently of the order containing the original module. -/
theorem families (a : Grade r)
    (hP : P.AdjointDefinedOverReal)
    (h24 : ABPTV.HermitianCriterionStatement.{0,0,0} P)
    (hproj : Function.Surjective (F.flag a).parabolicData.projection)
    (ζ : Dual ℂ (ℂ ⊗[ℝ] g)) (hr : ∀ x, ζ (complexificationConjugation g x) = conj (ζ x))
    (hk : ∀ x : P.k, ζ x.val = 0)
    (hζ : ∀ x : (F.flag a).parabolicData.parabolic, ζ x.val = ξ ((F.split a).projection x))
    (hZ : Z.IsIrreducible) (hf : FiniteTypeMultiplicities Z.coaction)
    (W : InducingWeight (F.flag a) Z (F.split a) ν ξ)
    (R : CompactPlaneRows l I j (adjointAt K.complexPoints P.pairCoordinates)
      (typeAt K.complexPoints μ) (typeAt K.complexPoints τ) ζ (planeSource (F.flag a) μ) Z.coaction) :
    SelectedPlaneFamilies K l I j (fun t ↦ F.member Z ν ξ t a) μ τ := by
  intro X hs hsub ho
  exact plane_family_of_admissible K (F.flag a) Z (F.split a) ν ξ hP h24 (F.span a)
    (F.intersection a) hproj ζ hr hk hζ hZ hf W hs hsub ho R

#print axioms families
end PlaneFlags
end ClassicalFPP.SectionSeven
