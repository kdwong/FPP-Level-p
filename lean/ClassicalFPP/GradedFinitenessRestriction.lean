import ClassicalFPP.CompactGradedTensorFiniteness
import SharedGK.Modules.Basic
import ClassicalFPP.LeviNilradicalAdmissibility
import ClassicalFPP.RestrictionSquareEquality

noncomputable section
open CategoryTheory ClassicalFPP.LieCochain ClassicalFPP.RationalComodule
open Langlands.RealCoveringGroups TauCeti.Comodule
open scoped TensorProduct

set_option quotPrecheck false
set_option Elab.async false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 95000
set_option backward.isDefEq.respectTransparency true
set_option backward.isDefEq.respectTransparency.types true

namespace ClassicalFPP.ProperThetaStableParabolic

universe u

variable {A₀ B g₀ : Type u} {U : Type u} [CommRing A₀] [HopfAlgebra ℝ A₀]
  [LieRing g₀] [LieAlgebra ℝ g₀] [FiniteDimensional ℝ g₀] [LieAlgebra.IsSemisimple ℝ g₀]
  [LieAlgebra.IsKilling ℂ (ℂ ⊗[ℝ] g₀)] [CommRing B] [HopfAlgebra ℂ B]
  {P : CartanPair A₀ g₀} [P.pairCoordinates.Presentation] (Q : ProperThetaStableParabolic P B) [Q.ambientPair.Presentation]
  (hB : AlgebraicPointsSeparate B) (X : Representations.{u} Q.ambientPair)
  (hC : AlgebraicPointsSeparate (ℂ ⊗[ℝ] A₀))
  [AddCommGroup U] [Module ℂ U] [TauCeti.Comodule ℂ B U] [FiniteDimensional ℂ U]

attribute [local instance 100] LieRing.ofAssociativeRing

local notation "N" => P.k.comap Q.u.incl
open ClassicalFPP.Representations
local notation "E" => fun r ↦ ⋀[ℂ]^r (Q.u ⧸ (N).toSubmodule)
local notation "Dᵣ" => fun r ↦ Module.Dual ℂ (E r)
local notation "cD" => Q.transverseExteriorDualCoaction hB hC

open private thresholdCompactRestriction from ClassicalFPP.GradedNilradicalFiniteCohomology
local notation "Z₀" => thresholdCompactRestriction Q X hC


local notation "S" => fun r s ↦ (Q.filteredExteriorSubspace hB hC r s ⧸
  Q.filteredExteriorHigher hB hC r s)
private local instance (r : ℕ) : FiniteDimensional ℂ (E r) :=
  Module.Finite.of_basis ((Module.finBasis ℂ (Q.u ⧸ (N).toSubmodule)).exteriorPower r)

private local instance (a r : ℕ) :
    AddCommGroup (Q.gradedNilradicalMultiplicity hB X hC U a r) :=
  Module.addCommMonoidToAddCommGroup ℂ

/-- Finiteness for the graded cohomology follows by applying finite
compact multiplicities to each quotient of the transverse filtration. -/
theorem gradedFiniteness_of_compact
    (Z : Representations.{u} (Q.compactLieAtLeviGroup hC))
    (he : Z₀ = Z) (hred : IsLinearlyReductive.{u} B) (a r : ℕ)
    (hf : ∀ {W : Type u} [AddCommGroup W] [Module ℂ W] [FiniteDimensional ℂ W]
        (d : TauCeti.Comodule ℂ B W),
        let R := (Q.compactNilradicalComplexAtLevi hC hB Z).cohomology a
        letI := R.coaction
        letI := d
        letI := TauCeti.Comodule.tensor ℂ B W R.V
        Module.Finite ℂ (Hom ℂ B U (W ⊗[ℂ] R.V))) :
    Module.Finite ℂ (linearCohomology (Q.gradedMultiplicityIncoming hB X hC (U := U) r a)
      (Q.gradedMultiplicityDifferential hB X hC (U := U) a r)) := by
  subst Z
  refine Q.finite_gradedMultiplicityCohomology_of_thresholdQuotients hB X hC (U := U) hred a r ?_
  intro s
  letI := Q.transverseExteriorDualGradeCoaction hB hC r s
  let _ : FiniteDimensional ℂ (S r s) := inferInstance
  have h := Q.compact_tensor_cohomology_finite hB hC (U := U) (Z₀) hred a (W := S r s)
    (hf (Q.transverseExteriorDualGradeCoaction hB hC r s))
  with_reducible_and_instances exact h

end ClassicalFPP.ProperThetaStableParabolic
