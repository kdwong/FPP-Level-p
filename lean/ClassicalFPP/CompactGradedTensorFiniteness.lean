import SharedGK.Modules.Basic
import ClassicalFPP.LeviNilradicalAdmissibility

noncomputable section
open CategoryTheory ClassicalFPP.LieCochain ClassicalFPP.RationalComodule
open Langlands.RealCoveringGroups TauCeti.Comodule
open scoped TensorProduct

set_option quotPrecheck false
set_option Elab.async false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 300000
set_option backward.isDefEq.respectTransparency false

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


attribute [local instance] tensorMultiplicityAddCommGroup

open private ClassicalFPP.BottomLayerCartan.finite_source_of_nonempty_equiv
  from ClassicalFPP.LeviNilradicalAdmissibility

/-- Apply the tensor-cohomology isomorphism for a single compact module. -/
theorem compact_tensor_cohomology_finite
    (Z : Representations.{u} (Q.compactLieAtLeviGroup hC))
    (hred : IsLinearlyReductive.{u} B) (a : ℕ)
    {W : Type u} [AddCommGroup W] [Module ℂ W] [TauCeti.Comodule ℂ B W]
    (hf : let R := (Q.compactNilradicalComplexAtLevi hC hB Z).cohomology a
          letI := R.coaction
          letI := TauCeti.Comodule.tensor ℂ B W R.V
          Module.Finite ℂ (Hom ℂ B U (W ⊗[ℂ] R.V))) :
    Module.Finite ℂ (linearCohomology
      (Q.compactNilradicalTensorMultiplicityIncoming hC hB Z (U := U) (S := W) a)
      (Q.compactNilradicalTensorMultiplicityDifferential hC hB Z (U := U) (S := W) a)) :=
  ClassicalFPP.BottomLayerCartan.finite_source_of_nonempty_equiv
    (Q.nonempty_compactNilradicalTensorMultiplicityCohomologyEquiv
      hC hB Z (U := U) (S := W) hred a) hf

end ClassicalFPP.ProperThetaStableParabolic
