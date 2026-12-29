import SharedGK.Modules.Basic
import ClassicalFPP.GradedNilradicalThresholdExactness

noncomputable section
open CategoryTheory ClassicalFPP.LieCochain ClassicalFPP.RationalComodule
open Langlands.RealCoveringGroups TauCeti.Comodule
open scoped TensorProduct

set_option quotPrecheck false
set_option Elab.async false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 530000
set_option backward.isDefEq.respectTransparency false

namespace ClassicalFPP.ProperThetaStableParabolic

universe u v

variable {A₀ B g₀ : Type u} {U : Type v} [CommRing A₀] [HopfAlgebra ℝ A₀]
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

local notation "Z₀" => (restrictLieFunctor P.k.incl (Q.compactLieAtLeviGroup_inclusion hC)
  (Q.compactLieAtLeviGroup_adjoint hC)).obj X

/-- On each spectral quotient the transverse factor is a subquotient
of the exterior dual. The compact Lie algebra may be restricted first. -/
theorem gradedExactness_of_subquotients
    (Z : Representations.{u} (Q.compactLieAtLeviGroup hC))
    (he : Z₀ = Z) (hred : IsLinearlyReductive.{u} B) (a r : ℕ)
    (hex : ∀ {S W : Type u} [AddCommGroup S] [Module ℂ S] [TauCeti.Comodule ℂ B S]
      [AddCommGroup W] [Module ℂ W] [TauCeti.Comodule ℂ B W]
      (i : letI := cD r; Hom ℂ B W (Dᵣ r)) (p : Hom ℂ B W S),
      Function.Injective i → Function.Surjective p →
      Q.CompactNilradicalTensorMultiplicityExact hC hB (S := S) Z U a) :
    Q.GradedNilradicalMultiplicityExact hB X hC U a r := by
  subst Z
  refine Q.gradedNilradicalMultiplicityExact_of_thresholdQuotients hB X hC (U := U) hred a r ?_
  intro s
  letI := Q.transverseExteriorDualCoaction hB hC r
  let W := Q.transverseExteriorDualSpectralSubcomodule hB hC r {z : ℂ | s ≤ z.re}
  letI := W.instComodule
  let H := Q.transverseExteriorDualHigherSubmodule hB hC r s
  letI := Q.transverseExteriorDualGradeCoaction hB hC r s
  exact hex W.subtype (RationalComodule.quotientMap H)
    Subtype.val_injective H.toSubmodule.mkQ_surjective

end ClassicalFPP.ProperThetaStableParabolic
