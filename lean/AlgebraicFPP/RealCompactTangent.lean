import SharedGK.Modules.Basic
import ClassicalFPP.GoodRangeUnitaryReflection
import ClassicalFPP.RealPointHermitianAlgebraic
import AlgebraicFPP.CompactAdjointOrbit

noncomputable section
open LieAlgebra WithConv Langlands.RealCoveringGroups
open scoped ComplexConjugate TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 640000
set_option maxRecDepth 3100
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace ClassicalFPP
open RationalComodule ABPTV

variable {A B g : Type} [CommRing A] [HopfAlgebra ℝ A] [CommRing B] [HopfAlgebra ℝ B]
  [LieRing g] [LieAlgebra ℝ g] [FiniteDimensional ℝ g] [IsSemisimple ℝ g]
  [IsKilling ℂ (ℂ ⊗[ℝ] g)]

namespace CartanPair
variable (P : CartanPair A g) [P.pairCoordinates.Presentation]
    (hP : P.AdjointDefinedOverReal)

include hP in
/-- A real compact Lie algebra element has a tangent lift real on the
coordinate algebra. Injectivity of the inclusion is essential here. -/
theorem real_tangent_of_inclusion
    (D : AlgebraicGroupLieAlgebra ℂ (ℂ ⊗[ℝ] A))
    (hD : complexificationConjugation g (P.inclusion D) = P.inclusion D) (a : A) :
    ∃ y : ℝ, tangentFunctional (ℂ ⊗[ℝ] A) D (1 ⊗ₜ[ℝ] a) = (y : ℂ) := by
  let γ := CoordinateConjugation.complexification A
  have he : γ.tangent D = D := P.injective_inclusion
    (((P.pairCoordinatesConjugation hP).inclusion D).symm.trans hD)
  have hf := LinearMap.congr_fun (γ.functional_tangent D) ((1 : ℂ) ⊗ₜ[ℝ] a)
  rw [he] at hf
  apply Complex.conj_eq_iff_real.mp
  change conj (tangentFunctional (ℂ ⊗[ℝ] A) D (γ.equiv ((1 : ℂ) ⊗ₜ[ℝ] a))) = _ at hf
  simpa only [γ,CoordinateConjugation.complexification_tmul,map_one] using hf

include hP in
theorem pointAd_real_of_adjoint (k : WithConv (A →ₐ[ℝ] ℝ)) (x : ℂ ⊗[ℝ] g) :
    complexificationConjugation g (P.pointAd k x) =
      P.pointAd k (complexificationConjugation g x) := by
  have h := (P.pairCoordinatesConjugation hP).adjoint
    (toConv (complexPoint A k.ofConv)) x
  change _ = atPoint ((CoordinateConjugation.complexification A).point
    (toConv (complexPoint A k.ofConv))).ofConv P.adjoint _ at h
  rw [complexificationConjugation_fixed_realPoint] at h
  rw [P.pointAd_apply,P.pointAd_apply]
  exact h

end CartanPair
end ClassicalFPP
