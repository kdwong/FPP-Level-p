import ClassicalFPP.CompactGradingCentralizer
import ClassicalFPP.HopfReducednessCharacteristicZero
import AlgebraicFPP.CompactCartanTangent

/-! Connectedness and separation for the compact Levi of any grading. -/
noncomputable section
open LieAlgebra LieModule Langlands.RealCoveringGroups
open scoped Classical TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 800000
set_option maxRecDepth 2600
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.ProperThetaStableParabolic
open RationalComodule
variable {A B g : Type} [CommRing A] [HopfAlgebra ℝ A] [CommRing B] [HopfAlgebra ℂ B]
  [LieRing g] [LieAlgebra ℝ g] [FiniteDimensional ℝ g] [IsSemisimple ℝ g]
  [IsKilling ℂ (ℂ ⊗[ℝ] g)] {P : CartanPair A g}
  (Q : ProperThetaStableParabolic P B)
local notation "𝔤" => ℂ ⊗[ℝ] g

include Q

theorem compactLevi_points [Algebra.FiniteType ℂ (ℂ ⊗[ℝ] A)] :
    AlgebraicPointsSeparate B := by
  letI : Algebra.FiniteType ℂ B :=
    Algebra.FiniteType.of_surjective Q.restriction.toAlgHom Q.restriction_surjective
  letI : IsReduced B := isReduced_hopf_overComplex
  exact algebraicPointsSeparate_of_reduced_finiteType _

/-- The grading is semisimple in the full Lie algebra. Its compact
centralizer is therefore connected by the semisimple centralizer theorem. -/
theorem compactLevi_connected (hK : ∀ x : ℂ ⊗[ℝ] A, x * x = x → x = 0 ∨ x = 1) :
    ∀ x : B, x * x = x → x = 0 ∨ x = 1 := by
  let H := Q.grading.val
  have hk : H ∈ P.k := by
    obtain ⟨T,hT⟩ := Q.imaginary_compact
    exact ⟨Complex.I ⊗ₜ[ℝ] T,hT.symm⟩
  have hs : (ad ℂ 𝔤 H).IsSemisimple :=
    IsKilling.isSemisimple_ad_of_mem_isCartanSubalgebra (H := Q.C.h) Q.grading.property
  have h := BottomLayerCartan.compactGrading_connected_of_finiteCentralizers (P := P)
    finiteSemisimpleCentralizerConnected hK H hk hs
  let r := rationalStabilizerRestriction P.adjoint H
  let f := Q.restriction.toAlgHom.toRingHom
  let j := r.toAlgHom.toRingHom
  have eq : RingHom.ker f = RingHom.ker j :=
    Q.restriction_kernel.trans (rationalStabilizerRestriction_kernel P.adjoint H).symm
  let E : B ≃+* rationalStabilizerCoordinate P.adjoint H :=
    (f.quotientKerEquivOfSurjective Q.restriction_surjective).symm.trans
      ((Ideal.quotEquivOfEq eq).trans
        (j.quotientKerEquivOfSurjective (rationalStabilizerRestriction_surjective P.adjoint H)))
  intro x hx
  rcases h (E x) (by rw [← map_mul,hx]) with hz|hu
  · exact Or.inl (E.injective (hz.trans (map_zero E).symm))
  · exact Or.inr (E.injective (hu.trans (map_one E).symm))

end ClassicalFPP.ProperThetaStableParabolic
