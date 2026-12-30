import AlgebraicFPP.CompactStabilizerTangent
import AlgebraicFPP.CompactCartanProjection

/-! The tangent map from the compact Cartan to the compact Levi. -/
noncomputable section
open LieAlgebra LieModule Langlands.RealCoveringGroups
open scoped Classical TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 800000
set_option maxRecDepth 2600
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.CompactWeightData
variable {A B g : Type} [CommRing A] [HopfAlgebra ℝ A] [CommRing B] [HopfAlgebra ℂ B]
  [LieRing g] [LieAlgebra ℝ g] [FiniteDimensional ℝ g] [IsSemisimple ℝ g]
  [IsKilling ℂ (ℂ ⊗[ℝ] g)] {P : CartanPair A g}
  (D : CompactWeightData P) (Q : ProperThetaStableParabolic P B)
local notation "𝔤" => ℂ ⊗[ℝ] g

/-- The compact Cartan centralizes its grading, hence lifts to the Lie
algebra of the compact Levi. This applies to any parabolic containing it. -/
theorem exists_tangent (h : ∀ T : D.h, T.val.val ∈ Q.C.h) :
    ∃ t : D.h →ₗ[ℂ] AlgebraicGroupLieAlgebra ℂ B,
      ∀ T : D.h, (Q.leviPair.inclusion (t T)).val = T.val.val := by
  let i : D.h →ₗ[ℂ] 𝔤 := P.k.incl.toLinearMap.comp D.h.incl.toLinearMap
  let f := Q.ambientPair.inclusion.toLinearMap
  have hr (T : D.h) : i T ∈ LinearMap.range f := by
    obtain ⟨d,hd⟩ := show i T ∈ P.inclusion.range from by
      rw [P.range_eq_fixed]
      exact T.val.property
    change P.inclusion d = i T at hd
    have hz : ⁅P.inclusion d,Q.grading.val⁆ = 0 := by
      rw [hd]
      exact congrArg Subtype.val (LieModule.IsTrivial.trivial
        (D.includeInCartan Q.C h T) Q.grading)
    obtain ⟨E,hE⟩ := (ABPTV.compact_stabilizer_tangent Q d).mpr hz
    refine ⟨E,?_⟩
    change Q.ambientPair.inclusion E = i T
    rw [Q.ambient_inclusion,LieHom.comp_apply,hE,hd]
  obtain ⟨s,hs⟩ := f.rangeRestrict.exists_rightInverse_of_surjective f.range_rangeRestrict
  let t := s.comp (i.codRestrict (LinearMap.range f) hr)
  refine ⟨t,fun T ↦ ?_⟩
  change (Q.l.incl.comp Q.leviPair.inclusion) (t T) = i T
  rw [Q.levi_inclusion]
  exact congrArg Subtype.val (LinearMap.congr_fun hs ⟨i T,hr T⟩)

end ClassicalFPP.CompactWeightData
