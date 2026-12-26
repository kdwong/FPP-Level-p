import ClassicalFPP.CompactLeviTangentDimension
import Mathlib.Algebra.Module.Projective

noncomputable section

set_option autoImplicit false

open LieAlgebra Langlands.RealCoveringGroups ClassicalFPP.RationalComodule
open scoped TensorProduct

namespace ClassicalFPP.ProperThetaStableParabolic

universe u v

variable {A₀ B g₀ : Type u} [CommRing A₀] [HopfAlgebra ℝ A₀]
  [LieRing g₀] [LieAlgebra ℝ g₀] [FiniteDimensional ℝ g₀] [LieAlgebra.IsSemisimple ℝ g₀]
  [IsKilling ℂ (ℂ ⊗[ℝ] g₀)] [CommRing B] [HopfAlgebra ℂ B]
  {P : CartanPair A₀ g₀} (Q : ProperThetaStableParabolic P B)
  (hC : AlgebraicPointsSeparate (ℂ ⊗[ℝ] A₀))
  {T : Type v} [AddCommGroup T] [Module ℂ T]

include hC in
/-- A compact linear subspace contained in the Levi lifts to its algebraic tangent space. -/
theorem exists_compactCartanTangent (ι : T →ₗ[ℂ] P.k)
    (hι : ∀ Z, (ι Z : ℂ ⊗[ℝ] g₀) ∈ Q.l) :
    ∃ t : T →ₗ[ℂ] AlgebraicGroupLieAlgebra ℂ B,
      ((Q.l.incl.toLinearMap.comp Q.leviPair.inclusion.toLinearMap).comp t) =
        P.k.incl.toLinearMap.comp ι := by
  let j := Q.l.incl.toLinearMap.comp Q.leviPair.inclusion.toLinearMap
  let a := P.k.incl.toLinearMap.comp ι
  have hrange : a.range ≤ j.range := by
    rintro _ ⟨Z, rfl⟩
    have hZ : ι Z ∈ (Q.compactLeviTangent hC).toSubmodule := by
      rw [Q.compactLeviTangent_toSubmodule hC]
      exact hι Z
    obtain ⟨Y, hY⟩ := hZ
    refine ⟨Y, ?_⟩
    have hc := DFunLike.congr_fun (Q.compactLieAtLeviGroup_inclusion hC) Y
    have hl := DFunLike.congr_fun Q.levi_inclusion Y
    exact hl.trans (hc.symm.trans (congrArg Subtype.val hY))
  let a' : T →ₗ[ℂ] j.range := a.codRestrict j.range (fun Z ↦ hrange ⟨Z, rfl⟩)
  letI : Module.Free ℂ T := Module.Free.of_divisionRing ℂ T
  obtain ⟨t, ht⟩ := Module.projective_lifting_property j.rangeRestrict a' j.surjective_rangeRestrict
  refine ⟨t, ?_⟩
  ext Z
  exact congrArg Subtype.val (LinearMap.congr_fun ht Z)

end ClassicalFPP.ProperThetaStableParabolic
