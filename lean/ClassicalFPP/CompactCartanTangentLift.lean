import ClassicalFPP.CompactLeviTangentDimension
import Mathlib.Algebra.Module.Projective

/-! Linear lifting of a compact Cartan contained in a Levi algebra. -/

noncomputable section
open LieAlgebra Langlands.RealCoveringGroups ClassicalFPP.RationalComodule
open scoped TensorProduct

set_option autoImplicit false
set_option maxHeartbeats 400000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.ProperThetaStableParabolic

universe u
variable {A₀ B g₀ : Type u} [CommRing A₀] [HopfAlgebra ℝ A₀]
  [LieRing g₀] [LieAlgebra ℝ g₀] [FiniteDimensional ℝ g₀] [IsSemisimple ℝ g₀]
  [IsKilling ℂ (ℂ ⊗[ℝ] g₀)] [CommRing B] [HopfAlgebra ℂ B]
  {P : CartanPair A₀ g₀} (Q : ProperThetaStableParabolic P B)

/-- Any compact Lie subalgebra contained in the Levi has a linear lift
to the tangent algebra of the actual compact Levi group. -/
theorem exists_linear_compactLeviTangent
    (hC : AlgebraicPointsSeparate (ℂ ⊗[ℝ] A₀)) (t : LieSubalgebra ℂ P.k)
    (ht : ∀ x : t, ((x.val : P.k) : ℂ ⊗[ℝ] g₀) ∈ Q.l) :
    ∃ j : t →ₗ[ℂ] AlgebraicGroupLieAlgebra ℂ B,
      ∀ x : t, (Q.leviPair.inclusion (j x) : ℂ ⊗[ℝ] g₀) =
        ((x.val : P.k) : ℂ ⊗[ℝ] g₀) := by
  let j := Q.l.incl.toLinearMap.comp Q.leviPair.inclusion.toLinearMap
  let ι := P.k.incl.toLinearMap.comp t.incl.toLinearMap
  have hr (x : t) : ι x ∈ j.range := by
    have hx : x.val ∈ (Q.compactLeviTangent hC).toSubmodule := by
      rw [Q.compactLeviTangent_toSubmodule hC]
      exact ht x
    obtain ⟨D, hD⟩ := hx
    exact ⟨D, (DFunLike.congr_fun Q.levi_inclusion D).trans
      ((DFunLike.congr_fun (Q.compactLieAtLeviGroup_inclusion hC) D).symm.trans
        (congrArg Subtype.val hD))⟩
  let f := ι.codRestrict j.range hr
  obtain ⟨s, hs⟩ := Module.projective_lifting_property j.rangeRestrict f
    (fun ⟨v, hv⟩ ↦ by
      obtain ⟨w, hw⟩ := hv
      exact ⟨w, Subtype.ext hw⟩)
  refine ⟨s, fun x ↦ ?_⟩
  change j (s x) = ι x
  exact congrArg Subtype.val (LinearMap.congr_fun hs x)

end ClassicalFPP.ProperThetaStableParabolic
