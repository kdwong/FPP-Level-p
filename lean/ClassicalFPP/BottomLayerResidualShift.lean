import ClassicalFPP.ExternalBottomLayer
import ClassicalFPP.CompactLeviTangentDimension

/-! Vanishing of the noncompact determinant weight on the derived compact Levi. -/

noncomputable section
open LieAlgebra LieModule Langlands.RealCoveringGroups
open scoped TensorProduct

set_option maxHeartbeats 600000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.BottomLayerCartan

attribute [local instance 100] LieRing.ofAssociativeRing

universe u
variable {A₀ B g₀ : Type u} [CommRing A₀] [HopfAlgebra ℝ A₀]
  [LieRing g₀] [LieAlgebra ℝ g₀] [FiniteDimensional ℝ g₀] [IsSemisimple ℝ g₀]
  [IsKilling ℂ (ℂ ⊗[ℝ] g₀)] [CommRing B] [HopfAlgebra ℂ B]
  {P : CartanPair A₀ g₀} {D : CompactWeightData P}
  {Q : ProperThetaStableParabolic P B} (C : BottomLayerCartan D Q)

/-- Differentiation gives an injective inclusion of the compact Levi. -/
theorem compactInclusion_injective :
    Function.Injective (Q.compactLieAtLeviGroup C.ambientPoints).inclusion := by
  intro X Y h
  have hA : Q.compactInclusion X = Q.compactInclusion Y := by
    apply P.injective_inclusion
    exact (DFunLike.congr_fun Q.ambient_inclusion X).symm.trans
      ((DFunLike.congr_fun (Q.compactLieAtLeviGroup_inclusion C.ambientPoints) X).symm.trans
        ((congrArg P.k.incl h).trans
          ((DFunLike.congr_fun (Q.compactLieAtLeviGroup_inclusion C.ambientPoints) Y).trans
            (DFunLike.congr_fun Q.ambient_inclusion Y))))
  apply tangentFunctional_injective
  ext b
  obtain ⟨a, rfl⟩ := Q.restriction_surjective b
  exact (LinearMap.congr_fun (Q.compact_differential X) a).symm.trans
    ((congrArg (fun Z ↦ tangentFunctional (ℂ ⊗[ℝ] A₀) Z a) hA).trans
      (LinearMap.congr_fun (Q.compact_differential Y) a))

/-- The determinant weight of the noncompact radical vanishes on a Cartan
direction which is a bracket of two elements of the compact Levi. -/
theorem noncompactShift_eq_zero_of_bracket (T : D.h) (x y : P.k)
    (hx : (x : ℂ ⊗[ℝ] g₀) ∈ Q.l) (hy : (y : ℂ ⊗[ℝ] g₀) ∈ Q.l)
    (hxy : ⁅x, y⁆ = (T : P.k)) : C.noncompactShift T = 0 := by
  let ι := (Q.compactLieAtLeviGroup C.ambientPoints).inclusion
  have hx' : x ∈ (Q.compactLeviTangent C.ambientPoints).toSubmodule := by
    rw [Q.compactLeviTangent_toSubmodule C.ambientPoints]
    exact hx
  have hy' : y ∈ (Q.compactLeviTangent C.ambientPoints).toSubmodule := by
    rw [Q.compactLeviTangent_toSubmodule C.ambientPoints]
    exact hy
  obtain ⟨X, hX⟩ := hx'
  obtain ⟨Y, hY⟩ := hy'
  change ι X = x at hX
  change ι Y = y at hY
  have hT : ι (C.tangent T) = (T : P.k) := by
    apply Subtype.ext
    exact (DFunLike.congr_fun (Q.compactLieAtLeviGroup_inclusion C.ambientPoints) _).trans
      ((DFunLike.congr_fun Q.levi_inclusion _).symm.trans (C.tangent_eq T))
  have ht : C.tangent T = ⁅X, Y⁆ := by
    apply compactInclusion_injective C
    change ι (C.tangent T) = ι ⁅X, Y⁆
    rw [hT, LieHom.map_lie, hX, hY, hxy]
  let := Q.noncompactRadicalCoaction C.ambientPoints C.leviPoints
  change LinearMap.trace ℂ Q.noncompactRadicalSubspace
    (RationalComodule.lieAction (B := B) Q.noncompactRadicalSubspace (C.tangent T)) = 0
  rw [ht, LieHom.map_lie, LinearMap.trace_lie]

/-- If a compact root vanishes on the parabolic grading, the noncompact
determinant weight vanishes on its coroot. -/
theorem noncompactShift_coroot_eq_zero [IsKilling ℂ P.k]
    (α : D.h.root) (hα : α.1 C.compactGrading = 0) :
    C.noncompactShift (D.coroot α) = 0 := by
  obtain ⟨x, y, hxy⟩ := D.coroot_bracket α
  apply C.noncompactShift_eq_zero_of_bracket (D.coroot α) x.val y.val ?_ ?_ hxy
  · apply Q.mem_levi_iff_grading_lie_eq_zero.mpr
    have he := IsKilling.lie_eq_smul_of_mem_rootSpace x.property C.compactGrading
    rw [hα, zero_smul] at he
    have hZ : (Q.grading : ℂ ⊗[ℝ] g₀) = ((C.compactGrading : P.k) : ℂ ⊗[ℝ] g₀) :=
      (congrArg Subtype.val C.grading_eq).symm.trans (C.include_eq C.compactGrading)
    rw [hZ]
    exact congrArg P.k.incl he
  · apply Q.mem_levi_iff_grading_lie_eq_zero.mpr
    have he := IsKilling.lie_eq_smul_of_mem_rootSpace y.property C.compactGrading
    change ⁅(C.compactGrading : P.k), y.val⁆ = (-α.1 C.compactGrading) • y.val at he
    rw [hα, neg_zero, zero_smul] at he
    have hZ : (Q.grading : ℂ ⊗[ℝ] g₀) = ((C.compactGrading : P.k) : ℂ ⊗[ℝ] g₀) :=
      (congrArg Subtype.val C.grading_eq).symm.trans (C.include_eq C.compactGrading)
    rw [hZ]
    exact congrArg P.k.incl he

end ClassicalFPP.BottomLayerCartan
