import SharedGK.Modules.Basic
import AlgebraicFPP.OrdinaryFlagGeometry
import ClassicalFPP.PointTangentConjugation
import ClassicalFPP.CartanCompactKillingForm

noncomputable section
open LieAlgebra Langlands.RealCoveringGroups WithConv
open ClassicalFPP.RationalComodule
open scoped TensorProduct

set_option maxHeartbeats 150000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.SectionFour

attribute [local instance] LieRing.ofAssociativeRing

theorem cartanPoint_fixedInducingCompact
    {A₀ g₀ B : Type} [CommRing A₀] [HopfAlgebra ℝ A₀]
    [LieRing g₀] [LieAlgebra ℝ g₀] [FiniteDimensional ℝ g₀]
    [IsSemisimple ℝ g₀] [IsKilling ℂ (ℂ ⊗[ℝ] g₀)]
    [CommRing B] [HopfAlgebra ℂ B]
    (P : CartanPair A₀ g₀) {P₁ : GKCoordinates B (ℂ ⊗[ℝ] g₀)}
    (r : GKCoordinates.CompactRestriction P.pairCoordinates P₁)
    (e : (ℂ ⊗[ℝ] g₀) ≃ₗ⁅ℂ⁆ (ℂ ⊗[ℝ] g₀))
    (k : WithConv ((ℂ ⊗[ℝ] A₀) →ₐ[ℂ] ℂ)) (hB : AlgebraicPointsSeparate B)
    (he : ∀ x, e x = atPoint k.ofConv P.pairCoordinates.adjoint x)
    (hk : ∀ p : B →ₐ[ℂ] ℂ, Commute k (toConv (p.comp r.coordinate.toAlgHom))) :
    OrdinaryInduction.SRV.FixedInducingCompact r e := by
  apply OrdinaryInduction.SRV.fixedInducingCompact_of_point r e k hB he _ hk
  intro t
  rw [he]
  have ht : coordinateTangentMap r.coordinate t = r.tangent t := by
    apply tangentFunctional_injective
    exact (coordinateTangentMap_functional r.coordinate t).trans (r.tangent_eq t)
  have hTan := coordinateTangentMap_conjugateInclusion hB k r.coordinate r.coordinate
    (BialgHom.id ℂ B)
    (by intro p; simpa only [BialgHom.id_toAlgHom, AlgHom.comp_id] using (hk p).eq) t
  rw [coordinateTangentMap_id, LieHom.id_apply, ht] at hTan
  rw [r.inclusion_eq, LieHom.comp_apply]
  have h := P.pairCoordinates.inclusion_conjugateTangent P.preservesBracket P.adjoint_differential
    (LieAlgebra.center_eq_bot (R := ℂ) (L := ℂ ⊗[ℝ] g₀)) k (r.tangent t)
  rw [h, ← hTan]

/-- A central compact point realizing the Cartan involution fixes every
compact restriction, without a separation assumption on its coefficient algebra. -/
theorem cartanInvolution_fixedInducingCompact
    {A₀ g₀ B : Type} [CommRing A₀] [HopfAlgebra ℝ A₀]
    [LieRing g₀] [LieAlgebra ℝ g₀] [FiniteDimensional ℝ g₀]
    [IsSemisimple ℝ g₀] [IsKilling ℂ (ℂ ⊗[ℝ] g₀)]
    [CommRing B] [HopfAlgebra ℂ B]
    (P : CartanPair A₀ g₀) {P₁ : GKCoordinates B (ℂ ⊗[ℝ] g₀)}
    (r : GKCoordinates.CompactRestriction P.pairCoordinates P₁)
    (k : WithConv ((ℂ ⊗[ℝ] A₀) →ₐ[ℂ] ℂ))
    (hA : AlgebraicPointsSeparate (ℂ ⊗[ℝ] A₀))
    (hk : ∀ q, k * q = q * k)
    (he : ∀ x, atPoint k.ofConv P.pairCoordinates.adjoint x = complexificationLieEquiv P.theta x) :
    OrdinaryInduction.SRV.FixedInducingCompact r (complexificationLieEquiv P.theta) := by
  let e := complexificationLieEquiv P.theta
  refine ⟨?_, ?_⟩
  · intro t
    have hx : P₁.inclusion t ∈ P.k := by
      have hrange : P.inclusion.range = P.k := P.range_eq_fixed
      apply (congrArg (fun a : LieSubalgebra ℂ (ℂ ⊗[ℝ] g₀) ↦ P₁.inclusion t ∈ a) hrange).mp
      exact ⟨r.tangent t, (DFunLike.congr_fun r.inclusion_eq t).symm⟩
    exact P.complexificationTheta_fixed hx
  · have hc := centralPoint_colinear hA k hk P.pairCoordinates.adjoint
    have hmap : atPoint k.ofConv P.pairCoordinates.adjoint = e.toLinearEquiv.toLinearMap :=
      LinearMap.ext he
    rw [hmap] at hc
    let f := r.coordinate.toCoalgHom.toLinearMap
    have hcomm : (e.toLinearEquiv.toLinearMap.rTensor B).comp (f.lTensor (ℂ ⊗[ℝ] g₀)) =
        (f.lTensor (ℂ ⊗[ℝ] g₀)).comp (e.toLinearEquiv.toLinearMap.rTensor (ℂ ⊗[ℝ] A₀)) := by
      change (TensorProduct.map e.toLinearEquiv.toLinearMap LinearMap.id).comp
          (TensorProduct.map LinearMap.id f) =
        (TensorProduct.map LinearMap.id f).comp
          (TensorProduct.map e.toLinearEquiv.toLinearMap LinearMap.id)
      simp only [← TensorProduct.map_comp, LinearMap.comp_id, LinearMap.id_comp]
    rw [r.adjoint_eq, ← LinearMap.comp_assoc, hcomm, LinearMap.comp_assoc,
      hc, LinearMap.comp_assoc]

end ClassicalFPP.SectionFour
