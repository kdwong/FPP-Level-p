import AlgebraicFPP.CoverDirections
import ClassicalFPP.SectionFourNestedRelativeDegree
import ClassicalFPP.NestedRelativeGradedMultiplicity

/-! Compact directions of a relative parabolic in the original ambient Lie algebra. -/
noncomputable section
open CategoryTheory LieAlgebra Langlands.RealCoveringGroups WithConv Matrix
open scoped Classical TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 790000
set_option maxRecDepth 3200
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace ClassicalFPP
namespace SectionFour.NestedNormalizedParabolicData
open RationalComodule Representations
attribute [local instance 100] LieRing.ofAssociativeRing

variable {A₀ B₁ B₂ g₀ : Type} [CommRing A₀] [HopfAlgebra ℝ A₀]
  [LieRing g₀] [LieAlgebra ℝ g₀] [FiniteDimensional ℝ g₀]
  [IsSemisimple ℝ g₀] [IsKilling ℂ (ℂ ⊗[ℝ] g₀)]
  [CommRing B₁] [HopfAlgebra ℂ B₁] [CommRing B₂] [HopfAlgebra ℂ B₂]
  {P : CartanPair A₀ g₀} [P.pairCoordinates.Presentation]
  {Q₁ : ProperThetaStableParabolic P B₁} [Q₁.ambientPair.Presentation]
  {Q₂ : ProperThetaStableParabolic P B₂} [Q₂.ambientPair.Presentation]
  (N : NestedNormalizedParabolicData Q₁ Q₂)
  {B l : Type} [CommRing B] [HopfAlgebra ℂ B] [LieRing l] [LieAlgebra ℂ l]
  {T : GKCoordinates B l} [T.Presentation]
  (F : AlgebraicCover Q₂.leviPair T)

theorem relative_compact_iff (hC : AlgebraicPointsSeparate (ℂ ⊗[ℝ] A₀))
    (x : Q₂.l) (hx : x.val ∈ P.k) :
    x ∈ LinearMap.range N.relative.ambientPair.inclusion.toLinearMap ↔ x.val ∈ Q₁.l := by
  have he (t : AlgebraicGroupLieAlgebra ℂ B₁) :
      (N.relative.ambientPair.inclusion t).val = (Q₁.leviPair.inclusion t).val :=
    (N.relativeAmbient_inclusion_to_ambient t).trans
      (DFunLike.congr_fun Q₁.levi_inclusion t).symm
  constructor
  · rintro ⟨t,rfl⟩
    change (N.relative.ambientPair.inclusion t).val ∈ Q₁.l
    rw [he]
    exact (Q₁.leviPair.inclusion t).property
  intro h
  have h' : x.val ∈ LinearMap.range
      (Q₁.l.incl.toLinearMap.comp Q₁.leviPair.inclusion.toLinearMap) := by
    rw [parabolic_compactLevi_inclusion_range Q₁ hC]
    exact ⟨h,hx⟩
  obtain ⟨t,ht⟩ := h'
  exact ⟨t,Subtype.ext ((he t).trans ht)⟩

theorem relative_directions (hC : AlgebraicPointsSeparate (ℂ ⊗[ℝ] A₀))
    (X : AlgebraicGroupLieAlgebra ℂ B) :
    X ∈ F.directions N.relative.stage ↔ (F.lie (T.inclusion X)).val ∈ Q₁.l := by
  rw [AlgebraicCover.directions_iff]
  refine N.relative_compact_iff hC _ ?_
  rw [F.inclusion]
  have h : (Q₂.leviPair.inclusion (coordinateTangentMap F.coordinates X)).val ∈
      LinearMap.range (Q₂.l.incl.toLinearMap.comp Q₂.leviPair.inclusion.toLinearMap) :=
    ⟨_,rfl⟩
  rw [parabolic_compactLevi_inclusion_range Q₂ hC] at h
  exact h.2

theorem relative_parabolic_iff (x : Q₂.l) :
    x ∈ N.relative.stage.parabolic ↔ x.val ∈ Q₁.q := by
  change x ∈ N.relative.parabolic ↔ _
  rw [N.parabolic_eq]
  rfl

end SectionFour.NestedNormalizedParabolicData

end ClassicalFPP
