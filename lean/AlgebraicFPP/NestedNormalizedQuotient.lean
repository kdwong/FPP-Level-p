import AlgebraicFPP.RelativeLeviQuotient
import AlgebraicFPP.RelativeLifts
import AlgebraicFPP.Symplectic.NestedQuotient
import ClassicalFPP.NestedParabolicDeterminants

/-! The middle degree of a nested pair lifts through normalized quotients. -/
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
  {D : CompactWeightData P} (C₁ : BottomLayerCartan D Q₁) (C₂ : BottomLayerCartan D Q₂)

theorem section_inclusion :
    N.relativeLeviInParabolic.comp Q₁.leviPair.inclusion =
      N.relative.parabolicPair.inclusion := by
  refine DFunLike.ext _ _ fun t ↦ Subtype.ext (Subtype.ext ?_)
  have h := DFunLike.congr_fun N.relative.parabolic_inclusion t
  exact (DFunLike.congr_fun Q₁.levi_inclusion t).trans
    ((N.relativeAmbient_inclusion_to_ambient t).symm.trans (congrArg Q₂.l.incl h.symm))

include C₁ C₂ in
/-- A selected simple subquotient in the middle degree survives
replacement of the fine coefficient by a normalized module above it. -/
theorem lift_normalized
    (hc : ∀ z : B₁, z*z = z → z = 0 ∨ z = 1)
    (Z : Representations.{0} Q₂.leviPair) (U : Representations.{0} Q₁.leviPair)
    (hZ : Z.IsIrreducible)
    (hs : Representations.IsSubquotient Z
      ((N.relative.rightInductionFunctor Q₂.levi_preservesBracket N.relative.degree).obj U)) :
    N.relative.LiftsFromQuotients Z U := by
  let T : Q₁.leviPair.Presentation := inferInstance
  letI := T.pair.finite
  letI : FiniteDimensional ℂ (AlgebraicGroupLieAlgebra ℂ B₁) :=
    FiniteDimensional.of_injective Q₁.leviPair.inclusion.toLinearMap T.injective
  intro V hV q hq
  have hj (x : Q₁.l) : N.relative.projection (N.relativeLeviInParabolic x) = x :=
    (N.projection_eq (N.relativeLeviInParabolic x)).trans (Q₁.projection_levis x)
  obtain ⟨W,p,hp,⟨e⟩⟩ := N.relative.recover_quotient hc N.relativeLeviInParabolic
    N.section_inclusion hj V hV U q hq
  have h : Representations.IsSubquotient Z
      (N.relative.stage.induced N.relative.degree (N.relative.normalizedInflationFunctor.obj W)) :=
    N.relative_subquotient_of_quotient C₁ C₂ hZ p hp hs
  exact h.of_isos (Iso.refl Z) ((N.relative.stage.derived N.relative.degree).mapIso
    (N.relative.stage.coinduction.mapIso e))

end SectionFour.NestedNormalizedParabolicData

end ClassicalFPP
