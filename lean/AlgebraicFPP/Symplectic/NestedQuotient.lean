import AlgebraicFPP.Symplectic.RelativeQuotient
import ClassicalFPP.NestedRelativeRightVanishing

/-! The relative middle degree for two nested parabolics preserves quotients. -/

noncomputable section
open CategoryTheory CategoryTheory.Limits LieAlgebra Langlands.RealCoveringGroups
open WithConv TauCeti.Comodule ClassicalFPP.Representations ClassicalFPP.RationalComodule
open Langlands.HarishChandra
open scoped TensorProduct Classical
set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 1100000
set_option maxRecDepth 3800
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.SectionFour.NestedNormalizedParabolicData

attribute [local instance 100] LieRing.ofAssociativeRing
universe u

variable {A₀ B₁ B₂ g₀ : Type u} [CommRing A₀] [HopfAlgebra ℝ A₀]
  [LieRing g₀] [LieAlgebra ℝ g₀] [FiniteDimensional ℝ g₀]
  [IsSemisimple ℝ g₀] [IsKilling ℂ (ℂ ⊗[ℝ] g₀)]
  [CommRing B₁] [HopfAlgebra ℂ B₁] [CommRing B₂] [HopfAlgebra ℂ B₂]
  {P : CartanPair A₀ g₀} [ρP : P.pairCoordinates.Presentation]
  {Q₁ : ProperThetaStableParabolic P B₁} [Q₁.ambientPair.Presentation]
  {Q₂ : ProperThetaStableParabolic P B₂} [Q₂.ambientPair.Presentation]
  (N : NestedNormalizedParabolicData Q₁ Q₂)
  {D : CompactWeightData P} (C₁ : BottomLayerCartan D Q₁) (C₂ : BottomLayerCartan D Q₂)

local notation "R" => N.relative
local notation:max "U" W:arg =>
  ((R).rightInductionFunctor Q₂.levi_preservesBracket (R).degree).obj W

local notation "𝔤" => ℂ ⊗[ℝ] g₀
local notation "p" => (R).parabolic

private theorem relativeCoinduction_epi
    (hB₁ : AlgebraicPointsSeparate B₁)
    (l₁ : WithConv (B₁ →ₗ[ℂ] ℂ)) (hl₁ : CompactHecke.IsLeftIntegral l₁) (h₁ : l₁ 1 = 1) :
    (RationalCoinduction.lieCoinductionFunctor p (R).ambientPair (R).parabolicPair
      (R).ambient_bracket (R).parabolic_adjoint (R).parabolic_inclusion).PreservesEpimorphisms := by
  have hQi : Q₂.l.incl.comp (R).ambientPair.inclusion = Q₁.ambientPair.inclusion :=
    LieHom.ext N.relativeAmbient_inclusion_to_ambient
  have hQa := N.relativeAmbient_adjoint_to_ambient
  have hQd := GKCoordinates.subpair_adjoint_differential Q₂.l.incl (show Function.Injective Q₂.l.incl from Subtype.val_injective)
    hQi hQa Q₁.ambient_adjoint_differential
  have hQc := GKCoordinates.subpair_inclusion_conjugateTangent Q₂.l.incl Subtype.val_injective hQi hQa
    (Q₁.ambientPair.inclusion_conjugateTangent Q₁.ambient_preservesBracket
      Q₁.ambient_adjoint_differential (LieAlgebra.center_eq_bot («R» := ℂ) (L := 𝔤)))
  let Kfine := (R).ambientPair.tangentImagePair hB₁ hQc
  exact RationalCoinduction.lieCoinduction_preservesEpimorphisms p
    (R).ambientPair (R).parabolicPair (R).ambient_bracket (R).parabolic_adjoint (R).parabolic_inclusion hQd
    (R).ambientPair.inclusion.range Kfine ((R).ambientPair.tangentImagePair_adjoint hB₁ hQc)
    ((R).ambientPair.tangentImagePair_inclusion hB₁ hQc)
    (R).ambientPair.inclusion.surjective_rangeRestrict hB₁ l₁ hl₁ h₁

include C₁ C₂ in
theorem relative_quotient {X Y : Representations.{u} Q₁.leviPair}
    (q : X ⟶ Y) (hq : Function.Surjective (linearMap q)) :
    Function.Surjective
      (linearMap (((R).rightInductionFunctor Q₂.levi_preservesBracket (R).degree).map q)) := by
  let I₁ := CompactHecke.normalizedLeftIntegral C₁.leviPoints C₁.levi_isLinearlyReductive
  let I₂ := CompactHecke.normalizedLeftIntegral C₂.leviPoints C₂.levi_isLinearlyReductive
  exact (R).rightInduction_surjective Q₂.levi_preservesBracket
    (N.relativeCoinduction_epi C₁.leviPoints I₁.val I₁.property.1 I₁.property.2)
    q hq (R).degree (fun Z ↦ N.relativeRightInduction_isZero_above_degree C₂.ambientPoints
      C₁.leviPoints C₂.leviPoints I₁.val I₁.property.1 I₁.property.2
      I₂.val I₂.property.1 I₂.property.2 Z _ (Nat.lt_succ_self _))

include C₁ C₂ in
/-- In particular, a simple constituent in the relative induction of
a quotient is a constituent in the relative induction of the source. -/
theorem relative_subquotient_of_quotient {X Y : Representations.{u} Q₁.leviPair}
    {Z : Representations.{u} Q₂.leviPair} (hZ : Z.IsIrreducible)
    (q : X ⟶ Y) (hq : Function.Surjective (linearMap q))
    (hs : Representations.IsSubquotient Z (U Y)) :
    Representations.IsSubquotient Z (U X) :=
  hs.of_surjective_morphism hZ _ (N.relative_quotient C₁ C₂ q hq)

end ClassicalFPP.SectionFour.NestedNormalizedParabolicData
