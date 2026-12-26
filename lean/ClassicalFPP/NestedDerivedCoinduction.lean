import ClassicalFPP.NestedNormalizedCoinduction
import ClassicalFPP.DerivedZuckermanStages
import SharedGK.DerivedTwist
import ClassicalFPP.ZuckermanDerivedLieInflation
import ClassicalFPP.ZuckermanAlongLieInclusion
import ClassicalFPP.RationalAdjointPairRestriction

noncomputable section

set_option quotPrecheck false

open CategoryTheory CategoryTheory.Limits WithConv LieAlgebra Langlands.RealCoveringGroups
open ClassicalFPP.GKModule ClassicalFPP.RationalComodule
open scoped TensorProduct

namespace ClassicalFPP.SectionFour.NestedNormalizedParabolicData

universe u

private def whiskerPair {A B B' C D : Type*}
    [Category* A] [Category* B] [Category* B'] [Category* C] [Category* D]
    {F : A ⥤ B} {G : B ⥤ C} {F' : A ⥤ B'} {G' : B' ⥤ C}
    (e : F ⋙ G ≅ F' ⋙ G') (H : C ⥤ D) : F ⋙ G ⋙ H ≅ F' ⋙ G' ⋙ H :=
  (Functor.associator F G H).symm ≪≫ Functor.isoWhiskerRight e H ≪≫
    Functor.associator F' G' H

variable {A₀ B₁ B₂ g₀ : Type u} [CommRing A₀] [HopfAlgebra ℝ A₀]
  [LieRing g₀] [LieAlgebra ℝ g₀] [FiniteDimensional ℝ g₀]
  [IsSemisimple ℝ g₀] [IsKilling ℂ (ℂ ⊗[ℝ] g₀)]
  [CommRing B₁] [HopfAlgebra ℂ B₁] [CommRing B₂] [HopfAlgebra ℂ B₂]
  {P : CartanPair A₀ g₀} {Q₁ : ProperThetaStableParabolic P B₁}
  {Q₂ : ProperThetaStableParabolic P B₂} (N : NestedNormalizedParabolicData Q₁ Q₂)

local notation "R" => N.relative
local notation "F" => N.fineOuterParabolicPair
local notation "r" => N.fineAmbientCompactRestriction
local notation "s" => N.fineOuterParabolicCompactRestriction
local notation "φ" => (R).compact.coordinate
local notation "χ₁" => N.fineOuterParabolicCharacter
local notation "χ₂" => N.outerParabolicCharacter

theorem fineOuterParabolic_preservesBracket : EnvelopingCoaction.PreservesBracket (F).adjoint :=
  EnvelopingCoaction.preservesBracket_of_injective _ _ Q₁.ambient_preservesBracket
    Q₂.q.incl Subtype.val_injective N.fineOuterParabolic_adjoint

local notation "C₁" => RationalCoinduction.lieCoinductionFunctor Q₂.q Q₁.ambientPair F
  Q₁.ambient_preservesBracket N.fineOuterParabolic_adjoint N.fineOuterParabolic_inclusion
local notation "C₂" => Q₂.lieCoinductionFunctor
local notation:max "Γg" n:arg => zuckermanDerived Q₂.ambient_preservesBracket Q₁.ambient_preservesBracket
  (φ).toCoalgHom.toLinearMap n
local notation:max "Γq" n:arg => zuckermanDerived Q₂.parabolic_preservesBracket N.fineOuterParabolic_preservesBracket
  (φ).toCoalgHom.toLinearMap n
local notation "Infl" => restrictLieFunctor Q₂.projection N.outerProjection_inclusion N.outerProjection_adjoint
local notation "Tw" => characterTwistFunctor

/-- Coinduction from the outer parabolic is exact with the fine compact
group, using normalized averaging for that group. -/
theorem fineOuterCoinduction_preservesHomology
    (hp : AlgebraicPointsSeparate B₁) (l : WithConv (B₁ →ₗ[ℂ] ℂ))
    (hl : CompactHecke.IsLeftIntegral l) (h₁ : l (1 : B₁) = 1) :
    (C₁).PreservesHomology := by
  let b := RationalCoinduction.lieCoinductionAdjunction Q₂.q Q₁.ambientPair F
    Q₁.ambient_preservesBracket N.fineOuterParabolic_adjoint N.fineOuterParabolic_inclusion
  letI : (C₁).IsRightAdjoint := b.isRightAdjoint
  letI : (C₁).PreservesEpimorphisms := Q₁.ambientLieCoinduction_preservesEpimorphisms Q₂.q F
    N.fineOuterParabolic_adjoint N.fineOuterParabolic_inclusion hp l hl h₁
  exact Functor.preservesHomology_of_preservesEpis_and_kernels _

/-- Changing the compact group from the fine to the outer group after
coinduction is the same as changing it on the outer parabolic first. -/
def fineOuterCoinduction_derivedZuckermanIso
    (hp₁ : AlgebraicPointsSeparate B₁) (l₁ : WithConv (B₁ →ₗ[ℂ] ℂ))
    (hl₁ : CompactHecke.IsLeftIntegral l₁) (h₁ : l₁ (1 : B₁) = 1)
    (hp₂ : AlgebraicPointsSeparate B₂) (l₂ : WithConv (B₂ →ₗ[ℂ] ℂ))
    (hl₂ : CompactHecke.IsLeftIntegral l₂) (h₂ : l₂ (1 : B₂) = 1) (n : ℕ) :
    (C₁) ⋙ Γg n ≅ Γq n ⋙ (C₂) :=
  (zuckermanDerivedLieCoinductionIso Q₂.q r s rfl
    Q₂.ambient_preservesBracket Q₁.ambient_preservesBracket
    Q₂.parabolic_preservesBracket N.fineOuterParabolic_preservesBracket
    Q₂.parabolic_adjoint N.fineOuterParabolic_adjoint
    Q₂.parabolic_inclusion N.fineOuterParabolic_inclusion
    (Q₂.parabolicLieCoinduction_preservesHomology hp₂ l₂ hl₂ h₂)
    (N.fineOuterCoinduction_preservesHomology hp₁ l₁ hl₁ h₁) n).symm

private theorem outerCharacter_compatible :
    PairCharactersCompatible χ₂ χ₁ LieHom.id (φ).toAlgHom := ⟨rfl, fun _ ↦ rfl⟩

private def outerParabolicTwistInflationIso :
    Q₂.parabolicInflationFunctor ⋙ Tw χ₂ ≅ Tw Q₂.radicalPairCharacter ⋙ Q₂.parabolicInflationFunctor := by
  refine NatIso.ofComponents («F» := Q₂.parabolicInflationFunctor ⋙ Tw χ₂)
    (G := Tw Q₂.radicalPairCharacter ⋙ Q₂.parabolicInflationFunctor)
    (fun W ↦ isoOfLinearEquiv (LinearEquiv.refl ℂ W.V) ⟨?_, ?_⟩)
    (fun {_ _} _ ↦ hom_ext rfl)
  · intro x v
    let w : W.V := v
    exact (pairCharacterTwist_action χ₂ (Q₂.inflateParabolic W) x w).trans
      (pairCharacterTwist_action Q₂.radicalPairCharacter W (Q₂.projection x) w).symm
  · change ((Tw Q₂.radicalPairCharacter ⋙ Q₂.parabolicInflationFunctor).obj W).coact.comp LinearMap.id =
      (TensorProduct.map LinearMap.id LinearMap.id).comp
        ((Q₂.parabolicInflationFunctor ⋙ Tw χ₂).obj W).coact
    rw [TensorProduct.map_id, LinearMap.id_comp, LinearMap.comp_id] <;> rfl

/-- After the first derived compact change, the outer coinduction and
the outer determinant twist may both be taken after the derived compact
change on the outer parabolic. -/
def fineNormalizedInnerCohomologyIso
    (hu : Q₂.u ≤ Q₁.u)
    (hsum : Q₁.u.toSubmodule = Q₂.u.toSubmodule ⊔ (Q₁.u.toSubmodule ⊓ Q₂.l.toSubmodule))
    (hp₁ : AlgebraicPointsSeparate B₁) (l₁ : WithConv (B₁ →ₗ[ℂ] ℂ))
    (hl₁ : CompactHecke.IsLeftIntegral l₁) (h₁ : l₁ (1 : B₁) = 1)
    (hp₂ : AlgebraicPointsSeparate B₂) (l₂ : WithConv (B₂ →ₗ[ℂ] ℂ))
    (hl₂ : CompactHecke.IsLeftIntegral l₂) (h₂ : l₂ (1 : B₂) = 1) (n : ℕ) :
    Q₁.normalizedCoinductionFunctor ⋙ Γg n ≅
      (R).normalizedCoinductionFunctor ⋙ (Infl) ⋙ (Γq n) ⋙ (Tw χ₂) ⋙ (C₂) := by
  let D := (R).normalizedCoinductionFunctor
  let W := D ⋙ (Infl) ⋙ Tw χ₁
  let E₁ := N.fineOuterCoinduction_derivedZuckermanIso hp₁ l₁ hl₁ h₁ hp₂ l₂ hl₂ h₂ n
  let E₂ := (zuckermanDerivedCharacterTwistIso s Q₂.parabolic_preservesBracket χ₂ χ₁
    N.outerCharacter_compatible N.fineOuterParabolic_preservesBracket n).symm
  let E₀ : Q₁.normalizedCoinductionFunctor ≅ W ⋙ C₁ :=
    N.normalizedCoinductionStagesIso hu hsum hp₁
  exact Functor.isoWhiskerRight E₀ (Γg n) ≪≫ Functor.associator W C₁ (Γg n) ≪≫
    Functor.isoWhiskerLeft W E₁ ≪≫ Functor.associator D ((Infl) ⋙ Tw χ₁) (Γq n ⋙ C₂) ≪≫
    Functor.isoWhiskerLeft D (Functor.associator (Infl) (Tw χ₁) (Γq n ⋙ C₂) ≪≫
      Functor.isoWhiskerLeft (Infl) (whiskerPair E₂ C₂))

private theorem outerParabolic_adjointDifferential (D : AlgebraicGroupLieAlgebra ℂ B₂) (x : Q₂.q) :
    LinearMap.tensorComponent (tangentFunctional B₂ D) (Q₂.parabolicPair.adjoint.coact x) =
      ⁅Q₂.parabolicPair.inclusion D, x⁆ :=
  adjointDifferential_of_injective Q₂.ambientPair Q₂.parabolicPair Q₂.q.incl (show Function.Injective Q₂.q.incl from Subtype.val_injective)
    Q₂.parabolic_inclusion Q₂.parabolic_adjoint Q₂.ambient_adjoint_differential D x

private theorem fineOuterParabolic_adjointDifferential (D : AlgebraicGroupLieAlgebra ℂ B₁) (x : Q₂.q) :
    LinearMap.tensorComponent (tangentFunctional B₁ D) ((F).adjoint.coact x) = ⁅(F).inclusion D, x⁆ :=
  adjointDifferential_of_injective Q₁.ambientPair F Q₂.q.incl (show Function.Injective Q₂.q.incl from Subtype.val_injective)
    N.fineOuterParabolic_inclusion N.fineOuterParabolic_adjoint Q₁.ambient_adjoint_differential D x

/-- The inner derived compact change on the inflated module is inflation
of the inner derived compact change on the outer Levi pair. -/
def fineInflation_derivedZuckermanIso (hp₁ : AlgebraicPointsSeparate B₁)
    (hp₂ : AlgebraicPointsSeparate B₂) (n : ℕ) :
    zuckermanDerived Q₂.levi_preservesBracket (R).ambient_bracket (φ).toCoalgHom.toLinearMap n ⋙
      Q₂.parabolicInflationFunctor ≅ (Infl) ⋙ Γq n := by
  let j := LieSubalgebra.inclusion Q₂.levi_le_parabolic
  have hj : Function.Injective j := LieSubalgebra.inclusion_injective Q₂.levi_le_parabolic
  have hJ := RationalInduction.restrictLieAlong_preservesInjectiveObjects j hj hp₁
    N.outerSection_inclusion N.outerSection_adjoint N.fineOuterParabolic_preservesBracket
    N.fineOuterParabolic_adjointDifferential
  let ξ := RationalInduction.zuckermanLieRestrictionAlongIso j hj hp₂ hp₁
    Q₂.parabolicLevi_inclusion Q₂.parabolicLevi_adjoint N.outerSection_inclusion N.outerSection_adjoint
    s (R).compact rfl Q₂.parabolic_preservesBracket N.fineOuterParabolic_preservesBracket
    Q₂.levi_preservesBracket (outerParabolic_adjointDifferential (Q₂ := Q₂))
    N.fineOuterParabolic_adjointDifferential
  exact zuckermanDerivedInflationIso s (R).compact rfl Q₂.parabolic_preservesBracket
    Q₂.levi_preservesBracket Q₂.projection Q₂.parabolic_projection_inclusion Q₂.projection_rational
    N.outerProjection_inclusion N.outerProjection_adjoint j Q₂.parabolicLevi_inclusion
    Q₂.parabolicLevi_adjoint Q₂.projection_levis hp₂ N.fineOuterParabolic_preservesBracket
    (R).ambient_bracket N.outerSection_inclusion N.outerSection_adjoint n hJ ξ

/-- Every cohomology object of the first compact step on the original
fine normalized coinduction is the outer normalized coinduction of the
corresponding relative right cohomology. -/
def normalizedInnerCohomologyNatIso
    (hu : Q₂.u ≤ Q₁.u)
    (hsum : Q₁.u.toSubmodule = Q₂.u.toSubmodule ⊔ (Q₁.u.toSubmodule ⊓ Q₂.l.toSubmodule))
    (hp₁ : AlgebraicPointsSeparate B₁) (l₁ : WithConv (B₁ →ₗ[ℂ] ℂ))
    (hl₁ : CompactHecke.IsLeftIntegral l₁) (h₁ : l₁ (1 : B₁) = 1)
    (hp₂ : AlgebraicPointsSeparate B₂) (l₂ : WithConv (B₂ →ₗ[ℂ] ℂ))
    (hl₂ : CompactHecke.IsLeftIntegral l₂) (h₂ : l₂ (1 : B₂) = 1)
    (n : ℕ) :
    Q₁.normalizedCoinductionFunctor ⋙ Γg n ≅
      (R).rightInductionFunctor Q₂.levi_preservesBracket n ⋙ Q₂.normalizedCoinductionFunctor := by
  let D := (R).normalizedCoinductionFunctor
  let G := zuckermanDerived Q₂.levi_preservesBracket (R).ambient_bracket (φ).toCoalgHom.toLinearMap n
  let W := D ⋙ G
  let E₀ := N.fineNormalizedInnerCohomologyIso hu hsum hp₁ l₁ hl₁ h₁ hp₂ l₂ hl₂ h₂ n
  let E₁ := (N.fineInflation_derivedZuckermanIso hp₁ hp₂ n).symm
  let T := Q₂.parabolicInflationFunctor
  exact E₀ ≪≫ Functor.isoWhiskerLeft D (whiskerPair E₁ (Tw χ₂ ⋙ C₂)) ≪≫
    (Functor.associator D G (T ⋙ Tw χ₂ ⋙ C₂)).symm ≪≫
    Functor.isoWhiskerLeft W ((Functor.associator T (Tw χ₂) C₂).symm ≪≫
      Functor.isoWhiskerRight N.outerParabolicTwistInflationIso C₂ ≪≫
      Q₂.normalizedCoinductionAdjointComparison)

def normalizedInnerCohomologyIso
    (hu : Q₂.u ≤ Q₁.u)
    (hsum : Q₁.u.toSubmodule = Q₂.u.toSubmodule ⊔ (Q₁.u.toSubmodule ⊓ Q₂.l.toSubmodule))
    (hp₁ : AlgebraicPointsSeparate B₁) (l₁ : WithConv (B₁ →ₗ[ℂ] ℂ))
    (hl₁ : CompactHecke.IsLeftIntegral l₁) (h₁ : l₁ (1 : B₁) = 1)
    (hp₂ : AlgebraicPointsSeparate B₂) (l₂ : WithConv (B₂ →ₗ[ℂ] ℂ))
    (hl₂ : CompactHecke.IsLeftIntegral l₂) (h₂ : l₂ (1 : B₂) = 1)
    (Z : GKModule.{u} Q₁.leviPair) (n : ℕ) :
    (Γg n).obj (Q₁.normalizedCoinduced.{u, u, u} Z) ≅
      Q₂.normalizedCoinduced.{u, u, u} (((R).rightInductionFunctor Q₂.levi_preservesBracket n).obj Z) :=
  (N.normalizedInnerCohomologyNatIso hu hsum hp₁ l₁ hl₁ h₁ hp₂ l₂ hl₂ h₂ n).app Z

end ClassicalFPP.SectionFour.NestedNormalizedParabolicData
