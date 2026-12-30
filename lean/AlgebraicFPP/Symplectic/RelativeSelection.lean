import AlgebraicFPP.Symplectic.RelativeRecovery
import AlgebraicFPP.HCProjectedRelativeInducingType

/-! Selection of the inducing module at an intermediate Levi subgroup. -/

noncomputable section
open CategoryTheory CategoryTheory.Limits LieAlgebra Langlands.RealCoveringGroups
open TauCeti.Comodule ClassicalFPP.Representations ClassicalFPP.RationalComodule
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


variable {X : HC.{u} ρP.pair} (I : ABPTV.BottomLayerInput C₂ X)
  (Z₁ : ABPTV.CorrespondingLeviDatum C₁ X I.weight I.lambdaA)
  (Z₂ : ABPTV.CorrespondingLeviDatum C₂ X I.weight I.lambdaA)

/-- The two highest weights have the same value on the grading element of
the outer parabolic, since the intervening roots vanish there. -/
theorem selected_relative_grading (x : (U Z₁.inducing).V) :
    (U Z₁.inducing).action Q₂.gradingInLevi x = (Z₂.lowestWeight C₂.compactGrading) • x := by
  letI : FiniteDimensional ℂ (AlgebraicGroupLieAlgebra ℂ B₂) := Q₂.compactLeviTangent_finiteDimensional
  have hu := Q₁.nested_radical_le Q₂ N.commonCartan N.levi_le
  have hs := Q₁.nested_radical_split Q₂ N.commonCartan N.levi_le N.parabolic_le
  have ht := noncompactShift_eq_on_outerGrading C₁ C₂ hu hs
  have hw : Z₁.lowestWeight C₂.compactGrading = Z₂.lowestWeight C₂.compactGrading := by
    have he := LinearMap.congr_fun (Z₁.weight_shift.symm.trans Z₂.weight_shift) C₂.compactGrading
    change Z₁.lowestWeight C₂.compactGrading + C₁.noncompactShift C₂.compactGrading =
      Z₂.lowestWeight C₂.compactGrading + C₂.noncompactShift C₂.compactGrading at he
    rw [ht] at he
    exact add_right_cancel he
  exact (N.relativeRightInduction_gradingInOuterLevi C₁ C₂ Z₁.inducing Z₁.parameter
    Z₁.character Z₁.lowestType Z₁.lowestWeight Z₁.lowest.2.1 Z₁.lowest.1 (R).degree x).trans
      (congrArg (fun s : ℂ ↦ s • x) hw)

/-- The constituent with the prescribed ambient compact type is unique for
any choice of corresponding fine inducing module. -/
theorem selected_fine_unique (h23 : ABPTV.Theorem23Statement P)
    (ha : C₁.IsLambdaA I.weight I.lambdaA) (hc₁ : C₁.ContainsLambdaAParabolic I.lambdaA)
    (Y : Representations.{u} P.pairCoordinates)
    (hi : Y.IsIrreducible) (ho : I.lowestType.Occurs Y.coaction)
    (hs : Representations.IsSubquotient Y (Q₁.rightCohomologicalInduction Q₁.degree Z₁.inducing)) :
    Nonempty ((ABPTV.inCoordinates ρP X) ≅ Y) := by
  have h := (h23.1 _ X D Q₁ C₁ I.lowestType I.weight I.lambdaA
    I.irreducible I.lowest I.highest ha hc₁).choose_spec
  obtain ⟨e⟩ := h.2.2.1 Z₁
  let f := (Q₁.rightCohomologicalInductionFunctor Q₁.degree).mapIso e
  obtain ⟨M,i,q,hm,hq⟩ := hs
  exact h.2.2.2 Y hi ⟨M, i ≫ f.inv, q, (injective_of_mono f.inv).comp hm, hq⟩ ho

/-- The outer inducing module is a subquotient of the relative induction
of the fine one. This holds for any two corresponding Levi data attached
to the same ambient lowest type. -/
theorem selected_relative (h23 : ABPTV.Theorem23Statement P)
    (ha : C₁.IsLambdaA I.weight I.lambdaA) (hc₁ : C₁.ContainsLambdaAParabolic I.lambdaA) :
    RelativePacketSubquotient N C₂ (I.lambdaA - Q₂.rhoU.comp C₂.includeCompact)
      Z₁.inducing Z₂.inducing := by
  obtain ⟨e⟩ := N.middle_stages C₁ C₂ Z₁.inducing Z₁.harishChandra Z₁.parameter Z₁.character
  have hδ : D.IsHighestWeight I.lowestType (Z₂.lowestWeight + C₂.noncompactShift) :=
    Z₂.weight_shift ▸ I.highest
  obtain ⟨Y,hY,hi,ho,hs,⟨S⟩⟩ := C₂.exists_intermediate_of_inductionIso_hc (X := X)
    (U Z₁.inducing) I.lowestType Z₂.lowestType Z₂.lowestWeight hδ Z₂.lowest.2.1 I.lowest.1
    (N.selected_relative_grading C₁ C₂ I Z₁ Z₂)
    (N.relative_finite C₁ C₂ Z₁.inducing Z₁.harishChandra Z₁.parameter Z₁.character)
    _ e Z₁.selected (selected_fine_unique C₁ C₂ I Z₁ h23 ha hc₁)
  obtain ⟨ψ,hψ⟩ := C₂.exists_infinitesimalCharacter_of_leviIrreducible Y hi
  obtain ⟨lam,hχ⟩ := Q₂.exists_leviInfinitesimalParameter Y ψ hψ
  obtain ⟨f⟩ := C₂.inducing_unique_of_occurrence I Z₂ Y hi ho S lam hχ hY
  obtain ⟨M,i,q,hm,hq⟩ := hs
  exact ⟨⟨M, i, q ≫ f.inv, hm, (surjective_of_epi f.inv).comp hq⟩,
    Z₂.lowestType, Z₂.lowestWeight, Z₂.lowest.1, Z₂.lowest.2.1, Z₂.levi_lambda⟩

end ClassicalFPP.SectionFour.NestedNormalizedParabolicData
