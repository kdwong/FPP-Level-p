import AlgebraicFPP.Symplectic.InducingUniqueness
import AlgebraicFPP.Symplectic.PairStages
import AlgebraicFPP.Symplectic.PrescribedSubquotient
import AlgebraicFPP.HCSelectedBottomLayerBoundaryGrading
import ClassicalFPP.NestedRelativeGrading
import ClassicalFPP.LowestTypeShiftCompactCoroot
import ClassicalFPP.ConnectedPairCentralCharacter
import ClassicalFPP.LeviInfinitesimalParameter
import ClassicalFPP.SectionFourRelativeLowestTypeCorrespondence

/-! Recovery of the inducing module from an intermediate constituent. -/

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


variable {X : HC.{u} ρP.pair} {μ α : C₁.Weight}

/-- Suppose that the outer inducing module occurs as a subquotient of the relative
induction of an irreducible Harish–Chandra module in the fine packet. The ambient
module is then a subquotient of the induction of this fine module. -/
theorem ambient_of_relative
    (δ : CompactType A₀) (hX : (ABPTV.inCoordinates ρP X).IsIrreducible)
    (hδ : δ.Occurs (ABPTV.inCoordinates (P := P.pairCoordinates) ρP X).coaction) (hμ : D.IsHighestWeight δ μ)
    (Z₂ : ABPTV.CorrespondingLeviDatum C₂ X μ α)
    (W : Representations.{u} Q₁.leviPair) (hWHC : W.IsHarishChandra)
    (lam : Module.Dual ℂ Q₁.C.h) (hχ : Q₁.HasLeviInfinitesimalCharacter W lam)
    (τ : LeviCompactType B₁) (ξ : C₁.Weight)
    (hlow : C₁.IsLeviLowest W τ ξ)
    (hs : Representations.IsSubquotient Z₂.inducing (U W)) :
    Nonempty (ABPTV.BottomLayerSubquotient Q₁ W X) := by
  letI : FiniteDimensional ℂ (AlgebraicGroupLieAlgebra ℂ B₂) := Q₂.compactLeviTangent_finiteDimensional
  have h0 := N.relativeRightInduction_gradingInOuterLevi C₁ C₂ W lam hχ τ ξ
    hlow.2.1 hlow.1 (R).degree
  have hZ (x : Z₂.inducing.V) :
      Z₂.inducing.action Q₂.gradingInLevi x = (ξ C₂.compactGrading) • x := by
    obtain ⟨M,i,q,hi,hq⟩ := hs
    have hM (y : M.V) : M.action Q₂.gradingInLevi y = (ξ C₂.compactGrading) • y := by
      apply hi
      exact ((morphism_intertwines i).1 Q₂.gradingInLevi y).trans
        ((h0 _).trans ((linearMap i).map_smul _ _).symm)
    obtain ⟨y,rfl⟩ := hq x
    exact ((morphism_intertwines q).1 Q₂.gradingInLevi y).symm.trans
      ((congrArg (linearMap q) (hM y)).trans ((linearMap q).map_smul _ _))
  have he := C₂.grading_scalar_eq_of_leviHighestWeight Z₂.inducing Z₂.lowestType
    Z₂.lowestWeight Z₂.lowest.2.1 Z₂.lowest.1 (ξ C₂.compactGrading) hZ
  have hscalar (x : (U W).V) : (U W).action Q₂.gradingInLevi x =
      (Z₂.lowestWeight C₂.compactGrading) • x :=
    (h0 x).trans (congrArg (fun s : ℂ ↦ s • x) he)
  obtain ⟨Eₐ⟩ := nonempty_finiteCoalgebraDecomposition C₂.ambientPoints C₂.ambient_isLinearlyReductive
  obtain ⟨E₂⟩ := nonempty_finiteCoalgebraDecomposition C₂.leviPoints C₂.levi_isLinearlyReductive
  obtain ⟨M,i,q,hi,hq⟩ := C₂.prescribed_induction_subquotient Eₐ E₂ (U W) Z₂.inducing
    δ Z₂.lowestType Z₂.lowestWeight (Z₂.weight_shift ▸ hμ) Z₂.lowest.2.1 hscalar
    (N.relative_finite C₁ C₂ W hWHC lam hχ) hs X hX hδ Z₂.selected
  obtain ⟨e⟩ := N.middle_stages C₁ C₂ W hWHC lam hχ
  exact ⟨⟨M, i ≫ e.inv, q, (injective_of_mono e.inv).comp hi, hq⟩⟩

/-- Among the irreducible Harish–Chandra modules of the prescribed Levi
packet, the occurrence of the ambient constituent determines the inducing
module up to isomorphism. -/
theorem inducing_unique_of_packet
    (I : ABPTV.BottomLayerInput C₁ X)
    (Z₁ : ABPTV.CorrespondingLeviDatum C₁ X I.weight I.lambdaA)
    (W : Representations.{u} Q₁.leviPair)
    (hW : InLeviAdmissiblePacket C₁ (I.lambdaA - Q₁.rhoU.comp C₁.includeCompact) W)
    (hs : Representations.IsSubquotient X.obj
      (Q₁.rightCohomologicalInduction Q₁.degree W)) :
    Nonempty (Z₁.inducing ≅ W) := by
  obtain ⟨hWHC,hWi,τ,ξ,hlow,hproj⟩ := hW
  obtain ⟨ψ,hψ⟩ := C₁.exists_infinitesimalCharacter_of_leviIrreducible W hWi
  obtain ⟨lam,hχ⟩ := Q₁.exists_leviInfinitesimalParameter W ψ hψ
  obtain ⟨M,i,q,hi,hq⟩ := hs
  let F : ABPTV.BottomLayerSubquotient Q₁ W X := ⟨M,i,q,hi,hq⟩
  letI : FiniteDimensional ℂ (AlgebraicGroupLieAlgebra ℂ B₁) := Q₁.compactLeviTangent_finiteDimensional
  obtain ⟨Eₐ⟩ := nonempty_finiteCoalgebraDecomposition C₁.ambientPoints C₁.ambient_isLinearlyReductive
  obtain ⟨E₁⟩ := nonempty_finiteCoalgebraDecomposition C₁.leviPoints C₁.levi_isLinearlyReductive
  let η := ξ + C₁.noncompactShift
  have hη := (C₁.isLambdaA_of_leviLambdaA_of_weightShift ξ η I.lambdaA hproj rfl
    I.projection.2.1 I.contains).1
  obtain ⟨σ,ζ,ho,hσ,he,_⟩ := C₁.selected_highestWeight_inverse_of_same_lambdaA_hc Eₐ E₁
    W F lam hχ τ ξ hlow.2.1 hlow.1 η rfl I.lowestType I.weight I.lambdaA I.highest
    I.lowest.1 hη I.projection I.contains
  have ewt : Z₁.lowestWeight = ζ := add_right_cancel (Z₁.weight_shift.symm.trans he)
  have hoc := C₁.leviType_occurs_of_same_highestWeight W Z₁.lowestType σ ζ
    (ewt ▸ Z₁.lowest.2.1) hσ ho
  exact C₁.inducing_unique_of_occurrence I Z₁ W hWi hoc F lam hχ hWHC

/-- If the relative induction of a member of the fine packet contains the
outer inducing module, then that member is the inducing module attached
to the given ambient lowest type. -/
theorem recover_inducing
    (δ : CompactType A₀) (hX : (ABPTV.inCoordinates ρP X).IsIrreducible)
    (hδ : D.IsLowest (ABPTV.inCoordinates ρP X).coaction δ) (hμ : D.IsHighestWeight δ μ)
    (ha : C₁.IsLambdaA μ α) (hc₁ : C₁.ContainsLambdaAParabolic α)
    (Z₁ : ABPTV.CorrespondingLeviDatum C₁ X μ α)
    (Z₂ : ABPTV.CorrespondingLeviDatum C₂ X μ α)
    (W : Representations.{u} Q₁.leviPair)
    (hW : InLeviAdmissiblePacket C₁ (α - Q₁.rhoU.comp C₁.includeCompact) W)
    (hs : Representations.IsSubquotient Z₂.inducing (U W)) :
    Nonempty (Z₁.inducing ≅ W) := by
  obtain ⟨hWHC,hWi,τ,ξ,hlow,hproj⟩ := hW
  obtain ⟨ψ,hψ⟩ := C₁.exists_infinitesimalCharacter_of_leviIrreducible W hWi
  obtain ⟨lam,hχ⟩ := Q₁.exists_leviInfinitesimalParameter W ψ hψ
  obtain ⟨F⟩ := N.ambient_of_relative C₁ C₂ δ hX hδ.1 hμ Z₂ W hWHC lam hχ τ ξ hlow hs
  letI : FiniteDimensional ℂ (AlgebraicGroupLieAlgebra ℂ B₁) := Q₁.compactLeviTangent_finiteDimensional
  obtain ⟨E₁⟩ := nonempty_finiteCoalgebraDecomposition C₁.leviPoints C₁.levi_isLinearlyReductive
  have hd : C₁.compactDominant μ := by
    rw [Z₁.weight_shift]
    exact C₁.determinantShift_compactDominant_of_leviLambdaA E₁ Z₁.lowestType Z₁.lowestWeight α
      Z₁.lowest.2.1 Z₁.levi_lambda ha.2.1 hc₁
  let I : ABPTV.BottomLayerInput C₁ X := ⟨δ, μ, α, hX, hδ, hμ, hd, ha, hc₁⟩
  exact inducing_unique_of_packet C₁ I Z₁ W ⟨hWHC,hWi,τ,ξ,hlow,hproj⟩
    ⟨F.source,F.inclusion,F.quotient,F.injective,F.surjective⟩

end ClassicalFPP.SectionFour.NestedNormalizedParabolicData
