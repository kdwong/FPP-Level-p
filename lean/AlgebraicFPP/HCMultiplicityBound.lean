import AlgebraicFPP.HCTheorem23

/-! The compact multiplicity estimate for every dominant shift in Theorem 2.3. -/

noncomputable section

set_option quotPrecheck false
set_option maxHeartbeats 1250000
set_option maxRecDepth 4500
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open CategoryTheory LieAlgebra Langlands.RealCoveringGroups
open ClassicalFPP.Representations ClassicalFPP.RationalComodule
open scoped TensorProduct

namespace ClassicalFPP.ABPTV.CorrespondingLeviDatum

universe u

variable {A₀ B g₀ : Type u} [CommRing A₀] [HopfAlgebra ℝ A₀]
  [LieRing g₀] [LieAlgebra ℝ g₀] [FiniteDimensional ℝ g₀]
  [IsSemisimple ℝ g₀] [IsKilling ℂ (ℂ ⊗[ℝ] g₀)] [CommRing B] [HopfAlgebra ℂ B]
  {P : CartanPair A₀ g₀} [ρX : P.pairCoordinates.Presentation] {D : CompactWeightData P}
  {Q : ProperThetaStableParabolic P B} [Q.ambientPair.Presentation] {C : BottomLayerCartan D Q}
  {X : Langlands.HarishChandra.HC.{u} ρX.pair} {μ a : C.Weight}
  (Z : CorrespondingLeviDatum C X μ a)

local notation "A" => ℂ ⊗[ℝ] A₀
local notation "Y" => inCoordinates (P := P.pairCoordinates) ρX X
local notation "R" => zuckermanDerived P.preservesBracket Q.ambient_preservesBracket
  Q.restriction.toCoalgHom.toLinearMap Q.degree
local notation "J" => intertwinerImage ((R).map (Q.normalizedOppositeToCoinduced Z.inducing))

/-- Degree zero follows by identifying the comparison image. In positive degree
the restricted counit detects every nonzero compact map on the prescribed
lowest type. This gives the lower bound for the dimension of the multiplicity
space without a restriction on the projected parameter of the shifted type. -/
theorem multiplicity_le_of_selected
    (Eₐ : FiniteCoalgebraDecomposition A) (Eₗ : FiniteCoalgebraDecomposition B)
    (δ : CompactType A₀) (hX : (Y).IsIrreducible)
    (hlow : D.IsLowest (Y).coaction δ) (hδ : D.IsHighestWeight δ μ)
    («hλ» : C.IsLambdaA μ a) (hq : C.ContainsLambdaAParabolic a)
    (hselect : ∀ U : Representations.{u} P.pairCoordinates, U.IsIrreducible →
      Representations.IsSubquotient U (Q.rightCohomologicalInduction Q.degree Z.inducing) →
      δ.Occurs U.coaction → Nonempty (X.obj ≅ U))
    (hdom : C.compactDominant (Z.lowestWeight + C.noncompactShift))
    (b : Z.LeviForm) (hb : b.toForm.Nondegenerate)
    (σ : LeviCompactType B) (ζ : C.Weight) (κ : CompactType A₀)
    (hocc : σ.Occurs Z.inducing.coaction) (hσ : C.IsLeviHighestWeight σ ζ)
    (hd : C.compactDominant (ζ + C.noncompactShift))
    (hκ : D.IsHighestWeight κ (ζ + C.noncompactShift)) :
    Module.finrank ℂ (linearIntertwiners σ.action Z.inducing.coaction) ≤
      Module.finrank ℂ (linearIntertwiners κ.action (Y).coaction) := by
  have hδ' : D.IsHighestWeight δ (Z.lowestWeight + C.noncompactShift) := Z.weight_shift ▸ hδ
  rcases Nat.eq_zero_or_pos Q.degree with hz | hpos
  · have hs := C.normalizedLevi_grading_of_occurring_highestWeight Z.inducing
      Z.parameter Z.character Z.lowestType Z.lowestWeight Z.lowest.2.1 Z.lowest.1
    have hJ : (J).IsIrreducible := by
      rw [hz]
      exact Q.degreeZeroComparisonImage_isIrreducible C.ambientPoints C.ambientConnected
        hz Z.inducing Z.irreducible _ hs
    obtain ⟨e⟩ := C.exists_selectedComparisonImageIso_of_irreducible_hc Eₐ Eₗ Z.inducing hJ
      Z.parameter Z.character X δ Z.lowestType Z.lowestWeight hδ' Z.lowest.2.1 Z.lowest.1 hselect
    exact (C.selected_shifted_multiplicity_eq_of_comparisonImageIso_hc Eₐ Eₗ Z.inducing
      Z.parameter Z.character X e κ σ ζ hκ hσ hocc).le
  have hk : Q.degree - 1 + 1 = Q.degree := by omega
  letI : FiniteDimensional ℂ (AlgebraicGroupLieAlgebra ℂ B) := Q.compactLeviTangent_finiteDimensional
  have hsub := C.correspondingInducing_subquotient_of_selectedNilradical_hc
    X μ a δ hδ hlow.1 «hλ» hq Z (Q.degree - 1) hk
  obtain ⟨_, _, _, hmult⟩ := C.selectedBottomLayer_exists_unique_of_prescribedLeviSubquotient_hc
    X C.leviConnected Eₐ Eₗ C.ambient_isLinearlyReductive C.levi_isLinearlyReductive
    hX δ μ a hlow hδ «hλ» hq Z.inducing Z.parameter Z.character Z.irreducible hsub
    Z.lowestType Z.lowestWeight Z.lowest.2.1 Z.weight_shift Z.lowest.1
  obtain ⟨φ⟩ := Q.compactOppositeDeterminantScalarEquiv_nonempty C.ambientPoints C.leviPoints
  have hi := C.compactLift_postcompose_bijective δ Z.realization.inclusion (hmult Z.realization).1
  have hp := C.compactLift_postcompose_bijective δ Z.realization.quotient (hmult Z.realization).2
  exact C.selected_shifted_multiplicity_le_of_reverse_compactPBW_hc δ X Z.inducing
    Z.realization Eₐ Eₗ Z.parameter Z.character b hb Z.lowestType Z.lowestWeight
    Z.lowest.2.1 Z.lowest.1 hδ' hdom κ σ ζ hσ hocc hκ hd hi.surjective hp.injective φ
    (fun f hf ↦ C.exists_reverseCompactPBW_of_restrictedCounit Z.inducing Z.irreducible
      Z.parameter Z.character Z.lowestType Z.lowestWeight μ a Z.lowest.2.1 Z.lowest.1
      Z.weight_shift «hλ» hq δ hδ σ ζ κ hσ hocc hκ (Q.degree - 1) hk f hf)

end ClassicalFPP.ABPTV.CorrespondingLeviDatum
