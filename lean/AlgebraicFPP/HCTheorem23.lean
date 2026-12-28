import ClassicalFPP.PrescribedLeviLowestProjection
import ClassicalFPP.RestrictedCounitCompactPBW
import ClassicalFPP.SelectedHermitianDuality
import ClassicalFPP.Theorem23
import AlgebraicFPP.HCForms
import AlgebraicFPP.HCBottomLayer
import AlgebraicFPP.HCPrescribedLeviLowestProjection
import AlgebraicFPP.HCSelectedBottomLayerRealization
import AlgebraicFPP.HCSelectedReversePairing
import AlgebraicFPP.HCCorrespondence

noncomputable section

set_option quotPrecheck false
set_option maxHeartbeats 1100000

open CategoryTheory CategoryTheory.Limits LieAlgebra Langlands.RealCoveringGroups
open ClassicalFPP.Representations ClassicalFPP.RationalComodule TauCeti.Comodule
open scoped TensorProduct

namespace ClassicalFPP.BottomLayerCartan

open SectionFour

universe u

variable {A₀ B g₀ V : Type u} [CommRing A₀] [HopfAlgebra ℝ A₀]
  [LieRing g₀] [LieAlgebra ℝ g₀] [FiniteDimensional ℝ g₀]
  [IsSemisimple ℝ g₀] [IsKilling ℂ (ℂ ⊗[ℝ] g₀)] [CommRing B] [HopfAlgebra ℂ B]
  [AddCommGroup V] [Module ℂ V] {P : CartanPair A₀ g₀} [ρX : P.pairCoordinates.Presentation] {Q : ProperThetaStableParabolic P B} [Q.ambientPair.Presentation]
  {D : CompactWeightData P} (C : BottomLayerCartan D Q)
  (a : C.Weight) (ha : C.Dominant (fun _ ↦ True) a) (h : C.ContainsLambdaAParabolic a)

local notation "C₁" => C.projectedParameterCompactStabilizer a
local notation "hNonzero" => C.ne_zero_of_containsLambdaAParabolic a h
local notation "hc" => C.projectedParameterCompactStabilizer_connected a
local notation "hPoints" => C.projectedParameterCompactStabilizer_pointsSeparate_of_connected a hc
local notation "Q₁" => C.projectedParameterParabolic a ha hNonzero
local notation "N" => C.projectedNestedParabolic a ha hNonzero h hPoints hc
local notation "R" => (N).relative
local notation:max "U" Z:arg => ((R).rightInductionFunctor Q.levi_preservesBracket (R).degree).obj Z
local notation "Cfine" => C.projectedParameterBottomLayerCartan a ha hNonzero hPoints hc

include ha h

/-- The prescribed datum satisfies the positive-degree comparisons
provided its incompatible Hermitian shifts survive with full multiplicity. -/
theorem properBottomLayerLowestTypesAndForms_of_incompatibleHermitianShiftMultiplicity_hc
    (X : Langlands.HarishChandra.HC.{u} ρX.pair) (hX : (ABPTV.inCoordinates (P := P.pairCoordinates) ρX X).IsIrreducible)
    (δ : CompactType A₀) (μ : C.Weight) («hλ» : C.IsLambdaA μ a)
    (k : ℕ) (hk : k + 1 = Q.degree)
    (hm : ∀ (L : Representations.{u} Q.leviPair) (τ : LeviCompactType B)
      (ξ : C.Weight) (lam : Module.Dual ℂ Q.C.h), L.IsHarishChandra → L.IsIrreducible →
      Representations.IsSubquotient L
        (Q.nilradicalCohomology C.leviPoints (ABPTV.inCoordinates (P := P.pairCoordinates) ρX X) Q.noncompactRadicalDegree) →
      τ.Occurs L.coaction → C.IsLeviHighestWeight τ ξ →
      Q.HasLeviInfinitesimalCharacter L lam →
      C.IsLeviLambdaA ξ (a - Q.rhoU.comp C.includeCompact) → μ = ξ + C.noncompactShift →
      D.IsLowest (ABPTV.inCoordinates (P := P.pairCoordinates) ρX X).coaction δ → D.IsHighestWeight δ μ →
      (∀ S : ABPTV.BottomLayerSubquotient Q L X,
        letI := δ.action; letI := S.source.coaction; letI := (ABPTV.inCoordinates (P := P.pairCoordinates) ρX X).coaction
        Function.Bijective (postcompose («U» := Fin δ.dim → ℂ)
          (Representations.toComoduleHom (Representations.morphism_intertwines S.quotient)))) →
      ABPTV.BottomLayerSubquotient Q L X → HCIncompatibleHermitianShiftMultiplicity C X L) :
    HCProperBottomLayerLowestTypesAndForms C X δ μ a := by
  obtain ⟨Eₐ⟩ := nonempty_finiteCoalgebraDecomposition C.ambientPoints C.ambient_isLinearlyReductive
  obtain ⟨Eₗ⟩ := nonempty_finiteCoalgebraDecomposition C.leviPoints C.levi_isLinearlyReductive
  apply properBottomLayerLowestTypesAndForms_of_multiplicities_hc C X δ μ a «hλ» h hX k hk
  intro L τ ξ lam hLHC hL hsub hocc hτ hχ «hλL» hshift hlow hδ hq S
  refine ⟨fun σ ζ ho hz hle ↦ Or.inl ?_, hm L τ ξ lam hLHC hL hsub hocc hτ hχ
    «hλL» hshift hlow hδ hq S⟩
  exact C.prescribedLevi_projection_of_low_cost_hc a ha h hX δ μ ξ τ hlow hδ «hλ» hτ hshift
    Eₐ Eₗ L hL hLHC lam hχ hsub S hocc k hk σ ζ ho hz hle


end ClassicalFPP.BottomLayerCartan

namespace ClassicalFPP

universe u

variable {A₀ g₀ : Type u} [CommRing A₀] [HopfAlgebra ℝ A₀]
  [LieRing g₀] [LieAlgebra ℝ g₀] [FiniteDimensional ℝ g₀]
  [IsSemisimple ℝ g₀] [IsKilling ℂ (ℂ ⊗[ℝ] g₀)]

/-- The remaining compact operator assertion for Theorem 2.3.
Only dominant shifts with no compatible projected parameter are
tested, and only when the Hermitian comparison image is reducible. -/
def HCIncompatibleShiftReverseCompactPBW (P : CartanPair A₀ g₀) [ρX : P.pairCoordinates.Presentation] : Prop :=
  ∀ (B : Type u) [CommRing B] [HopfAlgebra ℂ B]
    (X : Langlands.HarishChandra.HC.{u} ρX.pair)
    (D : CompactWeightData P) (Q : ProperThetaStableParabolic P B) [Q.ambientPair.Presentation]
    (C : BottomLayerCartan D Q) (δ : CompactType A₀) (μ a : C.Weight),
    let R := restrictLieFunctor P.k.incl
      (P.compactLiePair_inclusion C.ambientPoints) (P.compactLiePair_adjoint C.ambientPoints)
    let I := Q.rightCohomologicalInduction Q.degree
    let T := P.compactTypePairLift C.ambientPoints δ
    0 < Q.degree → (ABPTV.inCoordinates (P := P.pairCoordinates) ρX X).IsIrreducible → D.IsLowest (ABPTV.inCoordinates (P := P.pairCoordinates) ρX X).coaction δ → D.IsHighestWeight δ μ →
      C.IsLambdaA μ a → C.ContainsLambdaAParabolic a →
      ∀ (L : Representations.{u} Q.leviPair) (τ : LeviCompactType B) (ξ : C.Weight)
        (lam : Module.Dual ℂ Q.C.h),
        L.IsHarishChandra → L.IsIrreducible →
        Representations.IsSubquotient L
          (Q.nilradicalCohomology C.leviPoints (ABPTV.inCoordinates (P := P.pairCoordinates) ρX X) Q.noncompactRadicalDegree) →
        τ.Occurs L.coaction → C.IsLeviHighestWeight τ ξ → μ = ξ + C.noncompactShift →
        C.IsLeviLambdaA ξ (a - Q.rhoU.comp C.includeCompact) →
        Q.HasLeviInfinitesimalCharacter L lam → ABPTV.BottomLayerSubquotient Q L X →
        ¬ (Representations.intertwinerImage
          ((Representations.zuckermanDerived P.preservesBracket Q.ambient_preservesBracket
            Q.restriction.toCoalgHom.toLinearMap Q.degree).map
              (Q.normalizedOppositeToCoinduced L))).IsIrreducible →
        ∀ (b : L.InvariantHermitianForm (Q.leviPairConjugation C.realAdjoint)),
          b.toForm.Nondegenerate →
          ∀ (σ : LeviCompactType B) (ζ : C.Weight) (κ : CompactType A₀),
            σ.Occurs L.coaction → C.IsLeviHighestWeight σ ζ →
            C.compactDominant (ζ + C.noncompactShift) → D.IsHighestWeight κ (ζ + C.noncompactShift) →
            (¬ ∃ ν : C.Weight, C.IsCompatibleLambdaA (ζ + C.noncompactShift) ν) →
            let W := P.compactTypePairLift C.ambientPoints κ
            ∀ f : W ⟶ R.obj (I L), f ≠ 0 →
              ∃ (n : ℕ) (e : T ⟶ tensorProduct W (R.obj (envelopingPBWPair P.pairCoordinates
                  P.preservesBracket C.ambientPoints P.adjoint_differential n)) C.ambientPoints),
                e ≫ Q.compactHom_envelopingPBWAction C.ambientPoints n f ≠ 0

/-- The literal Theorem 2.3 follows from the remaining reverse
compact operator assertion. -/
theorem theorem23_of_incompatibleShiftReverseCompactPBW_hc (P : CartanPair A₀ g₀) [ρX : P.pairCoordinates.Presentation]
    (hback : HCIncompatibleShiftReverseCompactPBW P) : ABPTV.Theorem23Statement P := by
  apply theorem23_of_positiveDegreeLowestTypesAndForms_hc P
  intro B _ _ X D Q _ C δ μ a hpos hX hlow hδ «hλ» hcontains
  have hk : Q.degree - 1 + 1 = Q.degree := by omega
  apply C.properBottomLayerLowestTypesAndForms_of_incompatibleHermitianShiftMultiplicity_hc a «hλ».2.1
    hcontains X hX δ μ «hλ» (Q.degree - 1) hk
  intro L τ ξ lam hHC hL hsub hocc hτ hχ «hλL» hshift hlow' hδ' hq S
  intro hJ b hb σ ζ κ hσocc hσ hκdom hκ hν
  let hredA := C.ambient_isLinearlyReductive
  let hredB := C.levi_isLinearlyReductive
  obtain ⟨Eₐ⟩ := nonempty_finiteCoalgebraDecomposition C.ambientPoints hredA
  obtain ⟨Eₗ⟩ := nonempty_finiteCoalgebraDecomposition C.leviPoints hredB
  letI : FiniteDimensional ℂ (AlgebraicGroupLieAlgebra ℂ B) := Q.compactLeviTangent_finiteDimensional
  have hselectionMultiplicity := C.selectedBottomLayer_exists_unique_of_prescribedLeviSubquotient_hc
    X C.leviConnected Eₐ Eₗ hredA hredB hX δ μ a hlow' hδ' «hλ» hcontains
    L lam hχ hL hsub τ ξ hτ hshift hocc
  obtain ⟨_, _, _, hmult⟩ := hselectionMultiplicity
  have hδshift : D.IsHighestWeight δ (ξ + C.noncompactShift) := hshift ▸ hδ'
  have hδdom : C.compactDominant (ξ + C.noncompactShift) := by
    let T := P.compactTypePairLift C.ambientPoints δ
    letI : FiniteDimensional ℂ T.V := Module.Finite.equiv ULift.moduleEquiv.symm
    obtain ⟨v, hv, hcart, hvpos⟩ := P.compactTypePairLift_highest C.ambientPoints D δ _ hδshift
    exact ⟨hshift ▸ C.isRealWeight_of_isLambdaA «hλ»,
      C.compactHighest_coroot_nonneg T.action _ hv hcart hvpos⟩
  have hdetLine := Q.compactOppositeDeterminantScalarEquiv_nonempty C.ambientPoints C.leviPoints
  obtain ⟨φ⟩ := hdetLine
  exact C.selected_shifted_multiplicity_le_of_reverse_compactPBW_hc δ X L S Eₐ Eₗ lam hχ b hb
    τ ξ hτ hocc hδshift hδdom κ σ ζ hσ hσocc hκ hκdom
    (C.compactLift_postcompose_bijective δ S.inclusion (hmult S).1).surjective
    (C.compactLift_postcompose_bijective δ S.quotient (hq S)).injective φ
    (hback B X D Q C δ μ a hpos hX hlow' hδ' «hλ» hcontains
      L τ ξ lam hHC hL hsub hocc hτ hshift «hλL» hχ S hJ b hb σ ζ κ hσocc hσ hκdom hκ hν)

/-- The full proof of Theorem 2.3, with the reverse compact comparison
obtained from the restricted nilradical counit. -/
theorem ABPTV.theorem23 {A₀ g₀ : Type u} [CommRing A₀] [HopfAlgebra ℝ A₀]
    [LieRing g₀] [LieAlgebra ℝ g₀] [FiniteDimensional ℝ g₀]
    [IsSemisimple ℝ g₀] [IsKilling ℂ (ℂ ⊗[ℝ] g₀)]
    (P : CartanPair A₀ g₀) [ρX : P.pairCoordinates.Presentation] : ABPTV.Theorem23Statement P := by
  apply theorem23_of_incompatibleShiftReverseCompactPBW_hc P
  dsimp only [HCIncompatibleShiftReverseCompactPBW]
  intro B _ _ X D Q _ C δ μ a hpos _ _ hδ «hλ» hq
  intro Z τ ξ lam _ hZ _ hτocc hτ hshift _ hχ _ _ b hb
  intro σ ζ κ hσocc hσ _ hκ _ f hf
  exact C.exists_reverseCompactPBW_of_restrictedCounit Z hZ lam hχ τ ξ μ a hτ hτocc
    hshift «hλ» hq δ hδ σ ζ κ hσ hσocc hκ (Q.degree - 1) (by omega) f hf

end ClassicalFPP
