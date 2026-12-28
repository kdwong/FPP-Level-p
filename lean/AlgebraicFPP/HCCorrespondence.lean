import ClassicalFPP.CompactGradingStabilizerPointSeparation
import ClassicalFPP.DegreeZeroLowestType
import ClassicalFPP.FiniteSemisimpleCentralizer
import ClassicalFPP.LeviNilradicalAdmissibility
import ClassicalFPP.LowestTypeCommonProjection
import ClassicalFPP.RationalCompactMultiplicityPositive
import ClassicalFPP.RightInductionRealWeights
import ClassicalFPP.SelectedLowestTypeCorrespondence
import ClassicalFPP.SelectedSourceFormComparison
import AlgebraicFPP.HCForms
import AlgebraicFPP.HCBottomLayer
import AlgebraicFPP.HCPrescribedLeviNilradicalSubquotient
import AlgebraicFPP.HCLeviNilradicalAdmissibility
import AlgebraicFPP.HCSelectedBottomLayerBoundaryGrading
import AlgebraicFPP.HCPrescribedLeviLowestCohomologySurvival
import AlgebraicFPP.HCSelectedBottomLayerRealization
import AlgebraicFPP.HCRightInductionInverseFilteredCounit
import AlgebraicFPP.HCSelectedLowestTypeCorrespondence
import AlgebraicFPP.HCTheorem23SelectedConstituent
import AlgebraicFPP.HCRightInductionRealWeights
import AlgebraicFPP.HCSelectedHermitianDuality
import AlgebraicFPP.HCComparisonImageOccurrence
import AlgebraicFPP.HCDegreeZeroLowestType
import AlgebraicFPP.HCLowestTypeCommonProjection
import AlgebraicFPP.HCSelectedSourceFormComparison

noncomputable section

set_option maxHeartbeats 800000

open CategoryTheory ClassicalFPP.RationalComodule Langlands.RealCoveringGroups
open scoped TensorProduct

namespace ClassicalFPP

universe u

variable {A₀ B g₀ V : Type u} [CommRing A₀] [HopfAlgebra ℝ A₀]
  [LieRing g₀] [LieAlgebra ℝ g₀] [FiniteDimensional ℝ g₀]
  [LieAlgebra.IsSemisimple ℝ g₀] [LieAlgebra.IsKilling ℂ (ℂ ⊗[ℝ] g₀)]
  [CommRing B] [HopfAlgebra ℂ B] [AddCommGroup V] [Module ℂ V]
  {P : CartanPair A₀ g₀} [ρX : P.pairCoordinates.Presentation] {D : CompactWeightData P} {Q : ProperThetaStableParabolic P B} [Q.ambientPair.Presentation]
  (C : BottomLayerCartan D Q) (X : Langlands.HarishChandra.HC.{u} ρX.pair)

local notation "A" => ℂ ⊗[ℝ] A₀
local notation "R" => Q.noncompactRadicalDegree
local notation "M" => Q.nilradicalCohomology C.leviPoints (ABPTV.inCoordinates (P := P.pairCoordinates) ρX X) R
local notation "γ" => P.pairCoordinatesConjugation C.realAdjoint
set_option quotPrecheck false in
local notation:max "comparisonImage" L:arg => Representations.intertwinerImage
  ((Representations.zuckermanDerived P.preservesBracket Q.ambient_preservesBracket
    Q.restriction.toCoalgHom.toLinearMap Q.degree).map (Q.normalizedOppositeToCoinduced L))


/-- The comparison of lowest compact types and invariant Hermitian forms
for a selected constituent obtained from the prescribed Levi subquotient. -/
def HCProperBottomLayerLowestTypesAndForms (δ : CompactType A₀) (μ lambdaA : C.Weight) :
    Prop :=
  ∀ (Eₐ : FiniteCoalgebraDecomposition A) (Eₗ : FiniteCoalgebraDecomposition B)
    (L : Representations.{u} Q.leviPair) (τ : LeviCompactType B) (ξ : C.Weight)
    (lam : Module.Dual ℂ Q.C.h) (hHC : L.IsHarishChandra) (hL : L.IsIrreducible),
    Representations.IsSubquotient L (M) →
    ∀ (hocc : τ.Occurs L.coaction) (hτ : C.IsLeviHighestWeight τ ξ)
      (hparam : Q.HasLeviInfinitesimalCharacter L lam)
      («hλ» : C.IsLeviLambdaA ξ (lambdaA - Q.rhoU.comp C.includeCompact))
      (hshift : μ = ξ + C.noncompactShift)
      (hlow : D.IsLowest (ABPTV.inCoordinates (P := P.pairCoordinates) ρX X).coaction δ) (hδ : D.IsHighestWeight δ μ),
        (∀ L' : Representations.{u} Q.leviPair, L'.IsIrreducible →
          Representations.IsSubquotient L' M → τ.Occurs L'.coaction → Nonempty (L ≅ L')) →
        (∀ S : ABPTV.BottomLayerSubquotient Q L X,
          letI := δ.action; letI := S.source.coaction; letI := (ABPTV.inCoordinates (P := P.pairCoordinates) ρX X).coaction
          Function.Bijective (postcompose (U := Fin δ.dim → ℂ)
            (Representations.toComoduleHom (Representations.morphism_intertwines S.quotient)))) →
        ABPTV.BottomLayerSubquotient Q L X →
        ∃ W : HCSelectedShiftedOccurrence C X L τ ξ,
          let lowest := HCSelectedLowestTypeComparison.of_shiftedOccurrence W
            δ (hshift ▸ hδ) hlow hL lam hparam hτ hocc
          let Z := lowest.toDatum Eₐ Eₗ lam hHC hL hparam «hλ» hshift
          (ABPTV.IsHermitian (P := P) ρX X → ∃ b : Z.LeviForm, b.toForm.Nondegenerate) ∧
          ∀ (b : Z.LeviForm), b.toForm.Nondegenerate →
            Nonempty (Z.HCSelectedSourceComparison b)


/-- The multiplicity comparison for dominant determinant shifts without
a compatible projected parameter, when the comparison image is reducible. -/
def HCIncompatibleHermitianShiftMultiplicity (L : Representations.{u} Q.leviPair) : Prop :=
  ¬ (comparisonImage L).IsIrreducible →
  ∀ (b : L.InvariantHermitianForm (Q.leviPairConjugation C.realAdjoint)), b.toForm.Nondegenerate →
    ∀ (σ : LeviCompactType B) (ζ : C.Weight) (κ : CompactType A₀),
      σ.Occurs L.coaction → C.IsLeviHighestWeight σ ζ →
      C.compactDominant (ζ + C.noncompactShift) → D.IsHighestWeight κ (ζ + C.noncompactShift) →
      (¬ ∃ ν : C.Weight, C.IsCompatibleLambdaA (ζ + C.noncompactShift) ν) →
      letI := σ.action; letI := L.coaction; letI := κ.action; letI := (ABPTV.inCoordinates (P := P.pairCoordinates) ρX X).coaction
      Module.finrank ℂ (TauCeti.Comodule.Hom ℂ B (Fin σ.dim → ℂ) L.V) ≤
        Module.finrank ℂ (TauCeti.Comodule.Hom ℂ A (Fin κ.dim → ℂ) X.obj.V)

/-- The remaining positive-degree inputs concern the determinant shifts
of low-cost inducing types and the multiplicities in the Hermitian case
when the comparison image is reducible and the shift lacks a compatible
projected parabolic. -/
def HCProperBottomLayerLowestTypesAndMultiplicities (δ : CompactType A₀)
    (μ lambdaA : C.Weight) : Prop :=
  ∀ (L : Representations.{u} Q.leviPair) (τ : LeviCompactType B) (ξ : C.Weight)
    (lam : Module.Dual ℂ Q.C.h) (hHC : L.IsHarishChandra) (hL : L.IsIrreducible),
    Representations.IsSubquotient L M →
    τ.Occurs L.coaction → C.IsLeviHighestWeight τ ξ →
    Q.HasLeviInfinitesimalCharacter L lam →
    C.IsLeviLambdaA ξ (lambdaA - Q.rhoU.comp C.includeCompact) →
    μ = ξ + C.noncompactShift →
    D.IsLowest (ABPTV.inCoordinates (P := P.pairCoordinates) ρX X).coaction δ → D.IsHighestWeight δ μ →
    (∀ S : ABPTV.BottomLayerSubquotient Q L X,
      letI := δ.action; letI := S.source.coaction; letI := (ABPTV.inCoordinates (P := P.pairCoordinates) ρX X).coaction
      Function.Bijective (postcompose (U := Fin δ.dim → ℂ)
        (Representations.toComoduleHom (Representations.morphism_intertwines S.quotient)))) →
    ABPTV.BottomLayerSubquotient Q L X →
    (∀ (σ : LeviCompactType B) (ζ : C.Weight),
      σ.Occurs L.coaction → C.IsLeviHighestWeight σ ζ → C.leviCost ζ ≤ C.leviCost ξ →
      C.IsLeviLambdaAInSomePositiveSystem ζ (lambdaA - Q.rhoU.comp C.includeCompact) ∨
        ((comparisonImage L).IsIrreducible ∧ C.compactDominant (ζ + C.noncompactShift))) ∧
      HCIncompatibleHermitianShiftMultiplicity C X L

theorem properBottomLayerLowestTypesAndForms_of_multiplicities_hc
    (δ : CompactType A₀) (μ lambdaA : C.Weight)
    («hλ» : C.IsLambdaA μ lambdaA) (hcontains : C.ContainsLambdaAParabolic lambdaA)
    (hX : (ABPTV.inCoordinates (P := P.pairCoordinates) ρX X).IsIrreducible) (k : ℕ) (hk : k + 1 = Q.degree)
    (h : HCProperBottomLayerLowestTypesAndMultiplicities C X δ μ lambdaA) :
    HCProperBottomLayerLowestTypesAndForms C X δ μ lambdaA := by
  intro Eₐ Eₗ L τ ξ lam hHC hL hsub hocc hτ hparam «hλL» hshift hlow hδ huniq hq S
  obtain ⟨hpacket, hother⟩ :=
    h L τ ξ lam hHC hL hsub hocc hτ hparam «hλL» hshift hlow hδ hq S
  letI : FiniteDimensional ℂ (AlgebraicGroupLieAlgebra ℂ B) := Q.compactLeviTangent_finiteDimensional
  have hselect := (C.selectedBottomLayer_exists_unique_of_prescribedLeviSubquotient_hc
    X C.leviConnected Eₐ Eₗ C.ambient_isLinearlyReductive C.levi_isLinearlyReductive
    hX δ μ lambdaA hlow hδ «hλ» hcontains L lam hparam hL hsub τ ξ hτ hshift hocc).2.1
  have hcompare (hJ : (comparisonImage L).IsIrreducible) :=
    C.exists_selectedComparisonImageIso_of_irreducible_hc
      Eₐ Eₗ L hJ lam hparam X δ τ ξ (hshift ▸ hδ) hτ hocc hselect
  have hgrade (κ : CompactType A₀) (η : C.Weight)
      (hmin : D.IsLowest (ABPTV.inCoordinates (P := P.pairCoordinates) ρX X).coaction κ) (hη : D.IsHighestWeight κ η) :
      (η C.compactGrading).re ≤ (μ C.compactGrading).re := by
    have hr := C.selected_shiftedHighestWeight_isReal_hc L hL S τ ξ μ lambdaA
      hτ hocc hshift «hλ» κ η hη hmin.1
    obtain ⟨b, hb, hdom, hp⟩ := C.lowestTypes_proj_eq_of_stabilizers_hc X hX δ κ μ η lambdaA
      hδ hη hlow hmin «hλ» hr
      (fun a _ _ ↦ C.projectedParameterCompactStabilizer_pointsSeparate_of_connected a
        (C.projectedParameterCompactStabilizer_connected a))
      (fun a _ _ ↦ C.projectedParameterCompactStabilizer_connected a)
    exact C.real_grading_le_of_projectedParameter_le μ η lambdaA lambdaA «hλ» hcontains
      b hb hdom hp le_rfl
  let W := HCSelectedShiftedOccurrence.of_forward_and_grading_bound C X Eₐ Eₗ
    L τ ξ μ S lam hparam hτ hocc hshift (fun σ ζ ho hz hcost ↦ by
      have hshifted : C.compactDominant (ζ + C.noncompactShift) ∧
          (C.IsCompatibleLambdaA (ζ + C.noncompactShift) lambdaA ∨
            (comparisonImage L).IsIrreducible) := by
        rcases hpacket σ ζ ho hz hcost with hπ | ⟨hJ, hdom⟩
        · obtain ⟨hd, hn⟩ := C.determinantShift_dominant_and_compatibleLambdaA_of_leviProjection
            Eₗ σ ζ lambdaA hz hπ «hλ».2.1 hcontains
          exact ⟨hd, Or.inl hn⟩
        · exact ⟨hdom, Or.inr hJ⟩
      obtain ⟨hdom', hcomp⟩ := hshifted
      obtain ⟨κ, hκ⟩ := C.exists_compactType_of_dominant_determinantShift σ ζ hz hdom' Eₗ
      letI := σ.action
      letI := L.coaction
      letI := κ.action
      letI := (ABPTV.inCoordinates (P := P.pairCoordinates) ρX X).coaction
      letI := (L.admissible hHC) σ.dim σ.action σ.simple
      letI := (ABPTV.admissible (P := P) ρX X) κ.dim κ.action κ.simple
      obtain ⟨f, hf⟩ := ho
      have hf' : f ≠ 0 := fun hz ↦ hf (congrArg TauCeti.Comodule.Hom.toLinearMap hz)
      have hm : Module.finrank ℂ (TauCeti.Comodule.Hom ℂ B (Fin σ.dim → ℂ) L.V) ≤
          Module.finrank ℂ (TauCeti.Comodule.Hom ℂ A (Fin κ.dim → ℂ) X.obj.V) := by
        rcases hcomp with hν | hJ
        · exact C.selected_shifted_multiplicity_le_of_compatibleProjection_hc Eₐ Eₗ L hL S hsub
            σ ζ lambdaA hz ⟨f, hf⟩ hν κ hκ
        · obtain ⟨e⟩ := hcompare hJ
          exact (C.selected_shifted_multiplicity_eq_of_comparisonImageIso_hc
            Eₐ Eₗ L lam hparam X e κ σ ζ hκ hz ⟨f, hf⟩).le
      have hpos := (hom_finrank_pos_iff σ.action L.coaction).mpr ⟨f, hf'⟩
      exact ⟨κ, hκ, (κ.occurs_iff_finrank_pos (ABPTV.inCoordinates (P := P.pairCoordinates) ρX X).coaction).mpr (hpos.trans_le hm), hm⟩) hgrade
  let lowest := HCSelectedLowestTypeComparison.of_shiftedOccurrence W
    δ (hshift ▸ hδ) hlow hL lam hparam hτ hocc
  let Z := lowest.toDatum Eₐ Eₗ lam hHC hL hparam «hλL» hshift
  have hμ := C.isRealWeight_of_isLambdaA «hλ»
  refine ⟨W, ?_, ?_⟩
  · intro hH
    exact C.exists_prescribedLeviForm_of_hermitian_of_positiveDegree_hc δ
      X hX hlow.1 L W.realization Eₐ Eₗ lam hparam hL hHC
      τ ξ (lambdaA - Q.rhoU.comp C.includeCompact) hτ hocc
      (hshift ▸ hδ) «hλL» (hq W.realization) huniq μ lambdaA hshift «hλ» hcontains k hk hH
  · intro b hb
    refine Z.exists_selectedSourceComparison_of_shifted_multiplicity_le_hc
      hX Eₐ Eₗ δ hδ hμ hlow.1 (fun σ ζ κ ho hz hd hκ ↦ ?_) b hb
    by_cases hJ : (comparisonImage L).IsIrreducible
    · obtain ⟨e⟩ := hcompare hJ
      exact (C.selected_shifted_multiplicity_eq_of_comparisonImageIso_hc
        Eₐ Eₗ L lam hparam X e κ σ ζ hκ hz ho).le
    · by_cases hp : ∃ ν : C.Weight, C.IsCompatibleLambdaA (ζ + C.noncompactShift) ν
      · obtain ⟨ν, hν⟩ := hp
        exact C.selected_shifted_multiplicity_le_of_compatibleProjection_hc Eₐ Eₗ L hL S hsub
          σ ζ ν hz ho hν κ hκ
      · exact hother hJ b hb σ ζ κ ho hz hd hκ hp


/-- The two comparisons used to assemble the proper-parabolic conclusion. -/
structure HCProperBottomLayerProofData (δ : CompactType A₀) (μ lambdaA : C.Weight) where
  recoverInducing : ∀ Z : ABPTV.CorrespondingLeviDatum C X μ lambdaA,
    Representations.IsSubquotient Z.inducing M
  lowestTypesAndForms : HCProperBottomLayerLowestTypesAndForms C X δ μ lambdaA


include C in
open Representations TauCeti.Comodule in
/-- The full prescribed compact multiplicity yields a single source
through which every realization of the selected constituent factors. -/
theorem exists_common_selectedBottomLayer_of_fullMultiplicity_hc
    (hX : (ABPTV.inCoordinates (P := P.pairCoordinates) ρX X).IsIrreducible) (L : Representations.{u} Q.leviPair) (δ : CompactType A₀)
    (S : ABPTV.BottomLayerSubquotient Q L X) (hocc : δ.Occurs (ABPTV.inCoordinates (P := P.pairCoordinates) ρX X).coaction)
    (hmult : ∀ S' : ABPTV.BottomLayerSubquotient Q L X,
        letI := δ.action
        letI := S'.source.coaction
        letI := (ABPTV.inCoordinates (P := P.pairCoordinates) ρX X).coaction
        letI := (Q.rightCohomologicalInduction Q.degree L).coaction
        Function.Bijective (postcompose (U := Fin δ.dim → ℂ)
          (toComoduleHom (morphism_intertwines S'.inclusion))) ∧
        Function.Bijective (postcompose (U := Fin δ.dim → ℂ)
          (toComoduleHom (morphism_intertwines S'.quotient)))) :
    ∃ T : ABPTV.BottomLayerSubquotient Q L X, ∀ S' : ABPTV.BottomLayerSubquotient Q L X,
      ∃ (f : S'.source ⟶ T.source) (a : (ABPTV.inCoordinates (P := P.pairCoordinates) ρX X) ≅ (ABPTV.inCoordinates (P := P.pairCoordinates) ρX X)),
        f ≫ T.inclusion = S'.inclusion ∧ f ≫ T.quotient = S'.quotient ≫ a.hom := by
  let I := Q.rightCohomologicalInduction Q.degree L
  letI : FiniteDimensional ℂ (AlgebraicGroupLieAlgebra ℂ A) :=
    Module.Finite.of_injective P.inclusion.toLinearMap P.injective_inclusion
  letI := δ.action
  letI := I.coaction
  letI := S.source.coaction
  letI := (ABPTV.inCoordinates (P := P.pairCoordinates) ρX X).coaction
  obtain ⟨b, hb⟩ := hocc
  obtain ⟨c, hc⟩ := (hmult S).2.surjective b
  let i := toComoduleHom (morphism_intertwines S.inclusion)
  have hI : δ.Occurs I.coaction := by
    refine ⟨i.comp c, fun h ↦ hb ?_⟩
    have hzero : postcompose i c = postcompose i 0 := by
      rw [map_zero]
      exact Hom.ext (LinearMap.congr_fun h)
    have hc₀ : c = 0 := (hmult S).1.injective hzero
    rw [hc₀, map_zero] at hc
    exact congrArg Hom.toLinearMap hc.symm
  let e : ULift.{u} (Fin δ.dim → ℂ) ≃ₗ[ℂ] (Fin δ.dim → ℂ) := ULift.moduleEquiv
  letI := transport δ.action e
  letI : FiniteDimensional ℂ (ULift.{u} (Fin δ.dim → ℂ)) := Module.Finite.equiv e.symm
  have lift {U W : Type u} [AddCommGroup U] [Module ℂ U] [AddCommGroup W] [Module ℂ W]
      [dU : TauCeti.Comodule ℂ A U] [dW : TauCeti.Comodule ℂ A W] (f : Hom ℂ A U W)
      (hf : Function.Bijective (postcompose (U := Fin δ.dim → ℂ) f)) :
      Function.Bijective (postcompose (U := ULift.{u} (Fin δ.dim → ℂ)) f) := by
    let E := compactCoordinateHomEquiv δ.action dU
    let F := compactCoordinateHomEquiv δ.action dW
    have hn (t : Hom ℂ A (ULift.{u} (Fin δ.dim → ℂ)) U) :
        F (postcompose f t) = postcompose f (E t) := Hom.ext fun _ ↦ rfl
    constructor
    · intro x y hxy
      exact E.injective (hf.injective ((hn x).symm.trans ((congrArg F hxy).trans (hn y))))
    · intro y
      obtain ⟨x, hx⟩ := hf.surjective (F y)
      obtain ⟨t, ht⟩ := E.surjective x
      exact ⟨t, F.injective ((hn t).trans ((congrArg (postcompose f) ht).trans hx))⟩
  have hI' : ∃ f : Hom ℂ A (ULift.{u} (Fin δ.dim → ℂ)) I.V, f.toLinearMap ≠ 0 := by
    obtain ⟨f, hf⟩ := hI
    let E := compactCoordinateHomEquiv δ.action I.coaction
    refine ⟨E.symm f, fun hz ↦ hf ?_⟩
    have he : E.symm f = 0 := Hom.ext (LinearMap.congr_fun hz)
    exact congrArg Hom.toLinearMap (E.symm.injective (he.trans E.symm.map_zero.symm))
  have hcommonSource :=
    exists_common_selected_source_of_full_compact_multiplicity C.ambientPoints
      C.ambient_isLinearlyReductive C.ambientConnected (transport δ.action e)
      (by
        have hs := P.compactTypePairLift_simple C.ambientPoints δ
        dsimp only [CartanPair.compactTypePairLift] at hs
        rw [CartanPair.compactRationalModule_coaction] at hs
        exact hs)
      (show (ABPTV.inCoordinates (P := P.pairCoordinates) ρX X).IsIrreducible from hX) S.inclusion
      S.quotient S.injective S.surjective hI'
      (fun U a b ha hb ↦ by
        letI := U.coaction
        have hU := hmult ⟨U, a, b, ha, hb⟩
        exact ⟨(lift (toComoduleHom (morphism_intertwines a)) hU.1).surjective,
          (lift (toComoduleHom (morphism_intertwines b)) hU.2).injective⟩)
  obtain ⟨T, j, r, hj, hr, hall⟩ := hcommonSource
  exact ⟨⟨T, j, r, hj, hr⟩, fun S' ↦ hall S'.source S'.inclusion S'.quotient S'.injective S'.surjective⟩

theorem properBottomLayer_of_degree_zero_hc (δ : CompactType A₀) (μ lambdaA : C.Weight)
    (hX : (ABPTV.inCoordinates (P := P.pairCoordinates) ρX X).IsIrreducible) (hlow : D.IsLowest (ABPTV.inCoordinates (P := P.pairCoordinates) ρX X).coaction δ)
    (hδ : D.IsHighestWeight δ μ) («hλ» : C.IsLambdaA μ lambdaA)
    (hq : C.ContainsLambdaAParabolic lambdaA)
    (hdeg : Q.degree = 0) :
    ∃ Z : ABPTV.CorrespondingLeviDatum C X μ lambdaA,
      Z.HermiticityPreserved ∧ Z.HasBottomLayerSignatures ∧
      (∀ Z' : ABPTV.CorrespondingLeviDatum C X μ lambdaA, Nonempty (Z.inducing ≅ Z'.inducing)) ∧
      ∀ U : Representations.{u} P.pairCoordinates, U.IsIrreducible →
        Representations.IsSubquotient U (Q.rightCohomologicalInduction Q.degree Z.inducing) →
        δ.Occurs U.coaction → Nonempty ((ABPTV.inCoordinates (P := P.pairCoordinates) ρX X) ≅ U) := by
  have hredA := C.ambient_isLinearlyReductive
  have hredB := C.levi_isLinearlyReductive
  obtain ⟨Eₐ⟩ := nonempty_finiteCoalgebraDecomposition C.ambientPoints hredA
  obtain ⟨Eₗ⟩ := nonempty_finiteCoalgebraDecomposition C.leviPoints hredB
  letI := Eₐ.decidable
  letI := Eₗ.decidable
  have hnilradicalDatum :=
    C.exists_prescribedLeviNilradicalSubquotient_of_gradedExactness_hc X hX
      (fun _ ↦ hredB) δ μ lambdaA hδ hlow.1 «hλ» hq
      (C.prescribedLevi_gradedExactness_of_lowest_hc X hredA hredB δ μ lambdaA hlow hδ «hλ» hq)
  obtain ⟨L, τ, ξ, χ, ψ, hL, hsub, hocc, hτ, hshift, «hλL», _, hψ, _⟩ := hnilradicalDatum
  let l := CompactHecke.localUnit Eₗ.summand Eₗ.internal {Eₗ.trivial}
  have hl := CompactHecke.integralAtTrivial_left
    Eₗ.summand Eₗ.internal Eₗ.trivial Eₗ.trivial_eq
  have hl₁ := CompactHecke.integralAtTrivial_one
    Eₗ.summand Eₗ.internal Eₗ.trivial Eₗ.trivial_eq
  have hHC := C.nilradicalCohomologySubquotient_isHarishChandra_hc X hredA hredB l hl hl₁ R L hL hsub
  obtain ⟨lam, hparam⟩ := Q.exists_leviInfinitesimalParameter L ψ hψ
  exact C.degreeZero_conclusion_of_prescribedLeviSubquotient_hc X hX hdeg Eₐ Eₗ
    δ μ lambdaA hlow hδ «hλ» hq L hL hHC hsub lam hparam τ ξ hτ hocc hshift «hλL»

theorem properBottomLayer_of_comparisonData_hc (δ : CompactType A₀) (μ lambdaA : C.Weight)
    (hX : (ABPTV.inCoordinates (P := P.pairCoordinates) ρX X).IsIrreducible) (hlow : D.IsLowest (ABPTV.inCoordinates (P := P.pairCoordinates) ρX X).coaction δ)
    (hδ : D.IsHighestWeight δ μ) («hλ» : C.IsLambdaA μ lambdaA)
    (hq : C.ContainsLambdaAParabolic lambdaA)
    (F : HCProperBottomLayerProofData C X δ μ lambdaA) :
    ∃ Z : ABPTV.CorrespondingLeviDatum C X μ lambdaA,
      Z.HermiticityPreserved ∧ Z.HasBottomLayerSignatures ∧
      (∀ Z' : ABPTV.CorrespondingLeviDatum C X μ lambdaA, Nonempty (Z.inducing ≅ Z'.inducing)) ∧
      ∀ U : Representations.{u} P.pairCoordinates, U.IsIrreducible →
        Representations.IsSubquotient U (Q.rightCohomologicalInduction Q.degree Z.inducing) →
        δ.Occurs U.coaction → Nonempty ((ABPTV.inCoordinates (P := P.pairCoordinates) ρX X) ≅ U) := by
  have hredA := C.ambient_isLinearlyReductive
  have hredB := C.levi_isLinearlyReductive
  obtain ⟨Eₐ⟩ := nonempty_finiteCoalgebraDecomposition C.ambientPoints hredA
  obtain ⟨Eₗ⟩ := nonempty_finiteCoalgebraDecomposition C.leviPoints hredB
  letI := Eₐ.decidable
  letI := Eₗ.decidable
  have hnilradicalDatum :=
    C.exists_prescribedLeviNilradicalSubquotient_of_gradedExactness_hc X hX
      (fun _ ↦ hredB) δ μ lambdaA hδ hlow.1 «hλ» hq
      (C.prescribedLevi_gradedExactness_of_lowest_hc X hredA hredB δ μ lambdaA hlow hδ «hλ» hq)
  obtain ⟨L, τ, ξ, χ, ψ, hL, hsub, hocc, hτ, hshift, «hλL», _, hψ, _⟩ := hnilradicalDatum
  let l := CompactHecke.localUnit Eₗ.summand Eₗ.internal {Eₗ.trivial}
  have hl := CompactHecke.integralAtTrivial_left
    Eₗ.summand Eₗ.internal Eₗ.trivial Eₗ.trivial_eq
  have hl₁ := CompactHecke.integralAtTrivial_one
    Eₗ.summand Eₗ.internal Eₗ.trivial Eₗ.trivial_eq
  have hHC := C.nilradicalCohomologySubquotient_isHarishChandra_hc X hredA hredB l hl hl₁ R L hL hsub
  obtain ⟨lam, hparam⟩ := Q.exists_leviInfinitesimalParameter L ψ hψ
  letI : FiniteDimensional ℂ (AlgebraicGroupLieAlgebra ℂ B) :=
    Q.compactLeviTangent_finiteDimensional
  have hselectedConstituent := C.selectedBottomLayer_exists_unique_of_prescribedLeviSubquotient_hc
    X C.leviConnected Eₐ Eₗ hredA hredB hX δ μ lambdaA hlow hδ «hλ» hq
    L lam hparam hL hsub τ ξ hτ hshift hocc
  obtain ⟨⟨realization⟩, hAmbientUnique, hLeviUnique, hMultiplicity⟩ := hselectedConstituent
  obtain ⟨W, hreflect, hform⟩ := F.lowestTypesAndForms Eₐ Eₗ L τ ξ lam hHC hL
    hsub hocc hτ hparam «hλL» hshift hlow hδ hLeviUnique (fun S ↦ (hMultiplicity S).2) realization
  let lowest := HCSelectedLowestTypeComparison.of_shiftedOccurrence W
    δ (hshift ▸ hδ) hlow hL lam hparam hτ hocc
  let Z := lowest.toDatum Eₐ Eₗ lam hHC hL hparam «hλL» hshift
  have hcomparisonForms := Z.hermitian_and_signatures_of_fixed_comparisons_hc
    Eₐ.summand Eₐ.internal Eₐ.finite Eₐ.trivial Eₐ.trivial_eq
    hX hreflect (fun b hb ↦
      ABPTV.CorrespondingLeviDatum.HCSelectedSourceComparison.exists_fixedForm Z
        (Classical.choice (hform b hb)) hX Eₗ hb)
  obtain ⟨hh, hs⟩ := hcomparisonForms
  have huniq (Z' : ABPTV.CorrespondingLeviDatum C X μ lambdaA) :
      Nonempty (Z.inducing ≅ Z'.inducing) := by
    change Nonempty (L ≅ Z'.inducing)
    have hweight : ξ = Z'.lowestWeight :=
      add_right_cancel (hshift.symm.trans Z'.weight_shift)
    exact hLeviUnique Z'.inducing Z'.irreducible (F.recoverInducing Z')
      (C.leviType_occurs_of_same_highestWeight Z'.inducing τ Z'.lowestType Z'.lowestWeight
        (hweight ▸ hτ) Z'.lowest.2.1 Z'.lowest.1)
  refine ⟨Z, hh, hs, huniq, ?_⟩
  change ∀ U : Representations.{u} P.pairCoordinates, U.IsIrreducible →
    Representations.IsSubquotient U (Q.rightCohomologicalInduction Q.degree L) →
    δ.Occurs U.coaction → Nonempty ((ABPTV.inCoordinates (P := P.pairCoordinates) ρX X) ≅ U)
  exact hAmbientUnique

theorem theorem23_of_properComparisonData_hc (P : CartanPair A₀ g₀) [ρX : P.pairCoordinates.Presentation]
    (h : ∀ (B : Type u) [CommRing B] [HopfAlgebra ℂ B]
      (X : Langlands.HarishChandra.HC.{u} ρX.pair)
      (D : CompactWeightData P) (Q : ProperThetaStableParabolic P B) [Q.ambientPair.Presentation]
      (C : BottomLayerCartan D Q) (δ : CompactType A₀) (μ lambdaA : C.Weight),
        (ABPTV.inCoordinates (P := P.pairCoordinates) ρX X).IsIrreducible → D.IsLowest (ABPTV.inCoordinates (P := P.pairCoordinates) ρX X).coaction δ → D.IsHighestWeight δ μ →
        C.IsLambdaA μ lambdaA → C.ContainsLambdaAParabolic lambdaA →
          Nonempty (HCProperBottomLayerProofData C X δ μ lambdaA)) :
    ABPTV.Theorem23Statement P := by
  refine ⟨?_, ABPTV.fullParabolic_bottomLayer P⟩
  intro B _ _ X D Q _ C δ μ lambdaA hX hlow hδ «hλ» hq
  obtain ⟨F⟩ := h B X D Q C δ μ lambdaA hX hlow hδ «hλ» hq
  exact properBottomLayer_of_comparisonData_hc C X δ μ lambdaA hX hlow hδ «hλ» hq F


/-- Only the comparison data in positive compact degree are needed
after the degree-zero proper-parabolic case. -/
theorem theorem23_of_positiveDegreeComparisonData_hc (P : CartanPair A₀ g₀) [ρX : P.pairCoordinates.Presentation]
    (h : ∀ (B : Type u) [CommRing B] [HopfAlgebra ℂ B]
      (X : Langlands.HarishChandra.HC.{u} ρX.pair)
      (D : CompactWeightData P) (Q : ProperThetaStableParabolic P B) [Q.ambientPair.Presentation]
      (C : BottomLayerCartan D Q) (δ : CompactType A₀) (μ lambdaA : C.Weight),
        0 < Q.degree → (ABPTV.inCoordinates (P := P.pairCoordinates) ρX X).IsIrreducible → D.IsLowest (ABPTV.inCoordinates (P := P.pairCoordinates) ρX X).coaction δ →
          D.IsHighestWeight δ μ → C.IsLambdaA μ lambdaA → C.ContainsLambdaAParabolic lambdaA →
          Nonempty (HCProperBottomLayerProofData C X δ μ lambdaA)) :
    ABPTV.Theorem23Statement P := by
  refine ⟨?_, ABPTV.fullParabolic_bottomLayer P⟩
  intro B _ _ X D Q _ C δ μ lambdaA hX hlow hδ «hλ» hq
  rcases Nat.eq_zero_or_pos Q.degree with hzero | hpos
  · exact properBottomLayer_of_degree_zero_hc C X δ μ lambdaA hX hlow hδ «hλ» hq hzero
  · obtain ⟨F⟩ := h B X D Q C δ μ lambdaA hpos hX hlow hδ «hλ» hq
    exact properBottomLayer_of_comparisonData_hc C X δ μ lambdaA hX hlow hδ «hλ» hq F

/-- After the two comparisons for the prescribed datum, the positive-degree
conclusion follows by recovery of every competing inducing module in the
nilradical cohomology of the selected constituent. -/
theorem theorem23_of_positiveDegreeLowestTypesAndForms_hc (P : CartanPair A₀ g₀) [ρX : P.pairCoordinates.Presentation]
    (h : ∀ (B : Type u) [CommRing B] [HopfAlgebra ℂ B]
      (X : Langlands.HarishChandra.HC.{u} ρX.pair)
      (D : CompactWeightData P) (Q : ProperThetaStableParabolic P B) [Q.ambientPair.Presentation]
      (C : BottomLayerCartan D Q) (δ : CompactType A₀) (μ lambdaA : C.Weight),
        0 < Q.degree → (ABPTV.inCoordinates (P := P.pairCoordinates) ρX X).IsIrreducible → D.IsLowest (ABPTV.inCoordinates (P := P.pairCoordinates) ρX X).coaction δ →
          D.IsHighestWeight δ μ → C.IsLambdaA μ lambdaA → C.ContainsLambdaAParabolic lambdaA →
          HCProperBottomLayerLowestTypesAndForms C X δ μ lambdaA) :
    ABPTV.Theorem23Statement P := by
  refine ⟨?_, ABPTV.fullParabolic_bottomLayer P⟩
  intro B _ _ X D Q _ C δ μ lambdaA hX hlow hδ «hλ» hq
  rcases Nat.eq_zero_or_pos Q.degree with hzero | hpos
  · exact properBottomLayer_of_degree_zero_hc C X δ μ lambdaA hX hlow hδ «hλ» hq hzero
  · have hk : Q.degree - 1 + 1 = Q.degree := by omega
    exact properBottomLayer_of_comparisonData_hc C X δ μ lambdaA hX hlow hδ «hλ» hq
      ⟨fun Z ↦ C.correspondingInducing_subquotient_of_selectedNilradical_hc
        X μ lambdaA δ hδ hlow.1 «hλ» hq Z (Q.degree - 1) hk,
        h B X D Q C δ μ lambdaA hpos hX hlow hδ «hλ» hq⟩

theorem theorem23_of_positiveDegreeLowestTypesAndMultiplicities_hc (P : CartanPair A₀ g₀) [ρX : P.pairCoordinates.Presentation]
    (h : ∀ (B : Type u) [CommRing B] [HopfAlgebra ℂ B]
      (X : Langlands.HarishChandra.HC.{u} ρX.pair)
      (D : CompactWeightData P) (Q : ProperThetaStableParabolic P B) [Q.ambientPair.Presentation]
      (C : BottomLayerCartan D Q) (δ : CompactType A₀) (μ lambdaA : C.Weight),
        0 < Q.degree → (ABPTV.inCoordinates (P := P.pairCoordinates) ρX X).IsIrreducible → D.IsLowest (ABPTV.inCoordinates (P := P.pairCoordinates) ρX X).coaction δ →
          D.IsHighestWeight δ μ → C.IsLambdaA μ lambdaA → C.ContainsLambdaAParabolic lambdaA →
          HCProperBottomLayerLowestTypesAndMultiplicities C X δ μ lambdaA) :
    ABPTV.Theorem23Statement P := by
  apply theorem23_of_positiveDegreeLowestTypesAndForms_hc P
  intro B _ _ X D Q _ C δ μ lambdaA hpos hX hlow hδ «hλ» hq
  have hk : Q.degree - 1 + 1 = Q.degree := by omega
  exact properBottomLayerLowestTypesAndForms_of_multiplicities_hc
    C X δ μ lambdaA «hλ» hq hX (Q.degree - 1) hk
    (h B X D Q C δ μ lambdaA hpos hX hlow hδ «hλ» hq)

end ClassicalFPP
