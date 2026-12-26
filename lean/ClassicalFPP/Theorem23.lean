import ClassicalFPP.SelectedSourceFormComparison
import ClassicalFPP.SelectedLowestTypeCorrespondence
import ClassicalFPP.DegreeZeroLowestType
import ClassicalFPP.LeviNilradicalAdmissibility
import ClassicalFPP.RationalCompactMultiplicityPositive
import ClassicalFPP.LowestTypeCommonProjection
import ClassicalFPP.CompactGradingStabilizerPointSeparation
import ClassicalFPP.FiniteSemisimpleCentralizer
import ClassicalFPP.RightInductionRealWeights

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
  {P : CartanPair A₀ g₀} {D : CompactWeightData P} {Q : ProperThetaStableParabolic P B}
  (C : BottomLayerCartan D Q) (X : HarishChandraAction P V)

local notation "A" => ℂ ⊗[ℝ] A₀
local notation "R" => Q.noncompactRadicalDegree
local notation "M" => Q.nilradicalCohomology C.leviPoints X.toGKModule R
local notation "γ" => P.pairCoordinatesConjugation C.realAdjoint
set_option quotPrecheck false in
local notation:max "comparisonImage" L:arg => GKModule.intertwinerImage
  ((GKModule.zuckermanDerived P.preservesBracket Q.ambient_preservesBracket
    Q.restriction.toCoalgHom.toLinearMap Q.degree).map (Q.normalizedOppositeToCoinduced L))


/-- The comparison of lowest compact types and invariant Hermitian forms
for a selected constituent obtained from the prescribed Levi subquotient. -/
def ProperBottomLayerLowestTypesAndForms (δ : CompactType A₀) (μ lambdaA : C.Weight) :
    Prop :=
  ∀ (Eₐ : FiniteCoalgebraDecomposition A) (Eₗ : FiniteCoalgebraDecomposition B)
    (L : GKModule.{u} Q.leviPair) (τ : LeviCompactType B) (ξ : C.Weight)
    (lam : Module.Dual ℂ Q.C.h) (hHC : L.IsHarishChandra) (hL : L.IsIrreducible),
    GKModule.IsSubquotient L (M) →
    ∀ (hocc : τ.Occurs L.coaction) (hτ : C.IsLeviHighestWeight τ ξ)
      (hparam : Q.HasLeviInfinitesimalCharacter L lam)
      («hλ» : C.IsLeviLambdaA ξ (lambdaA - Q.rhoU.comp C.includeCompact))
      (hshift : μ = ξ + C.noncompactShift)
      (hlow : D.IsLowest X.compactAction δ) (hδ : D.IsHighestWeight δ μ),
        (∀ L' : GKModule.{u} Q.leviPair, L'.IsIrreducible →
          GKModule.IsSubquotient L' M → τ.Occurs L'.coaction → Nonempty (L ≅ L')) →
        (∀ S : BottomLayerSubquotient Q L X,
          letI := δ.action; letI := S.source.coaction; letI := X.compactAction
          Function.Bijective (postcompose (U := Fin δ.dim → ℂ)
            (GKModule.toComoduleHom (GKModule.morphism_intertwines S.quotient)))) →
        BottomLayerSubquotient Q L X →
        ∃ W : SelectedShiftedOccurrence C X L τ ξ,
          let lowest := SelectedLowestTypeComparison.of_shiftedOccurrence W
            δ (hshift ▸ hδ) hlow hL lam hparam hτ hocc
          let Z := lowest.toDatum Eₐ Eₗ lam hHC hL hparam «hλ» hshift
          (X.IsHermitian → ∃ b : Z.LeviForm, b.toForm.Nondegenerate) ∧
          ∀ (b : Z.LeviForm), b.toForm.Nondegenerate →
            Nonempty (Z.SelectedSourceComparison b)


/-- The multiplicity comparison for dominant determinant shifts without
a compatible projected parameter, when the comparison image is reducible. -/
def IncompatibleHermitianShiftMultiplicity (L : GKModule.{u} Q.leviPair) : Prop :=
  ¬ (comparisonImage L).IsIrreducible →
  ∀ (b : L.InvariantHermitianForm (Q.leviPairConjugation C.realAdjoint)), b.toForm.Nondegenerate →
    ∀ (σ : LeviCompactType B) (ζ : C.Weight) (κ : CompactType A₀),
      σ.Occurs L.coaction → C.IsLeviHighestWeight σ ζ →
      C.compactDominant (ζ + C.noncompactShift) → D.IsHighestWeight κ (ζ + C.noncompactShift) →
      (¬ ∃ ν : C.Weight, C.IsCompatibleLambdaA (ζ + C.noncompactShift) ν) →
      letI := σ.action; letI := L.coaction; letI := κ.action; letI := X.compactAction
      Module.finrank ℂ (TauCeti.Comodule.Hom ℂ B (Fin σ.dim → ℂ) L.V) ≤
        Module.finrank ℂ (TauCeti.Comodule.Hom ℂ A (Fin κ.dim → ℂ) V)

/-- The remaining positive-degree inputs concern the determinant shifts
of low-cost inducing types and the multiplicities in the Hermitian case
when the comparison image is reducible and the shift lacks a compatible
projected parabolic. -/
def ProperBottomLayerLowestTypesAndMultiplicities (δ : CompactType A₀)
    (μ lambdaA : C.Weight) : Prop :=
  ∀ (L : GKModule.{u} Q.leviPair) (τ : LeviCompactType B) (ξ : C.Weight)
    (lam : Module.Dual ℂ Q.C.h) (hHC : L.IsHarishChandra) (hL : L.IsIrreducible),
    GKModule.IsSubquotient L M →
    τ.Occurs L.coaction → C.IsLeviHighestWeight τ ξ →
    Q.HasLeviInfinitesimalCharacter L lam →
    C.IsLeviLambdaA ξ (lambdaA - Q.rhoU.comp C.includeCompact) →
    μ = ξ + C.noncompactShift →
    D.IsLowest X.compactAction δ → D.IsHighestWeight δ μ →
    (∀ S : BottomLayerSubquotient Q L X,
      letI := δ.action; letI := S.source.coaction; letI := X.compactAction
      Function.Bijective (postcompose (U := Fin δ.dim → ℂ)
        (GKModule.toComoduleHom (GKModule.morphism_intertwines S.quotient)))) →
    BottomLayerSubquotient Q L X →
    (∀ (σ : LeviCompactType B) (ζ : C.Weight),
      σ.Occurs L.coaction → C.IsLeviHighestWeight σ ζ → C.leviCost ζ ≤ C.leviCost ξ →
      C.IsLeviLambdaAInSomePositiveSystem ζ (lambdaA - Q.rhoU.comp C.includeCompact) ∨
        ((comparisonImage L).IsIrreducible ∧ C.compactDominant (ζ + C.noncompactShift))) ∧
      IncompatibleHermitianShiftMultiplicity C X L

theorem properBottomLayerLowestTypesAndForms_of_multiplicities
    (δ : CompactType A₀) (μ lambdaA : C.Weight)
    («hλ» : C.IsLambdaA μ lambdaA) (hcontains : C.ContainsLambdaAParabolic lambdaA)
    (hX : X.IsIrreducible) (k : ℕ) (hk : k + 1 = Q.degree)
    (h : ProperBottomLayerLowestTypesAndMultiplicities C X δ μ lambdaA) :
    ProperBottomLayerLowestTypesAndForms C X δ μ lambdaA := by
  intro Eₐ Eₗ L τ ξ lam hHC hL hsub hocc hτ hparam «hλL» hshift hlow hδ huniq hq S
  obtain ⟨hpacket, hother⟩ :=
    h L τ ξ lam hHC hL hsub hocc hτ hparam «hλL» hshift hlow hδ hq S
  letI : FiniteDimensional ℂ (AlgebraicGroupLieAlgebra ℂ B) := Q.compactLeviTangent_finiteDimensional
  have hselect := (C.selectedBottomLayer_exists_unique_of_prescribedLeviSubquotient
    X C.leviConnected Eₐ Eₗ C.ambient_isLinearlyReductive C.levi_isLinearlyReductive
    hX δ μ lambdaA hlow hδ «hλ» hcontains L lam hparam hL hsub τ ξ hτ hshift hocc).2.1
  have hcompare (hJ : (comparisonImage L).IsIrreducible) :=
    C.exists_selectedComparisonImageIso_of_irreducible
      Eₐ Eₗ L hJ lam hparam X δ τ ξ (hshift ▸ hδ) hτ hocc hselect
  have hgrade (κ : CompactType A₀) (η : C.Weight)
      (hmin : D.IsLowest X.compactAction κ) (hη : D.IsHighestWeight κ η) :
      (η C.compactGrading).re ≤ (μ C.compactGrading).re := by
    have hr := C.selected_shiftedHighestWeight_isReal L hL S τ ξ μ lambdaA
      hτ hocc hshift «hλ» κ η hη hmin.1
    obtain ⟨b, hb, hdom, hp⟩ := C.lowestTypes_proj_eq_of_stabilizers X hX δ κ μ η lambdaA
      hδ hη hlow hmin «hλ» hr
      (fun a _ _ ↦ C.projectedParameterCompactStabilizer_pointsSeparate_of_connected a
        (C.projectedParameterCompactStabilizer_connected a))
      (fun a _ _ ↦ C.projectedParameterCompactStabilizer_connected a)
    exact C.real_grading_le_of_projectedParameter_le μ η lambdaA lambdaA «hλ» hcontains
      b hb hdom hp le_rfl
  let W := SelectedShiftedOccurrence.of_forward_and_grading_bound C X Eₐ Eₗ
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
      letI := X.compactAction
      letI := (L.admissible hHC) σ.dim σ.action σ.simple
      letI := X.admissible κ.dim κ.action κ.simple
      obtain ⟨f, hf⟩ := ho
      have hf' : f ≠ 0 := fun hz ↦ hf (congrArg TauCeti.Comodule.Hom.toLinearMap hz)
      have hm : Module.finrank ℂ (TauCeti.Comodule.Hom ℂ B (Fin σ.dim → ℂ) L.V) ≤
          Module.finrank ℂ (TauCeti.Comodule.Hom ℂ A (Fin κ.dim → ℂ) V) := by
        rcases hcomp with hν | hJ
        · exact C.selected_shifted_multiplicity_le_of_compatibleProjection Eₐ Eₗ L hL S hsub
            σ ζ lambdaA hz ⟨f, hf⟩ hν κ hκ
        · obtain ⟨e⟩ := hcompare hJ
          exact (C.selected_shifted_multiplicity_eq_of_comparisonImageIso
            Eₐ Eₗ L lam hparam X e κ σ ζ hκ hz ⟨f, hf⟩).le
      have hpos := (hom_finrank_pos_iff σ.action L.coaction).mpr ⟨f, hf'⟩
      exact ⟨κ, hκ, (κ.occurs_iff_finrank_pos X.compactAction).mpr (hpos.trans_le hm), hm⟩) hgrade
  let lowest := SelectedLowestTypeComparison.of_shiftedOccurrence W
    δ (hshift ▸ hδ) hlow hL lam hparam hτ hocc
  let Z := lowest.toDatum Eₐ Eₗ lam hHC hL hparam «hλL» hshift
  have hμ := C.isRealWeight_of_isLambdaA «hλ»
  refine ⟨W, ?_, ?_⟩
  · intro hH
    exact C.exists_prescribedLeviForm_of_hermitian_of_positiveDegree δ
      X hX hlow.1 L W.realization Eₐ Eₗ lam hparam hL hHC
      τ ξ (lambdaA - Q.rhoU.comp C.includeCompact) hτ hocc
      (hshift ▸ hδ) «hλL» (hq W.realization) huniq μ lambdaA hshift «hλ» hcontains k hk hH
  · intro b hb
    refine Z.exists_selectedSourceComparison_of_shifted_multiplicity_le
      hX Eₐ Eₗ δ hδ hμ hlow.1 (fun σ ζ κ ho hz hd hκ ↦ ?_) b hb
    by_cases hJ : (comparisonImage L).IsIrreducible
    · obtain ⟨e⟩ := hcompare hJ
      exact (C.selected_shifted_multiplicity_eq_of_comparisonImageIso
        Eₐ Eₗ L lam hparam X e κ σ ζ hκ hz ho).le
    · by_cases hp : ∃ ν : C.Weight, C.IsCompatibleLambdaA (ζ + C.noncompactShift) ν
      · obtain ⟨ν, hν⟩ := hp
        exact C.selected_shifted_multiplicity_le_of_compatibleProjection Eₐ Eₗ L hL S hsub
          σ ζ ν hz ho hν κ hκ
      · exact hother hJ b hb σ ζ κ ho hz hd hκ hp


/-- The two comparisons used to assemble the proper-parabolic conclusion. -/
structure ProperBottomLayerProofData (δ : CompactType A₀) (μ lambdaA : C.Weight) where
  recoverInducing : ∀ Z : CorrespondingLeviDatum C X μ lambdaA,
    GKModule.IsSubquotient Z.inducing M
  lowestTypesAndForms : ProperBottomLayerLowestTypesAndForms C X δ μ lambdaA


include C in
open GKModule TauCeti.Comodule in
/-- The full prescribed compact multiplicity yields a single source
through which every realization of the selected constituent factors. -/
theorem exists_common_selectedBottomLayer_of_fullMultiplicity
    (hX : X.IsIrreducible) (L : GKModule.{u} Q.leviPair) (δ : CompactType A₀)
    (S : BottomLayerSubquotient Q L X) (hocc : δ.Occurs X.compactAction)
    (hmult : ∀ S' : BottomLayerSubquotient Q L X,
        letI := δ.action
        letI := S'.source.coaction
        letI := X.compactAction
        letI := (Q.rightCohomologicalInduction Q.degree L).coaction
        Function.Bijective (postcompose (U := Fin δ.dim → ℂ)
          (toComoduleHom (morphism_intertwines S'.inclusion))) ∧
        Function.Bijective (postcompose (U := Fin δ.dim → ℂ)
          (toComoduleHom (morphism_intertwines S'.quotient)))) :
    ∃ T : BottomLayerSubquotient Q L X, ∀ S' : BottomLayerSubquotient Q L X,
      ∃ (f : S'.source ⟶ T.source) (a : X.toGKModule ≅ X.toGKModule),
        f ≫ T.inclusion = S'.inclusion ∧ f ≫ T.quotient = S'.quotient ≫ a.hom := by
  let I := Q.rightCohomologicalInduction Q.degree L
  letI : FiniteDimensional ℂ (AlgebraicGroupLieAlgebra ℂ A) :=
    Module.Finite.of_injective P.inclusion.toLinearMap P.injective_inclusion
  letI := δ.action
  letI := I.coaction
  letI := S.source.coaction
  letI := X.compactAction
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
      (P.compactTypePairLift_simple C.ambientPoints δ)
      (show X.toGKModule.IsIrreducible from hX) S.inclusion
      S.quotient S.injective S.surjective hI'
      (fun U a b ha hb ↦ by
        letI := U.coaction
        have hU := hmult ⟨U, a, b, ha, hb⟩
        exact ⟨(lift (toComoduleHom (morphism_intertwines a)) hU.1).surjective,
          (lift (toComoduleHom (morphism_intertwines b)) hU.2).injective⟩)
  obtain ⟨T, j, r, hj, hr, hall⟩ := hcommonSource
  exact ⟨⟨T, j, r, hj, hr⟩, fun S' ↦ hall S'.source S'.inclusion S'.quotient S'.injective S'.surjective⟩

theorem properBottomLayer_of_degree_zero (δ : CompactType A₀) (μ lambdaA : C.Weight)
    (hX : X.IsIrreducible) (hlow : D.IsLowest X.compactAction δ)
    (hδ : D.IsHighestWeight δ μ) («hλ» : C.IsLambdaA μ lambdaA)
    (hq : C.ContainsLambdaAParabolic lambdaA)
    (hdeg : Q.degree = 0) :
    ∃ Z : CorrespondingLeviDatum C X μ lambdaA,
      Z.HermiticityPreserved ∧ Z.HasBottomLayerSignatures ∧
      (∀ Z' : CorrespondingLeviDatum C X μ lambdaA, Nonempty (Z.inducing ≅ Z'.inducing)) ∧
      ∀ U : GKModule.{u} P.pairCoordinates, U.IsIrreducible →
        GKModule.IsSubquotient U (Q.rightCohomologicalInduction Q.degree Z.inducing) →
        δ.Occurs U.coaction → Nonempty (X.toGKModule ≅ U) := by
  have hredA := C.ambient_isLinearlyReductive
  have hredB := C.levi_isLinearlyReductive
  obtain ⟨Eₐ⟩ := nonempty_finiteCoalgebraDecomposition C.ambientPoints hredA
  obtain ⟨Eₗ⟩ := nonempty_finiteCoalgebraDecomposition C.leviPoints hredB
  letI := Eₐ.decidable
  letI := Eₗ.decidable
  have hnilradicalDatum :=
    C.exists_prescribedLeviNilradicalSubquotient_of_gradedExactness X hX
      (fun _ ↦ hredB) δ μ lambdaA hδ hlow.1 «hλ» hq
      (C.prescribedLevi_gradedExactness_of_lowest X hredA hredB δ μ lambdaA hlow hδ «hλ» hq)
  obtain ⟨L, τ, ξ, χ, ψ, hL, hsub, hocc, hτ, hshift, «hλL», _, hψ, _⟩ := hnilradicalDatum
  let l := CompactHecke.localUnit Eₗ.summand Eₗ.internal {Eₗ.trivial}
  have hl := CompactHecke.integralAtTrivial_left
    Eₗ.summand Eₗ.internal Eₗ.trivial Eₗ.trivial_eq
  have hl₁ := CompactHecke.integralAtTrivial_one
    Eₗ.summand Eₗ.internal Eₗ.trivial Eₗ.trivial_eq
  have hHC := C.nilradicalCohomologySubquotient_isHarishChandra X hredA hredB l hl hl₁ R L hL hsub
  obtain ⟨lam, hparam⟩ := Q.exists_leviInfinitesimalParameter L ψ hψ
  exact C.degreeZero_conclusion_of_prescribedLeviSubquotient X hX hdeg Eₐ Eₗ
    δ μ lambdaA hlow hδ «hλ» hq L hL hHC hsub lam hparam τ ξ hτ hocc hshift «hλL»

theorem properBottomLayer_of_comparisonData (δ : CompactType A₀) (μ lambdaA : C.Weight)
    (hX : X.IsIrreducible) (hlow : D.IsLowest X.compactAction δ)
    (hδ : D.IsHighestWeight δ μ) («hλ» : C.IsLambdaA μ lambdaA)
    (hq : C.ContainsLambdaAParabolic lambdaA)
    (F : ProperBottomLayerProofData C X δ μ lambdaA) :
    ∃ Z : CorrespondingLeviDatum C X μ lambdaA,
      Z.HermiticityPreserved ∧ Z.HasBottomLayerSignatures ∧
      (∀ Z' : CorrespondingLeviDatum C X μ lambdaA, Nonempty (Z.inducing ≅ Z'.inducing)) ∧
      ∀ U : GKModule.{u} P.pairCoordinates, U.IsIrreducible →
        GKModule.IsSubquotient U (Q.rightCohomologicalInduction Q.degree Z.inducing) →
        δ.Occurs U.coaction → Nonempty (X.toGKModule ≅ U) := by
  have hredA := C.ambient_isLinearlyReductive
  have hredB := C.levi_isLinearlyReductive
  obtain ⟨Eₐ⟩ := nonempty_finiteCoalgebraDecomposition C.ambientPoints hredA
  obtain ⟨Eₗ⟩ := nonempty_finiteCoalgebraDecomposition C.leviPoints hredB
  letI := Eₐ.decidable
  letI := Eₗ.decidable
  have hnilradicalDatum :=
    C.exists_prescribedLeviNilradicalSubquotient_of_gradedExactness X hX
      (fun _ ↦ hredB) δ μ lambdaA hδ hlow.1 «hλ» hq
      (C.prescribedLevi_gradedExactness_of_lowest X hredA hredB δ μ lambdaA hlow hδ «hλ» hq)
  obtain ⟨L, τ, ξ, χ, ψ, hL, hsub, hocc, hτ, hshift, «hλL», _, hψ, _⟩ := hnilradicalDatum
  let l := CompactHecke.localUnit Eₗ.summand Eₗ.internal {Eₗ.trivial}
  have hl := CompactHecke.integralAtTrivial_left
    Eₗ.summand Eₗ.internal Eₗ.trivial Eₗ.trivial_eq
  have hl₁ := CompactHecke.integralAtTrivial_one
    Eₗ.summand Eₗ.internal Eₗ.trivial Eₗ.trivial_eq
  have hHC := C.nilradicalCohomologySubquotient_isHarishChandra X hredA hredB l hl hl₁ R L hL hsub
  obtain ⟨lam, hparam⟩ := Q.exists_leviInfinitesimalParameter L ψ hψ
  letI : FiniteDimensional ℂ (AlgebraicGroupLieAlgebra ℂ B) :=
    Q.compactLeviTangent_finiteDimensional
  have hselectedConstituent := C.selectedBottomLayer_exists_unique_of_prescribedLeviSubquotient
    X C.leviConnected Eₐ Eₗ hredA hredB hX δ μ lambdaA hlow hδ «hλ» hq
    L lam hparam hL hsub τ ξ hτ hshift hocc
  obtain ⟨⟨realization⟩, hAmbientUnique, hLeviUnique, hMultiplicity⟩ := hselectedConstituent
  obtain ⟨W, hreflect, hform⟩ := F.lowestTypesAndForms Eₐ Eₗ L τ ξ lam hHC hL
    hsub hocc hτ hparam «hλL» hshift hlow hδ hLeviUnique (fun S ↦ (hMultiplicity S).2) realization
  let lowest := SelectedLowestTypeComparison.of_shiftedOccurrence W
    δ (hshift ▸ hδ) hlow hL lam hparam hτ hocc
  let Z := lowest.toDatum Eₐ Eₗ lam hHC hL hparam «hλL» hshift
  have hcomparisonForms := Z.hermitian_and_signatures_of_fixed_comparisons
    Eₐ.summand Eₐ.internal Eₐ.finite Eₐ.trivial Eₐ.trivial_eq
    hX hreflect (fun b hb ↦
      CorrespondingLeviDatum.SelectedSourceComparison.exists_fixedForm Z
        (Classical.choice (hform b hb)) hX Eₗ hb)
  obtain ⟨hh, hs⟩ := hcomparisonForms
  have huniq (Z' : CorrespondingLeviDatum C X μ lambdaA) :
      Nonempty (Z.inducing ≅ Z'.inducing) := by
    change Nonempty (L ≅ Z'.inducing)
    have hweight : ξ = Z'.lowestWeight :=
      add_right_cancel (hshift.symm.trans Z'.weight_shift)
    exact hLeviUnique Z'.inducing Z'.irreducible (F.recoverInducing Z')
      (C.leviType_occurs_of_same_highestWeight Z'.inducing τ Z'.lowestType Z'.lowestWeight
        (hweight ▸ hτ) Z'.lowest.2.1 Z'.lowest.1)
  refine ⟨Z, hh, hs, huniq, ?_⟩
  change ∀ U : GKModule.{u} P.pairCoordinates, U.IsIrreducible →
    GKModule.IsSubquotient U (Q.rightCohomologicalInduction Q.degree L) →
    δ.Occurs U.coaction → Nonempty (X.toGKModule ≅ U)
  exact hAmbientUnique

theorem theorem23_of_properComparisonData (P : CartanPair A₀ g₀)
    (h : ∀ (B : Type u) [CommRing B] [HopfAlgebra ℂ B]
      (V : Type u) [AddCommGroup V] [Module ℂ V] (X : HarishChandraAction P V)
      (D : CompactWeightData P) (Q : ProperThetaStableParabolic P B)
      (C : BottomLayerCartan D Q) (δ : CompactType A₀) (μ lambdaA : C.Weight),
        X.IsIrreducible → D.IsLowest X.compactAction δ → D.IsHighestWeight δ μ →
        C.IsLambdaA μ lambdaA → C.ContainsLambdaAParabolic lambdaA →
          Nonempty (ProperBottomLayerProofData C X δ μ lambdaA)) :
    Theorem23Statement P := by
  refine ⟨?_, fullParabolicBottomLayerStatement P⟩
  intro B _ _ V _ _ X D Q C δ μ lambdaA hX hlow hδ «hλ» hq
  obtain ⟨F⟩ := h B V X D Q C δ μ lambdaA hX hlow hδ «hλ» hq
  exact properBottomLayer_of_comparisonData C X δ μ lambdaA hX hlow hδ «hλ» hq F


/-- Only the comparison data in positive compact degree are needed
after the degree-zero proper-parabolic case. -/
theorem theorem23_of_positiveDegreeComparisonData (P : CartanPair A₀ g₀)
    (h : ∀ (B : Type u) [CommRing B] [HopfAlgebra ℂ B]
      (V : Type u) [AddCommGroup V] [Module ℂ V] (X : HarishChandraAction P V)
      (D : CompactWeightData P) (Q : ProperThetaStableParabolic P B)
      (C : BottomLayerCartan D Q) (δ : CompactType A₀) (μ lambdaA : C.Weight),
        0 < Q.degree → X.IsIrreducible → D.IsLowest X.compactAction δ →
          D.IsHighestWeight δ μ → C.IsLambdaA μ lambdaA → C.ContainsLambdaAParabolic lambdaA →
          Nonempty (ProperBottomLayerProofData C X δ μ lambdaA)) :
    Theorem23Statement P := by
  refine ⟨?_, fullParabolicBottomLayerStatement P⟩
  intro B _ _ V _ _ X D Q C δ μ lambdaA hX hlow hδ «hλ» hq
  rcases Nat.eq_zero_or_pos Q.degree with hzero | hpos
  · exact properBottomLayer_of_degree_zero C X δ μ lambdaA hX hlow hδ «hλ» hq hzero
  · obtain ⟨F⟩ := h B V X D Q C δ μ lambdaA hpos hX hlow hδ «hλ» hq
    exact properBottomLayer_of_comparisonData C X δ μ lambdaA hX hlow hδ «hλ» hq F

/-- After the two comparisons for the prescribed datum, the positive-degree
conclusion follows by recovery of every competing inducing module in the
nilradical cohomology of the selected constituent. -/
theorem theorem23_of_positiveDegreeLowestTypesAndForms (P : CartanPair A₀ g₀)
    (h : ∀ (B : Type u) [CommRing B] [HopfAlgebra ℂ B]
      (V : Type u) [AddCommGroup V] [Module ℂ V] (X : HarishChandraAction P V)
      (D : CompactWeightData P) (Q : ProperThetaStableParabolic P B)
      (C : BottomLayerCartan D Q) (δ : CompactType A₀) (μ lambdaA : C.Weight),
        0 < Q.degree → X.IsIrreducible → D.IsLowest X.compactAction δ →
          D.IsHighestWeight δ μ → C.IsLambdaA μ lambdaA → C.ContainsLambdaAParabolic lambdaA →
          ProperBottomLayerLowestTypesAndForms C X δ μ lambdaA) :
    Theorem23Statement P := by
  refine ⟨?_, fullParabolicBottomLayerStatement P⟩
  intro B _ _ V _ _ X D Q C δ μ lambdaA hX hlow hδ «hλ» hq
  rcases Nat.eq_zero_or_pos Q.degree with hzero | hpos
  · exact properBottomLayer_of_degree_zero C X δ μ lambdaA hX hlow hδ «hλ» hq hzero
  · have hk : Q.degree - 1 + 1 = Q.degree := by omega
    exact properBottomLayer_of_comparisonData C X δ μ lambdaA hX hlow hδ «hλ» hq
      ⟨fun Z ↦ C.correspondingInducing_subquotient_of_selectedNilradical
        X μ lambdaA δ hδ hlow.1 «hλ» hq Z (Q.degree - 1) hk,
        h B V X D Q C δ μ lambdaA hpos hX hlow hδ «hλ» hq⟩

theorem theorem23_of_positiveDegreeLowestTypesAndMultiplicities (P : CartanPair A₀ g₀)
    (h : ∀ (B : Type u) [CommRing B] [HopfAlgebra ℂ B]
      (V : Type u) [AddCommGroup V] [Module ℂ V] (X : HarishChandraAction P V)
      (D : CompactWeightData P) (Q : ProperThetaStableParabolic P B)
      (C : BottomLayerCartan D Q) (δ : CompactType A₀) (μ lambdaA : C.Weight),
        0 < Q.degree → X.IsIrreducible → D.IsLowest X.compactAction δ →
          D.IsHighestWeight δ μ → C.IsLambdaA μ lambdaA → C.ContainsLambdaAParabolic lambdaA →
          ProperBottomLayerLowestTypesAndMultiplicities C X δ μ lambdaA) :
    Theorem23Statement P := by
  apply theorem23_of_positiveDegreeLowestTypesAndForms P
  intro B _ _ V _ _ X D Q C δ μ lambdaA hpos hX hlow hδ «hλ» hq
  have hk : Q.degree - 1 + 1 = Q.degree := by omega
  exact properBottomLayerLowestTypesAndForms_of_multiplicities
    C X δ μ lambdaA «hλ» hq hX (Q.degree - 1) hk
    (h B V X D Q C δ μ lambdaA hpos hX hlow hδ «hλ» hq)

end ClassicalFPP
