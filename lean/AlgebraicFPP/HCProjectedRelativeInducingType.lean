import ClassicalFPP.ProjectedRelativeInducingType
import AlgebraicFPP.HCForms
import AlgebraicFPP.HCBottomLayer
import AlgebraicFPP.HCPrescribedLeviNilradicalSubquotient
import AlgebraicFPP.HCLeviNilradicalAdmissibility
import AlgebraicFPP.HCPrescribedLeviLowestCohomologySurvival
import AlgebraicFPP.HCSelectedBottomLayerRealization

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

/-- Select the intermediate constituent using an isomorphism of the
two ambient inductions. Only its action on the prescribed compact
multiplicity and the uniqueness of the ambient constituent are used. -/
theorem exists_intermediate_of_inductionIso_hc
    {X : Langlands.HarishChandra.HC.{u} ρX.pair} (L : Representations.{u} Q.leviPair)
    (δ : CompactType A₀) (τ : LeviCompactType B) (ξ : C.Weight)
    (hδ : D.IsHighestWeight δ (ξ + C.noncompactShift)) (hτ : C.IsLeviHighestWeight τ ξ)
    (hd : δ.Occurs (ABPTV.inCoordinates (P := P.pairCoordinates) ρX X).coaction)
    (hscalar : ∀ x, L.action Q.gradingInLevi x = (ξ C.compactGrading) • x)
    (hfin : ∀ (T : Type u) [AddCommGroup T] [Module ℂ T] [FiniteDimensional ℂ T]
      (c : TauCeti.Comodule ℂ B T), letI := c; letI := L.coaction; Module.Finite ℂ (Hom ℂ B T L.V))
    (W : Representations.{u} P.pairCoordinates)
    (e : W ≅ Q.rightCohomologicalInduction Q.degree L)
    (hsubX : Representations.IsSubquotient (ABPTV.inCoordinates (P := P.pairCoordinates) ρX X) W)
    (huniq : ∀ Y : Representations.{u} P.pairCoordinates, Y.IsIrreducible → δ.Occurs Y.coaction →
      Representations.IsSubquotient Y W → Nonempty ((ABPTV.inCoordinates (P := P.pairCoordinates) ρX X) ≅ Y)) :
    ∃ Y : Representations.{u} Q.leviPair, Y.IsHarishChandra ∧ Y.IsIrreducible ∧ τ.Occurs Y.coaction ∧
      Representations.IsSubquotient Y L ∧ Nonempty (ABPTV.BottomLayerSubquotient Q Y X) := by
  let Eₐ := Classical.choice (nonempty_finiteCoalgebraDecomposition C.ambientPoints C.ambient_isLinearlyReductive)
  let Eₗ := Classical.choice (nonempty_finiteCoalgebraDecomposition C.leviPoints C.levi_isLinearlyReductive)
  letI : FiniteDimensional ℂ (AlgebraicGroupLieAlgebra ℂ B) := Q.compactLeviTangent_finiteDimensional
  have hocc : τ.Occurs L.coaction := by
    obtain ⟨M, i, q, hi, hq⟩ := hsubX
    letI := Eₐ.decidable
    letI := Eₗ.decidable
    letI := τ.action
    letI := δ.action
    letI := (ABPTV.inCoordinates (P := P.pairCoordinates) ρX X).coaction
    letI := M.coaction
    letI := (Q.rightCohomologicalInduction Q.degree L).coaction
    letI := L.coaction
    obtain ⟨f, hf⟩ := hd
    let p := toComoduleHom (morphism_intertwines q)
    obtain ⟨v, hv⟩ := postcompose_surjective C.ambient_isLinearlyReductive p hq f
    let j := toComoduleHom (morphism_intertwines (i ≫ e.hom))
    have hj : Function.Injective j := (injective_of_mono e.hom).comp hi
    let g := postcompose («U» := Fin δ.dim → ℂ) j v
    have hg : g ≠ 0 := by
      intro hz
      have h₀ : v = 0 := postcompose_injective («U» := Fin δ.dim → ℂ) j hj
        (hz.trans (postcompose («U» := Fin δ.dim → ℂ) j).map_zero.symm)
      apply hf
      rw [← hv, h₀, map_zero]
      rfl
    have hm := C.exists_ambientMultiplicityEquiv_leviMultiplicity_of_grading
      Eₐ.summand Eₐ.internal Eₐ.finite Eₗ.summand Eₗ.internal Eₗ.finite
      Eₐ.trivial Eₐ.trivial_eq Eₗ.trivial Eₗ.trivial_eq L δ τ ξ hδ hτ (by
        intro x
        refine (Q.leviDeterminantTwist_apply L.action Q.gradingInLevi x).trans ?_
        exact (congrArg (· + Q.determinantTrace Q.gradingInLevi • x) (hscalar x)).trans
          (add_smul _ _ _).symm)
    obtain ⟨m⟩ := hm
    refine ⟨m g, ?_⟩
    intro hz
    exact hg (m.injective ((Hom.ext (LinearMap.congr_fun hz)).trans (map_zero m).symm))
  have hrelativeSource :=
    C.exists_leviSubquotient_preserving_inducedType Eₐ Eₗ L δ τ ξ hδ hτ hocc hscalar hfin
  obtain ⟨Y, hYHC, hY, hτY, hsub, X', hX', hδX', hsubY, hsubW⟩ := hrelativeSource
  obtain ⟨T, i, q, hi, hq⟩ := hsubW
  obtain ⟨Xiso⟩ := huniq X' hX' hδX' ⟨T, i ≫ e.inv, q, (injective_of_mono e.inv).comp hi, hq⟩
  obtain ⟨S, j, p', hj, hp'⟩ := hsubY
  exact ⟨Y, hYHC, hY, hτY, hsub, ⟨S, j, p' ≫ Xiso.inv, hj, (surjective_of_epi Xiso.inv).comp hp'⟩⟩

/-- The selected constituent of induction from the projected parabolic
is obtained by outer induction from an irreducible subquotient of the
actual relative cohomology, provided the prescribed relative type occurs
at the common outer grading and the fine induction has uniqueness on
the prescribed ambient type. -/
theorem exists_projectedRelativeInducingSubquotient_hc
    {X : Langlands.HarishChandra.HC.{u} ρX.pair} (Z : Representations.{u} (Q₁).leviPair)
    (hZ : Z.IsHarishChandra) (lam : Module.Dual ℂ (Q₁).C.h) (hχ : (Q₁).HasLeviInfinitesimalCharacter Z lam)
    (δ : CompactType A₀) (τ : LeviCompactType B) (ξ : C.Weight)
    (hδ : D.IsHighestWeight δ (ξ + C.noncompactShift)) (hτ : C.IsLeviHighestWeight τ ξ)
    (S₀ : ABPTV.BottomLayerSubquotient Q₁ Z X) (hd : δ.Occurs (ABPTV.inCoordinates (P := P.pairCoordinates) ρX X).coaction)
    (hscalar : ∀ x, (U Z).action Q.gradingInLevi x = (ξ C.compactGrading) • x)
    (huniq : ∀ Y : Representations.{u} P.pairCoordinates, Y.IsIrreducible → δ.Occurs Y.coaction →
      Representations.IsSubquotient Y ((Q₁).rightCohomologicalInduction (Q₁).degree Z) →
        Nonempty ((ABPTV.inCoordinates (P := P.pairCoordinates) ρX X) ≅ Y)) :
    ∃ Y : Representations.{u} Q.leviPair, Y.IsHarishChandra ∧ Y.IsIrreducible ∧ τ.Occurs Y.coaction ∧
      Representations.IsSubquotient Y (U Z) ∧ Nonempty (ABPTV.BottomLayerSubquotient Q Y X) := by
  let C₀ := C.projectedParameterBottomLayerCartan a ha hNonzero hPoints hc
  let E₁ := Classical.choice (nonempty_finiteCoalgebraDecomposition hPoints C₀.levi_isLinearlyReductive)
  letI := E₁.decidable
  let l := CompactHecke.localUnit E₁.summand E₁.internal {E₁.trivial}
  have hl := CompactHecke.integralAtTrivial_left E₁.summand E₁.internal E₁.trivial E₁.trivial_eq
  have h₁ := CompactHecke.integralAtTrivial_one E₁.summand E₁.internal E₁.trivial E₁.trivial_eq
  have hχ' := hχ
  obtain ⟨p, _, hcentral⟩ := hχ'
  obtain ⟨s, hs⟩ := (Q₁).exists_gradingInLevi_scalar_of_infinitesimalCharacter Z.action _ hcentral
  have hfin₁ (T : Type u) [AddCommGroup T] [Module ℂ T] [FiniteDimensional ℂ T]
      (c : TauCeti.Comodule ℂ C₁ T) : letI := c; letI := Z.coaction; Module.Finite ℂ (Hom ℂ C₁ T Z.V) :=
    Z.finite_compactHom hZ T c
  have hfin (T : Type u) [AddCommGroup T] [Module ℂ T] [FiniteDimensional ℂ T]
      (c : TauCeti.Comodule ℂ B T) : letI := c; letI := (U Z).coaction; Module.Finite ℂ (Hom ℂ B T (U Z).V) :=
    (N).finite_relativeRightInduction_compactHom hPoints C.leviPoints C₀.levi_isLinearlyReductive
      C.levi_isLinearlyReductive Z (C₀.tangent C₀.compactGrading)
      C₀.levi_inclusion_tangent_compactGrading s hs hfin₁ (R).degree T c
  exact C.exists_intermediate_of_inductionIso_hc (U Z) δ τ ξ hδ hτ hd hscalar hfin
    ((Q₁).rightCohomologicalInduction (Q₁).degree Z) (C.projectedRightInductionStagesIsoObj a ha h Z hZ lam hχ)
    ⟨S₀.source, S₀.inclusion, S₀.quotient, S₀.injective, S₀.surjective⟩ huniq

/-- The selected inducing module with the prescribed compact type,
before any comparison of two parabolics. -/
private theorem exists_inducingData_of_lowest_hc
    {X : Langlands.HarishChandra.HC.{u} ρX.pair} (hX : (ABPTV.inCoordinates (P := P.pairCoordinates) ρX X).IsIrreducible)
    (δ : CompactType A₀) (μ b : C.Weight)
    (hlow : D.IsLowest (ABPTV.inCoordinates (P := P.pairCoordinates) ρX X).coaction δ) (hδ : D.IsHighestWeight δ μ)
    (hb : C.IsLambdaA μ b) (hq : C.ContainsLambdaAParabolic b) :
    ∃ (Z : Representations.{u} Q.leviPair) (τ : LeviCompactType B) (ξ : C.Weight)
      (lam : Module.Dual ℂ Q.C.h), Z.IsHarishChandra ∧ Z.IsIrreducible ∧
      Q.HasLeviInfinitesimalCharacter Z lam ∧ τ.Occurs Z.coaction ∧
      C.IsLeviHighestWeight τ ξ ∧ μ = ξ + C.noncompactShift ∧
      (∀ v, Z.action Q.gradingInLevi v = ξ C.compactGrading • v) ∧
      Nonempty (ABPTV.BottomLayerSubquotient Q Z X) ∧
      ∀ Y : Representations.{u} P.pairCoordinates, Y.IsIrreducible →
        Representations.IsSubquotient Y (Q.rightCohomologicalInduction Q.degree Z) →
          δ.Occurs Y.coaction → Nonempty ((ABPTV.inCoordinates (P := P.pairCoordinates) ρX X) ≅ Y) := by
  have hredA := C.ambient_isLinearlyReductive
  have hredB := C.levi_isLinearlyReductive
  let Eₐ := Classical.choice (nonempty_finiteCoalgebraDecomposition C.ambientPoints hredA)
  let Eₗ := Classical.choice (nonempty_finiteCoalgebraDecomposition C.leviPoints hredB)
  letI : FiniteDimensional ℂ (AlgebraicGroupLieAlgebra ℂ B) := Q.compactLeviTangent_finiteDimensional
  have hdata :=
    C.exists_prescribedLeviNilradicalSubquotient_of_gradedExactness_hc X hX
      (fun _ ↦ hredB) δ μ b hδ hlow.1 hb hq
      (C.prescribedLevi_gradedExactness_of_lowest_hc X hredA hredB δ μ b hlow hδ hb hq)
  obtain ⟨Z, τ, ξ, _, ψ, hZ, hsub, ho, hτ, hshift, _, _, hψ, _⟩ := hdata
  obtain ⟨lam, hχ⟩ := Q.exists_leviInfinitesimalParameter Z ψ hψ
  letI := Eₗ.decidable
  let l := CompactHecke.localUnit Eₗ.summand Eₗ.internal {Eₗ.trivial}
  have hl := CompactHecke.integralAtTrivial_left Eₗ.summand Eₗ.internal Eₗ.trivial Eₗ.trivial_eq
  have h₁ := CompactHecke.integralAtTrivial_one Eₗ.summand Eₗ.internal Eₗ.trivial Eₗ.trivial_eq
  have hHC := C.nilradicalCohomologySubquotient_isHarishChandra_hc X hredA hredB l hl h₁
    Q.noncompactRadicalDegree Z hZ hsub
  have hsel := C.selectedBottomLayer_exists_unique_of_prescribedLeviSubquotient_hc
    X C.leviConnected Eₐ Eₗ hredA hredB hX δ μ b hlow hδ hb hq Z lam hχ hZ hsub τ ξ hτ hshift ho
  obtain ⟨s, hs⟩ := Q.exists_gradingInLevi_scalar_of_infinitesimalCharacter Z.action ψ hψ
  have he := C.grading_scalar_eq_of_leviHighestWeight Z τ ξ hτ ho s hs
  exact ⟨Z, τ, ξ, lam, hHC, hZ, hχ, ho, hτ, hshift,
    fun v ↦ (hs v).trans (congrArg (fun c : ℂ ↦ c • v) he), hsel.1, hsel.2.1⟩

set_option maxHeartbeats 1900000 in
/-- For an ambient lowest type, the fine corresponding module and an
irreducible intermediate inducing module can be chosen together. The
intermediate module contains the prescribed coarse type and induces the
original ambient constituent as a subquotient. -/
theorem exists_projectedRelativeInducingSubquotient_of_lowest_hc
    {X : Langlands.HarishChandra.HC.{u} ρX.pair} (hX : (ABPTV.inCoordinates (P := P.pairCoordinates) ρX X).IsIrreducible)
    (δ : CompactType A₀) (μ ξ : C.Weight) (τ : LeviCompactType B)
    (hlow : D.IsLowest (ABPTV.inCoordinates (P := P.pairCoordinates) ρX X).coaction δ) (hδ : D.IsHighestWeight δ μ)
    («hλ» : C.IsLambdaA μ a) (hτ : C.IsLeviHighestWeight τ ξ)
    (hshift : μ = ξ + C.noncompactShift) :
    ∃ Z : Representations.{u} (Q₁).leviPair, Z.IsHarishChandra ∧ Z.IsIrreducible ∧
      Nonempty (ABPTV.BottomLayerSubquotient Q₁ Z X) ∧
      ∃ ξ₀ : C.Weight, μ = ξ₀ + (Cfine).noncompactShift ∧
        (∀ v, Z.action (Q₁).gradingInLevi v = ξ₀ (Cfine).compactGrading • v) ∧
        (∃ (lam : Module.Dual ℂ (Q₁).C.h) (τ₀ : LeviCompactType C₁),
          (Q₁).HasLeviInfinitesimalCharacter Z lam ∧ (Cfine).IsLeviHighestWeight τ₀ ξ₀ ∧ τ₀.Occurs Z.coaction) ∧
      ∃ Y : Representations.{u} Q.leviPair, Y.IsHarishChandra ∧ Y.IsIrreducible ∧ τ.Occurs Y.coaction ∧
        Representations.IsSubquotient Y (U Z) ∧ Nonempty (ABPTV.BottomLayerSubquotient Q Y X) := by
  let C₀ := C.projectedParameterBottomLayerCartan a ha hNonzero hPoints hc
  have «hλ₀» : C₀.IsLambdaA μ a := «hλ»
  have hq₀ : C₀.ContainsLambdaAParabolic a := C.projectedParameterBottomLayerCartan_contains a ha hNonzero hPoints hc
  have hdata := C₀.exists_inducingData_of_lowest_hc hX δ μ a hlow hδ «hλ₀» hq₀
  obtain ⟨Z, τ₀, ξ₀, lam, hZHC, hZ, hχ, hocc₀, hτ₀, hshift₀, hZscalar, hS₀, huniq⟩ := hdata
  letI : FiniteDimensional ℂ (AlgebraicGroupLieAlgebra ℂ B) := Q.compactLeviTangent_finiteDimensional
  have hs := C.projectedParameterRadical_split a ha hNonzero h
  have hu : Q.u ≤ (Q₁).u := by
    change Q.u.toSubmodule ≤ (Q₁).u.toSubmodule
    rw [hs]
    exact le_sup_left
  have htrace := SectionFour.NestedNormalizedParabolicData.noncompactShift_eq_on_outerGrading C₀ C hu hs
  have hξ : ξ₀ C.compactGrading = ξ C.compactGrading := by
    have e := LinearMap.congr_fun (hshift₀.symm.trans hshift) C.compactGrading
    change ξ₀ C.compactGrading + C₀.noncompactShift C.compactGrading =
      ξ C.compactGrading + C.noncompactShift C.compactGrading at e
    rw [htrace] at e
    exact add_right_cancel e
  have hscalar (x : (U Z).V) : (U Z).action Q.gradingInLevi x = (ξ C.compactGrading) • x :=
    ((N).relativeRightInduction_gradingInOuterLevi C₀ C Z lam hχ τ₀ ξ₀ hτ₀ hocc₀ (R).degree x).trans
      (congrArg (fun s : ℂ ↦ s • x) hξ)
  have houter := C.exists_projectedRelativeInducingSubquotient_hc a ha h Z hZHC lam hχ δ τ ξ
    (hshift ▸ hδ) hτ (Classical.choice hS₀) hlow.1 hscalar (fun Y hY ho hsy ↦ huniq Y hY hsy ho)
  exact ⟨Z, hZHC, hZ, hS₀, ξ₀, hshift₀, hZscalar, ⟨lam, τ₀, hχ, hτ₀, hocc₀⟩, houter⟩

end ClassicalFPP.BottomLayerCartan
