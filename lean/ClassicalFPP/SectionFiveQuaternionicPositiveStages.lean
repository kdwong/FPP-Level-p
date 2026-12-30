import AlgebraicFPP.Symplectic.QuaternionicPositiveEvaluation
import ClassicalFPP.SectionFourStagedEvaluation
import ClassicalFPP.SectionFiveQuaternionicInnerInduction
import ClassicalFPP.SectionFiveQuaternionicRelativeStage
import ClassicalFPP.SectionFiveQuaternionicCoarseCharacter
import AlgebraicFPP.Symplectic.QuaternionicRayProjection
import AlgebraicFPP.Symplectic.QuaternionicRayCentralizer
import AlgebraicFPP.Symplectic.QuaternionicEvaluationTarget
import AlgebraicFPP.Symplectic.QuaternionicContinuousShift
import ClassicalFPP.SectionFiveQuaternionicOrdinaryRadicalAction
import ClassicalFPP.TensorColinearFactor

noncomputable section
open CategoryTheory CategoryTheory.Limits LieAlgebra Representation UniversalEnvelopingAlgebra
open Langlands.RealCoveringGroups ClassicalFPP.SectionSix ClassicalFPP.RationalComodule
open ClassicalFPP.SectionFour
open scoped TensorProduct CategoryTheory.MonObj BigOperators Classical

set_option autoImplicit false
set_option Elab.async false
set_option quotPrecheck false
set_option cleanup.letToHave false
set_option maxRecDepth 4096
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.SectionFive

attribute [local irreducible] OrdinaryInduction.NormalizedData.parameterFunctor
  OrdinaryInduction.NormalizedData.parameterEvaluation
  TauCeti.GeneralLinear.coordinateHopfAlgebra

attribute [local instance 100] LieRing.ofAssociativeRing

private local instance chamberFibreAddGroup {s : ℕ} (lam : Fin s → ℕ) :
    AddCommGroup (⨂[ℂ] i : Fin s, Sym[ℂ]^(lam i) (ℂ × ℂ)) :=
  Module.addCommMonoidToAddCommGroup ℂ


private local instance (r t : ℕ) : IsKilling ℝ
    (quaternionicSymplecticRealLie (signaturePlaneSign (Fin r) (Fin t))) :=
  quaternionicSymplecticRealLie_isKilling _ (signaturePlaneSign_square _ _)
private local instance (r t : ℕ) : IsKilling ℂ
    (ℂ ⊗[ℝ] quaternionicSymplecticRealLie (signaturePlaneSign (Fin r) (Fin t))) :=
  isKilling_complexification
    («L» := quaternionicSymplecticRealLie (signaturePlaneSign (Fin r) (Fin t)))


private theorem compose_staged_evaluation
    {A g : Type} [CommRing A] [HopfAlgebra ℂ A] [LieRing g] [LieAlgebra ℂ g]
    {P : GKCoordinates A g} [P.Presentation] {X Y Z : Representations.{0} P}
    {V W U : Type} [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
    [AddCommGroup U] [Module ℂ U]
    (j : V →ₗ[ℂ] U) (f : X.V →ₗ[ℂ] V) (e₀ : Y.V →ₗ[ℂ] V)
    (e₁ : W →ₗ[ℂ] V) (e₂ : Z.V →ₗ[ℂ] W)
    (hf : ∃ i : X ≅ Y, e₀.comp (Representations.linearMap i.hom) = f)
    (he : ∃ k : Y ≅ Z, (e₁.comp e₂).comp (Representations.linearMap k.hom) = e₀)
    {R : Prop} (hr : R) :
    ∃ e : X ≅ Z, j.comp (e₁.comp (e₂.comp (Representations.linearMap e.hom))) =
      j.comp f ∧ R := by
  obtain ⟨i, hi⟩ := hf
  obtain ⟨k, hk⟩ := he
  refine ⟨i ≪≫ k, LinearMap.ext fun z ↦ ?_, hr⟩
  exact congrArg j ((LinearMap.congr_fun hk (Representations.linearMap i.hom z)).trans
    (LinearMap.congr_fun hi z))

set_option allowUnsafeReducibility true in
attribute [local reducible] quaternionicChamberStandardFamily quaternionicChamberStandardModule
  quaternionicResidualOrdinaryStandardModule quaternionicCoarseZeroInduction
  CartanPair.parameterMemberEval CartanPair.ordinaryMemberEvaluation

private local instance (s m : ℕ) (c : Fin s → ℝ) :
    CommRing (quaternionicResidualOrdinaryCompactCoordinates s m c) := inferInstance
private local instance (s m : ℕ) (c : Fin s → ℝ) :
    Algebra ℂ (quaternionicResidualOrdinaryCompactCoordinates s m c) := inferInstance
private local instance (s m : ℕ) (c : Fin s → ℝ) :
    Module ℂ (quaternionicResidualOrdinaryCompactCoordinates s m c) := Algebra.toModule
private local instance (s m : ℕ) (c : Fin s → ℝ) :
    HopfAlgebra ℂ (quaternionicResidualOrdinaryCompactCoordinates s m c) := inferInstance
private local instance (s m : ℕ) (c : Fin s → ℝ) : (quaternionicResidualOrdinaryLeviPair s m c).Presentation :=
  quaternionicResidualOrdinaryLeviPresentation s m c

set_option maxHeartbeats 1200000 in
private def positive_stage_identification
    (s m : ℕ) (degrees : Weight s) (c : Fin s → ℝ)
    (stage : QuaternionicOrdinaryCoarseStage s m c)
    (χ : PairCharacter (quaternionicResidualOrdinaryNormalizedData s m c).parabolicData.parabolicPair)
    {U : Type} [AddCommGroup U] [Module ℂ U]
    (j : (quaternionicResidualOrdinarySymmetricCoefficient s m degrees).V ≃ₗ[ℂ] U)
    (R : Prop) : Prop :=
        let X := quaternionicResidualOrdinaryStandardModule s m degrees c
        let Z₀ := quaternionicResidualOrdinaryNormalizedCoefficient s m degrees 0
        let U₀ := quaternionicCoarseZeroInduction s m c stage degrees
        let O := (quaternionicResidualOrdinaryNormalizedData s m c).parameterFunctor χ
          (originalQuaternionicSymplecticCartanPair (s + m) s).preservesBracket
        ∃ e : X ≅ O.obj U₀,
          j.toLinearMap.comp
              ((stage.inner.parameterEvaluation stage.coarse_bracket stage.zeroCharacter Z₀).comp
                (((quaternionicResidualOrdinaryNormalizedData s m c).parameterEvaluation
                  (originalQuaternionicSymplecticCartanPair (s + m) s).preservesBracket χ U₀).comp
                    (Representations.linearMap e.hom))) =
            quaternionicOrdinaryMemberEvaluation s m (quaternionicResidualRegularParameters s)
              (quaternionicResidualOrdinaryStandardParameters s m degrees c)
              (quaternionicResidualOrdinarySymmetricCoefficient s m degrees) j ∧
            R

private theorem staged_evaluation_in_coordinates
    (s m : ℕ) (degrees : Weight s) (c : Fin s → ℝ)
    (stage : QuaternionicOrdinaryCoarseStage s m c)
    (χ : PairCharacter (quaternionicResidualOrdinaryNormalizedData s m c).parabolicData.parabolicPair)
    {U : Type} [AddCommGroup U] [Module ℂ U]
    (j : (quaternionicResidualOrdinarySymmetricCoefficient s m degrees).V ≃ₗ[ℂ] U)
    (hs : (quaternionicResidualOrdinaryNormalizedData s m c).StagedEvaluation stage.inner
      (originalQuaternionicSymplecticCartanPair (s + m) s).preservesBracket stage.coarse_bracket χ
      stage.zeroCharacter (quaternionicResidualOrdinaryNormalizedCoefficient s m degrees 0)
      (quaternionicResidualOrdinaryNormalizedData s m (quaternionicResidualRegularParameters s))
      (quaternionicResidualOrdinaryStandardParameters s m 0 c))
    {R : Prop} (hr : R) :
    positive_stage_identification s m degrees c stage χ j R := by
  unfold positive_stage_identification
  intro X Z₀ U₀ O
  let d₀ := quaternionicResidualRegularParameters s
  let fineData := quaternionicResidualOrdinaryNormalizedData s m d₀
  let outerData := quaternionicResidualOrdinaryNormalizedData s m c
  let originalPair := originalQuaternionicSymplecticCartanPair (s + m) s
  let fineContinuous := quaternionicResidualOrdinaryStandardParameters s m 0 c
  let fineNormalized := (fineData.parameterFunctor fineContinuous originalPair.preservesBracket).obj Z₀
  let rawCoefficient := quaternionicResidualOrdinarySymmetricCoefficient s m degrees
  let originalParameter := quaternionicResidualOrdinaryStandardParameters s m degrees c
  exact compose_staged_evaluation (P := originalPair.pairCoordinates)
    (X := X) (Y := fineNormalized) (Z := O.obj U₀) (V := Z₀.V) (W := U₀.V)
    j.toLinearMap
    (fineData.parameterEvaluation originalPair.preservesBracket originalParameter rawCoefficient)
    (fineData.parameterEvaluation originalPair.preservesBracket fineContinuous Z₀)
    (stage.inner.parameterEvaluation stage.coarse_bracket stage.zeroCharacter Z₀)
    (outerData.parameterEvaluation originalPair.preservesBracket χ U₀)
    (quaternionicResidualOrdinaryCoefficientShift s m degrees c) hs hr

private theorem change_evaluation_witness {S C : Type*}
      {p : C → Prop} {q r t u : S → C → Prop}
      (h : ∃ s c, p c ∧ q s c ∧ r s c ∧ t s c)
      (he : ∀ s c, r s c → t s c → u s c) :
      ∃ s c, p c ∧ q s c ∧ u s c := by
    obtain ⟨s,c,hp,hq,hr,ht⟩ := h
    exact ⟨s,c,hp,hq,he s c hr ht⟩
  
  set_option allowUnsafeReducibility true in
  attribute [local irreducible] OrdinaryInduction.NormalizedData.StagedEvaluation
  
set_option maxHeartbeats 2450000 in
private theorem positive_stages_for_fibre
    (n m : ℕ) (degrees : Weight (n + 1)) (c : Fin (n + 1) → ℝ)
    (hpos : (∀ i, 0 ≤ c i) ∧ Monotone c)
    {U : Type} [AddCommGroup U] [Module ℂ U]
    (j : (quaternionicResidualOrdinarySymmetricCoefficient (n+1) m degrees).V ≃ₗ[ℂ] U) :
    let s := n + 1
    ∃ stage : QuaternionicOrdinaryCoarseStage s m c,
      ∃ χ : PairCharacter (quaternionicResidualOrdinaryNormalizedData s m c).parabolicData.parabolicPair,
        χ.value = 1 ∧
        (∀ v : quaternionicResidualOrdinaryParabolic s m (quaternionicResidualRegularParameters s),
          χ.differential (stage.fineInclusion v) =
            (quaternionicResidualOrdinaryStandardParameters s m 0 c).differential v) ∧
        positive_stage_identification s m degrees c stage χ j
            (stage.inner.parabolicData.parabolic.toSubmodule ⊔
              (quaternionicResidualOrdinaryLeviPair s m c).inclusion.range.toSubmodule = ⊤) :=
    change_evaluation_witness (quaternionic_positive_evaluation n m degrees c hpos)
      (fun stage χ hs hr ↦ staged_evaluation_in_coordinates (n + 1) m degrees c stage χ j hs hr)
  
  set_option allowUnsafeReducibility true in
attribute [local irreducible] CartanPair.parameterMemberEval
set_option allowUnsafeReducibility true in
attribute [local irreducible] quaternionicResidualOrdinaryStandardModule

set_option allowUnsafeReducibility true in
attribute [local reducible] quaternionicChamberStandardFamily quaternionicChamberStandardModule
  positive_stage_identification

set_option maxHeartbeats 1800000 in
/-- For a nonnegative monotone parameter the normalized ordinary induction
in the specified chamber admits induction in stages, compatibly with evaluation
at the identity. -/
theorem quaternionicChamber_positive_induction_in_stages {Λ : Type} (n m : ℕ)
    (lam : Weight (n + 1)) (x : Λ → Fin (n + 1) → ℝ) (p₀ : Λ)
    (positiveChamber : QuaternionicOrdinaryChamber (n + 1))
    (hpos : (∀ i, 0 ≤ quaternionicChamberExponents positiveChamber (x p₀) i) ∧
      Monotone (quaternionicChamberExponents positiveChamber (x p₀))) :
    let s := n + 1
    let a := positiveChamber
    let X := quaternionicChamberStandardFamily s m lam x p₀ a
    let degrees := quaternionicChamberDegrees a lam
    let c := quaternionicChamberExponents a (x p₀)
    ∃ stage : QuaternionicOrdinaryCoarseStage s m c,
      ∃ χ : PairCharacter (quaternionicResidualOrdinaryNormalizedData s m c).parabolicData.parabolicPair,
        χ.value = 1 ∧
        (∀ v : quaternionicResidualOrdinaryParabolic s m (quaternionicResidualRegularParameters s),
          χ.differential (stage.fineInclusion v) =
            (quaternionicResidualOrdinaryStandardParameters s m 0 c).differential v) ∧
        let Z₀ := quaternionicResidualOrdinaryNormalizedCoefficient s m degrees 0
        let U₀ := quaternionicCoarseZeroInduction s m c stage degrees
        let O := (quaternionicResidualOrdinaryNormalizedData s m c).parameterFunctor χ
          (originalQuaternionicSymplecticCartanPair (s + m) s).preservesBracket
        ∃ e : X ≅ O.obj U₀,
          (quaternionicNormalizedChamberFibre s m lam a).comp
              ((stage.inner.parameterEvaluation stage.coarse_bracket stage.zeroCharacter Z₀).comp
                (((quaternionicResidualOrdinaryNormalizedData s m c).parameterEvaluation
                  (originalQuaternionicSymplecticCartanPair (s + m) s).preservesBracket χ U₀).comp
                    (Representations.linearMap e.hom))) =
            quaternionicFamilyEvaluation s m lam x p₀ a ∧
            stage.inner.parabolicData.parabolic.toSubmodule ⊔
              (quaternionicResidualOrdinaryLeviPair s m c).inclusion.range.toSubmodule = ⊤ :=
  positive_stages_for_fibre n m (quaternionicChamberDegrees positiveChamber lam)
    (quaternionicChamberExponents positiveChamber (x p₀)) hpos
    (U := ⨂[ℂ] i : Fin (n + 1), Sym[ℂ]^(lam i) (ℂ × ℂ))
    (quaternionicChamberFibreCoordinates (n + 1) m lam positiveChamber)

end ClassicalFPP.SectionFive
