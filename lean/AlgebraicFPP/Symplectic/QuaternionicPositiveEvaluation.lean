import SharedGK.Modules.Basic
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
set_option quotPrecheck false
set_option cleanup.letToHave false
set_option maxRecDepth 4096
set_option backward.isDefEq.respectTransparency true
set_option backward.isDefEq.respectTransparency.types true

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



set_option Elab.async false
/-- The inverse of the sum of the two continuous characters on the outer
parabolic restricts to a character of its Levi with trivial compact part. -/
private theorem inverse_pullback_character
    {B g l : Type} [CommRing B] [HopfAlgebra ℂ B]
    [LieRing g] [LieAlgebra ℂ g] [LieRing l] [LieAlgebra ℂ l]
    (P : GKCoordinates B l) (Q : GKCoordinates B g)
    (f : l →ₗ⁅ℂ⁆ g) (hi : f.comp P.inclusion = Q.inclusion)
    (ha : (f.toLinearMap.rTensor B).comp P.adjoint.coact =
      Q.adjoint.coact.comp f.toLinearMap)
    (δ χ : PairCharacter Q) (hδ : (δ.value : B) = 1) (hχ : (χ.value : B) = 1) :
    ∃ ψ : PairCharacter P, (ψ.value : B) = 1 ∧
      ∀ X : l, ψ.differential X = -(δ.differential (f X) + χ.differential (f X)) := by
  have hTangentOne
      (D : AlgebraicGroupLieAlgebra ℂ B) : tangentFunctional B D (1 : B) = 0 := by
    change Coalgebra.counit (R := ℂ) (D.val 1) = 0
    rw [D.val.map_one_eq_zero, map_zero]
  let χs : Bool → PairCharacter Q := fun which ↦ if which then δ else χ
  let ζ := PairCharacter.finiteTrivialSum χs (fun which ↦ by
    cases which
    · exact hχ
    · exact hδ)
  have hζ (v : g) : ζ.differential v = δ.differential v + χ.differential v :=
    LinearMap.congr_fun (Fintype.sum_bool (fun which ↦ (χs which).differential.toLinearMap)) v
  let ψ := (OrdinaryInduction.trivialCompactScale Q ζ
    (fun D ↦ (ζ.tangent D).trans (hTangentOne D)) (-1)).pullbackAlong (P := P) f hi ha
  refine ⟨ψ, rfl, fun v ↦ ?_⟩
  change (-1 : ℂ) * ζ.differential (f v) = _
  exact (neg_one_mul _).trans (congrArg Neg.neg (hζ (f v)))

set_option backward.isDefEq.respectTransparency.types false
section CoarseEvaluation

open OrdinaryInduction

variable {A B C g h l : Type}
  [CommRing A] [HopfAlgebra ℂ A] [CommRing B] [HopfAlgebra ℂ B] [CommRing C] [HopfAlgebra ℂ C]
  [LieRing g] [LieAlgebra ℂ g] [LieRing h] [LieAlgebra ℂ h] [LieRing l] [LieAlgebra ℂ l]
  {P : GKCoordinates A g} [P.Presentation] {Q : GKCoordinates C h} [Q.Presentation] {L : GKCoordinates B l} [L.Presentation]
  (O : NormalizedData P Q) (M : NormalizedData Q L)
  (hP : EnvelopingCoaction.PreservesBracket P.adjoint)
  (hQ : EnvelopingCoaction.PreservesBracket Q.adjoint)
  (χ : PairCharacter O.parabolicData.parabolicPair)
  (ξ : PairCharacter M.parabolicData.parabolicPair) (Z : Representations.{0} L)
local notation "pO" => O.parabolicData.parabolic
local notation "pM" => M.parabolicData.parabolic

variable (N : NormalizedData P L) (ν : PairCharacter N.parabolicData.parabolicPair)

local notation "pN" => N.parabolicData.parabolic
local notation "rO" => O.parabolicData.compact.coordinate.toCoalgHom.toLinearMap
local notation "rM" => M.parabolicData.compact.coordinate.toCoalgHom.toLinearMap
local notation "rN" => N.parabolicData.compact.coordinate.toCoalgHom.toLinearMap

/-- When the relative parameter is zero, compatibility of the inducing
characters reduces to additivity of the half-densities and agreement of
the two continuous characters on the fine parabolic. -/
private theorem staged_evaluation_at_zero
    (sectionO : h →ₗ⁅ℂ⁆ pO)
    (hsection : O.parabolicData.projection.comp sectionO = LieHom.id)
    (hj : ((pO).incl.comp sectionO).comp Q.inclusion = O.parabolicData.ambientPair.inclusion)
    (hja : (((pO).incl.comp sectionO).toLinearMap.rTensor C).comp Q.adjoint.coact =
      O.parabolicData.ambientPair.adjoint.coact.comp ((pO).incl.comp sectionO).toLinearMap)
    (a : pN →ₗ⁅ℂ⁆ pO)
    (ha : (pO).incl.comp a = (pN).incl)
    (hmap : ∃ (b : pN →ₗ⁅ℂ⁆ pM) (c : pM →ₗ⁅ℂ⁆ pN),
      (pM).incl.comp b = O.parabolicData.projection.comp a ∧
      a.comp c = sectionO.comp (pM).incl ∧
      N.parabolicData.projection = M.parabolicData.projection.comp b ∧
      (∀ u : pO, O.parabolicData.projection u = 0 → ∃ w : pN, a w = u) ∧
      (∀ w : pN, N.halfDensity.differential w =
        O.halfDensity.differential (a w) + M.halfDensity.differential (b w)) ∧
      (pM).toSubmodule ⊔ Q.inclusion.range.toSubmodule = ⊤)
    (hr : (rM).comp (rO) = rN)
    (he : ∀ w : pN, χ.differential (a w) = ν.differential w)
    (hzero : ∀ v : pM, ξ.differential v = 0)
    (hnil : ∀ ψ₀ : (pO) →ₗ⁅ℂ⁆ ℂ, ∀ u : pO, O.parabolicData.projection u = 0 → ψ₀ u = 0)
    (hν : (ν.value : B) = 1) (hξ : (ξ.value : B) = 1) (hχ : (χ.value : C) = 1)
    (hO : (pO).toSubmodule ⊔ P.inclusion.range.toSubmodule = ⊤) :
    O.StagedEvaluation M hP hQ χ ξ Z N ν ∧
    (pM).toSubmodule ⊔ Q.inclusion.range.toSubmodule = ⊤ := by
  obtain ⟨b, c, hb, hc, hproj, hn, hadd, hM⟩ := hmap
  have hi : sectionO.comp Q.inclusion = O.parabolicData.parabolicPair.inclusion :=
    LieHom.ext fun D ↦ Subtype.ext ((DFunLike.congr_fun hj D).trans
      (DFunLike.congr_fun O.parabolicData.parabolic_inclusion D).symm)
  letI : Module.Flat ℂ C :=
    @Module.Flat.of_free ℂ C _ _ _ (Module.Free.of_divisionRing ℂ C)
  have hi' := rTensor_colinear_of_injective_factor
    (pO).incl.toLinearMap Subtype.val_injective sectionO.toLinearMap
    ((pO).incl.comp sectionO).toLinearMap Q.adjoint.coact
    O.parabolicData.parabolicPair.adjoint.coact O.parabolicData.ambientPair.adjoint.coact
    rfl O.parabolicData.parabolic_adjoint hja
  obtain ⟨ψ, hψ, hψd⟩ := inverse_pullback_character Q O.parabolicData.parabolicPair
    sectionO hi hi' O.halfDensity χ O.compact_trivial hχ
  refine ⟨O.stagedEvaluation_of_nested_parabolics M hP hQ χ ξ Z N ν
    sectionO hsection hj hja a b c ha hb hc hproj hn hr ?_ ?_ ψ hψ hψd hν hξ hχ hO hM, hM⟩
  · intro w
    rw [hadd, he, hzero, add_zero, add_right_comm]
  · intro u hu
    rw [hnil O.halfDensity.differential u hu, hnil χ.differential u hu, add_zero]

end CoarseEvaluation

set_option maxHeartbeats 3600000 in
/-- Induction in stages for a nonnegative monotone quaternionic parameter,
before choosing the chamber coordinates of the inducing coefficient. -/
theorem quaternionic_positive_evaluation (n m : ℕ)
    (degrees : Weight (n + 1)) (c : Fin (n + 1) → ℝ)
    (hpos : (∀ i, 0 ≤ c i) ∧ Monotone c) :
    let s := n + 1
    let d₀ := quaternionicResidualRegularParameters s
    let fineData := quaternionicResidualOrdinaryNormalizedData s m d₀
    let outerData := quaternionicResidualOrdinaryNormalizedData s m c
    let originalPair := originalQuaternionicSymplecticCartanPair (s + m) s
    ∃ stage : QuaternionicOrdinaryCoarseStage s m c,
      ∃ χ : PairCharacter (quaternionicResidualOrdinaryNormalizedData s m c).parabolicData.parabolicPair,
        χ.value = 1 ∧
        (∀ v : quaternionicResidualOrdinaryParabolic s m (quaternionicResidualRegularParameters s),
          χ.differential (stage.fineInclusion v) =
            (quaternionicResidualOrdinaryStandardParameters s m 0 c).differential v) ∧
        (outerData.StagedEvaluation stage.inner originalPair.preservesBracket
          stage.coarse_bracket χ stage.zeroCharacter
          (quaternionicResidualOrdinaryNormalizedCoefficient s m degrees 0)
          fineData (quaternionicResidualOrdinaryStandardParameters s m 0 c)) ∧
        stage.inner.parabolicData.parabolic.toSubmodule ⊔
          (quaternionicResidualOrdinaryLeviPair s m c).inclusion.range.toSubmodule = ⊤ := by
  classical
  intro s d₀ fineData outerData originalPair
  let H (d : Fin s → ℝ) := (1 : ℂ) ⊗ₜ[ℝ] quaternionicResidualSplitElement s m d
  let Lc := quaternionicResidualOrdinaryLevi s m c
  let outerSection : Lc →ₗ⁅ℂ⁆ quaternionicResidualOrdinaryParabolic s m c :=
    LieSubalgebra.inclusion (adjointCentralizer_le_nonnegative (H c))
  have hOuterSection : outerData.parabolicData.projection.comp outerSection = LieHom.id := by
    apply LieHom.ext
    intro v
    exact quaternionicResidualOrdinaryLeviProjection_left s m c v
  refine (quaternionicOrdinary_exists_relative_stage s m c hpos
    (QuaternionicRay.parabolicCoordinates s m) (QuaternionicRay.projectionEntry s m)
    (fun inc same ↦ quaternionicOrdinary_exists_inner_induction s m c inc
      (QuaternionicRay.centralizerIdealLe s m d₀ c same))).elim
    fun stage hstage ↦ ?_
  let inner := stage.inner
  let fineInclusion := stage.fineInclusion
  let zeroCharacter := stage.zeroCharacter
  refine (quaternionicOrdinary_exists_coarse_character n m c
    (QuaternionicRay.splitMatrix s m) (QuaternionicRay.projectionEntry s m)
    fineInclusion stage.fineInclusion_val).elim fun coarseCharacter hχ ↦ ?_
  have hCoarseCharacterValue := hχ.1
  have hCoarseCharacterFine := hχ.2
  have hCoarseKernelCharacter
      (ξ : quaternionicResidualOrdinaryParabolic s m c →ₗ⁅ℂ⁆ ℂ)
      (v : quaternionicResidualOrdinaryParabolic s m c)
      (hv : outerData.parabolicData.projection v = 0) : ξ v = 0 :=
    quaternionicResidualOrdinaryCharacter_radical_zero s m c ξ v
      ((quaternionicResidualOrdinaryLeviProjection_kernel s m c v).mp hv)
  let Z₀ := quaternionicResidualOrdinaryNormalizedCoefficient s m degrees 0
  let fineContinuous := quaternionicResidualOrdinaryStandardParameters s m 0 c
  refine ⟨stage, coarseCharacter, hCoarseCharacterValue, hCoarseCharacterFine, ?_⟩
  refine staged_evaluation_at_zero outerData inner originalPair.preservesBracket
    stage.coarse_bracket coarseCharacter zeroCharacter Z₀ fineData fineContinuous
    outerSection hOuterSection
    (quaternionicResidualOrdinaryLeviPair_inclusion s m c)
    (quaternionicResidualOrdinaryLeviPair_adjoint s m c)
    fineInclusion (LieHom.ext fun v ↦ stage.fineInclusion_val v)
    hstage (LinearMap.ext fun z ↦ stage.compact_square z)
    hCoarseCharacterFine stage.zeroCharacter_differential hCoarseKernelCharacter
    (quaternionicResidualOrdinaryStandardParameters_value s m 0 c)
    (congrArg GroupLike.val stage.zeroCharacter_value)
    (congrArg GroupLike.val hCoarseCharacterValue) ?_
  rw [originalPair.range_eq_fixed]
  exact quaternionicResidualOrdinaryParabolic_compact_sum s m c

end ClassicalFPP.SectionFive
