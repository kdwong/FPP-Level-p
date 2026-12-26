import ClassicalFPP.SectionFourPrescribedRegularity
import ClassicalFPP.SplitStageOperatorRestriction
import ClassicalFPP.SectionFourRelativeFlagStages
import ClassicalFPP.SectionFourTrivialPrescribedWallNativeRestriction

noncomputable section

open CategoryTheory CategoryTheory.Limits LieAlgebra Langlands.RealCoveringGroups
open ClassicalFPP.RationalComodule
open scoped TensorProduct ComplexConjugate

set_option autoImplicit false
set_option quotPrecheck false
set_option cleanup.letToHave false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency true
set_option backward.isDefEq.respectTransparency.types true
set_option maxHeartbeats 400000
set_option maxRecDepth 3000

namespace ClassicalFPP.SectionFour
open OrdinaryInduction
attribute [local instance 100] LieRing.ofAssociativeRing

private local instance (n : ℕ) : IsKilling ℝ (LieAlgebra.Symplectic.sp (Fin n) ℝ) := isKilling_sp
private local instance (n : ℕ) :
    IsKilling ℂ (ℂ ⊗[ℝ] LieAlgebra.Symplectic.sp (Fin n) ℝ) := isKilling_complexification


variable {n : ℕ}
local notation "Ax" => Fin n ⊕ Fin n
local notation "w" => splitDiagonalWeights (R := ℝ) («I» := Fin n)
local notation:max "B" a:arg => (ℂ ⊗[ℝ] lemma47SplitCompactCoordinate a)
local notation:max "res" a:arg => lemma47SplitCompactComplexRestriction a
local notation:max "l" a:arg => lemma47OriginalSplitLeviLie n a
local notation:max "par" a:arg => lemma47OriginalSplitParabolicLie n a
local notation:max "L" a:arg => lemma47SplitLeviPair a
local notation "P₀" => originalSymplecticCartanPair n

local notation "A₀" => (ℂ ⊗[ℝ] compactSymplecticCoordinateAlgebra n)
local notation "E" => symplecticComplexification (I := Fin n)
local notation "P" => (originalSymplecticCartanPair n).pairCoordinates
set_option allowUnsafeReducibility true in
attribute [local irreducible] OrdinaryInduction.NormalizedData.parameterFunctor
  OrdinaryInduction.NormalizedData.parameterEvaluation


variable {m R j b : ℕ}
local notation "J" => Lemma47SplitBlock R j b
local notation "I" => (@lemma47SplitBlockAxes R j b)
local notation "axes" e:max S:max => (Finset.map (plateauTrivialLineAxis e) S)
local notation "slopes" e:max S:max => (trivialLineMovingGrading (axes e S))
local notation "orig" e:max d:max => (lemma47SplitAxis I e d)
local notation "Refines" e:max d:max S:max => (∀ a c : Ax,
  w (slopes e S) a < w (slopes e S) c → w (orig e d) a < w (orig e d) c)


variable (e : Fin m ⊕ Sigma (@lemma47SplitBlockAxes R j b) ≃ Fin n)
    (d : Lemma47SplitBlock R j b → ℝ)
    (hd : ∀ i, 0 < d i) (he : Function.Injective d) (S : Finset (Fin b))
    (s : ComplementaryWallSequence (lemma47SplitAxis (@lemma47SplitBlockAxes R j b) e d)
      (S.map (plateauTrivialLineAxis e)))
    (href : ∀ u v : Fin n ⊕ Fin n,
      OrdinaryInduction.splitDiagonalWeights (R := ℝ)
          (trivialLineMovingGrading (S.map (plateauTrivialLineAxis e))) u <
        OrdinaryInduction.splitDiagonalWeights (R := ℝ)
          (trivialLineMovingGrading (S.map (plateauTrivialLineAxis e))) v →
      OrdinaryInduction.splitDiagonalWeights (R := ℝ)
          (lemma47SplitAxis (@lemma47SplitBlockAxes R j b) e d) u <
        OrdinaryInduction.splitDiagonalWeights (R := ℝ)
          (lemma47SplitAxis (@lemma47SplitBlockAxes R j b) e d) v)
    (Z : GKModule.{0} (lemma47SplitLeviPair (lemma47SplitAxis (@lemma47SplitBlockAxes R j b) e d)))
    (t : Lemma47SplitBlock R j b → ℂ) (ht : ∀ i, conj (t i) = t i)

local notation "x" => (orig e d)
local notation "N" => (complementaryWallTimes x (axes e S)).card
local notation "Flag" => Option (Fin (N + 1))
local notation "Ray" => Set.Ici (0 : ℝ)
local notation "o" => (⟨0, le_refl (0 : ℝ)⟩ : Ray)
local notation "g" => prescribedComplementaryFlags e d S s
local notation "Cf" => prescribedFineCoefficient e d hd he S s href Z
local notation "part" => prescribedComplementaryFlags_associated e d S s href
local notation "Std" => prescribedComplementaryStandardModule e d hd he S s href Z t
local notation "ev" => prescribedComplementaryNativeEvaluation e d hd he S s href Z t

local notation "u" => prescribedSplitExponent e S t
local notation "c₀" => orig e (fun i ↦ (t i).re)
local notation "z₀" => slopes e S
local notation "lastFlag" => (some (Fin.last N) : Flag)
local notation "fstFlag" => (some 0 : Flag)
local notation "D₀" => prescribedSplitSeries e d hd he S s href Z t ht
local notation "Y₀" => (fun v : Ray ↦ (D₀).standard v none)
local notation "ε₀" => (fun v : Ray ↦ (D₀).evaluation v none)
local notation "N₀" => lemma47SplitNormalizedData c₀
local notation "W₀" => (fullLeviFibre x Z)
variable {e d hd he S s href Z t ht}
    (ord : PrescribedRayOrder e d S t)
    (K : (prescribedSplitSeries e d hd he S s href Z t ht).NormalizedValues)

local notation "reg" => K.family.regular

local notation:max "side₀" a:max => prescribedIntermediateSide e d S a
local notation:max "shift₀" a:max v:max => (prescribedIntermediateAmbientShift e d hd he S s href Z a t v)
local notation:max "first₀" v:max => (K.family.operator v none fstFlag (ord.initial K v fstFlag))
local notation:max "A₁" a:max v:max => (prescribedIntermediateAmbientEvaluation e d hd he S s href Z a t v)
local notation:max "L₁" a:max v:max => (prescribedIntermediateLocalStandard e d hd he S s href Z a t v)
local notation:max "R₁" a:max v:max => (prescribedIntermediateRestriction e d hd he S s href Z a t v)
local notation:max "E₁" a:max v:max => (prescribedIntermediateLocalShift e d hd he S s href Z a t v)
local notation:max "F₁" a:max v:max => (prescribedIntermediateLocalEvaluation e d hd he S s href Z a t v)
local notation:max "M₁" a:max v:max => (prescribedInitialStage e d hd he S s href Z t a v)

local notation:max "idx" i:arg a:arg => (Option.some (complementaryFineIndex e d S i a))
local notation:max "V₁" i:arg a:arg v:arg =>
  (prescribedWallRelativeStandardModule e d hd he S s href Z i a t ((v : Ray).val : ℂ))
local notation:max "res₁" i:arg a:arg v:arg =>
  (prescribedWallRestrictionMap e d hd he S s href Z i a t ((v : Ray).val : ℂ)).toLinearMap
local notation:max "st₁" i:arg a:arg v:arg =>
  (prescribedAdjacentStage e d hd he S s href Z t i a ((v : Ray).val : ℂ))
local notation:max "op₁" v:arg i:arg => (K.family.operator v (some (Fin.castSucc i)) (some (Fin.succ i))
  (ord.adjacent K v i))

/-- At the identity, restriction to the moving Levi gives back
the native evaluation of the original induction. -/
theorem prescribed_initial_stage_evaluation (a : Bool) (z : ℂ) (y : (Std z (side₀ a)).V) :
    (M₁ a z).evaluation ((R₁ a z) y) = ev z (side₀ a) y :=
  (prescribedIntermediateRestriction_evaluation e d hd he S s href Z a t z y).trans
    (LinearMap.congr_fun (prescribedIntermediateAmbientEvaluation_eq e d hd he S s href Z t a z) y)

theorem prescribed_initial_relative_operator :
    ∃ T : (L₁ false 0) ⟶ (L₁ true 0),
      RestrictsToOperator (Y₀ o) ((D₀).standard o fstFlag) (L₁ false 0) (L₁ true 0)
        (first₀ o) T (R₁ false 0).toLinearMap (R₁ true 0).toLinearMap := by
  have h := K.on_restrictions (v := o) (a := none) (t := fstFlag) (ord.initial K o fstFlag)
    z₀ (M₁ false 0) (M₁ true 0) (zeroPrincipalStageParameter z₀ (fun _ ↦ 0)) rfl
    (R₁ false 0).toLinearMap (R₁ true 0).toLinearMap
    (prescribedIntermediateRestriction_isStage e d hd he S s href Z false t 0)
    (prescribedIntermediateRestriction_isStage e d hd he S s href Z true t 0)
    (prescribed_initial_stage_evaluation (hd := hd) (he := he) (href := href) false 0)
    (prescribed_initial_stage_evaluation (hd := hd) (he := he) (href := href) true 0)
  exact ⟨h.choose, h.choose_spec.1⟩

/-- Restrict the normalized integral at a single adjacent wall.
If the ambient operator is nonzero, so is the restriction. -/
theorem prescribed_adjacent_relative_operator (v : Ray) (i : Fin N) (hne : op₁ v i ≠ 0) :
    ∃ T : V₁ i false v ⟶ V₁ i true v, T ≠ 0 ∧
      RestrictsToOperator ((D₀).standard v (idx i false)) ((D₀).standard v (idx i true))
        (V₁ i false v) (V₁ i true v) (op₁ v i) T (res₁ i false v) (res₁ i true v) := by
  have hev (a : Bool) (y : ((D₀).standard v (idx i a)).V) :
      (st₁ i a v).evaluation (res₁ i a v y) = (D₀).evaluation v (idx i a) y :=
    LinearMap.congr_fun
      (prescribedWallRestrictionMap_nativeEvaluation e d hd he S s href Z i a t (v.val : ℂ)).2 y
  have h := K.on_restrictions (v := v) (a := some i.castSucc) (t := some i.succ)
    (ord.adjacent K v i) (s.descendingWall i) (st₁ i false v) (st₁ i true v)
    (zeroPrincipalStageParameter (s.descendingWall i) (fun _ ↦ 0)) rfl
    (res₁ i false v) (res₁ i true v)
    (prescribedWallRestriction_isStage e d hd he S s href Z i false t (v.val : ℂ))
    (prescribedWallRestriction_isStage e d hd he S s href Z i true t (v.val : ℂ))
    (hev false) (hev true)
  refine ⟨h.choose, fun hzero ↦ hne ?_, h.choose_spec.1⟩
  apply (D₀).hom_ext
  intro y
  apply congrArg ((D₀).fibre (some i.succ))
  refine (hev true _).symm.trans ((congrArg (st₁ i true v).evaluation (h.choose_spec.1 y)).trans ?_)
  exact (congrArg (fun T ↦ (st₁ i true v).evaluation (GKModule.linearMap T (res₁ i false v y)))
    hzero).trans ((map_zero (st₁ i true v).evaluation).trans
      (map_zero ((D₀).evaluation v (some i.succ))).symm)

end ClassicalFPP.SectionFour
