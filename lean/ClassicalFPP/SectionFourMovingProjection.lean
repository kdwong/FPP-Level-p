import ClassicalFPP.SectionFourInitialCompactShifts
import ClassicalFPP.SectionFourRelativeOperatorsOnWalls
import ClassicalFPP.InducedProjectionShift
import ClassicalFPP.SplitRestrictionDescent
import ClassicalFPP.SplitEvaluationSurjective
import ClassicalFPP.SectionFourPrescribedZeroStage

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

variable (U : PrescribedZeroStage e d hd he S s href Z t ht)
local notation "χ₀" v:max => (zeroPrincipalStageParameter c₀ (U.weight v))
local notation "r₀" p:max v:max => (inducedThroughStage N₀ (P₀).preservesBracket (χ₀ v) (U.iso v) p)
local notation "long₀" v:max => (K.family.operator v none lastFlag (ord.initial K v lastFlag))

local notation:max "side₀" a:max => prescribedIntermediateSide e d S a
local notation:max "shift₀" a:max v:max => (prescribedIntermediateAmbientShift e d hd he S s href Z a t v)
local notation:max "first₀" v:max => (K.family.operator v none fstFlag (ord.initial K v fstFlag))
local notation:max "A₁" a:max v:max => (prescribedIntermediateAmbientEvaluation e d hd he S s href Z a t v)
local notation:max "L₁" a:max v:max => (prescribedIntermediateLocalStandard e d hd he S s href Z a t v)
local notation:max "R₁" a:max v:max => (prescribedIntermediateRestriction e d hd he S s href Z a t v)
local notation:max "E₁" a:max v:max => (prescribedIntermediateLocalShift e d hd he S s href Z a t v)
local notation:max "F₁" a:max v:max => (prescribedIntermediateLocalEvaluation e d hd he S s href Z a t v)
local notation:max "M₁" a:max v:max => (prescribedInitialStage e d hd he S s href Z t a v)

/-- The projection induced from the fixed zero Levi is carried
to itself by the ambient compact shift. -/
theorem prescribed_projector_shift (p : U.inner.standard ⟶ U.inner.standard) (v : Ray) :
    IntertwinesCompactShifts (Y₀ o) (Y₀ o) (Y₀ v) (Y₀ v) (r₀ p o) (r₀ p v)
      (shift₀ false (v.val : ℂ)) (shift₀ false (v.val : ℂ)) :=
  inducedThroughStage_shift («N» := N₀) (hP := (P₀).preservesBracket)
    (χ := χ₀ o) (χ' := χ₀ v) (Y := U.inner.standard)
    (U.iso o) (U.iso v) rfl rfl U.inner.evaluation U.inner.separates
    (ε₀ o) (ε₀ v) (U.evaluation o) (U.evaluation v)
    (prescribed_shift_separates (e := e) (d := d) (hd := hd) (he := he) (S := S)
    (s := s) (href := href) (Z := Z) (t := t) false (v.val : ℂ))
    (shift₀ false (v.val : ℂ))
    (prescribed_shift_evaluation (e := e) (d := d) (hd := hd) (he := he) (S := S)
    (s := s) (href := href) (Z := Z) (t := t) false (v.val : ℂ)) p

include ord in
/-- The moving Levi contains the zero Levi. The projection induced
from the latter therefore descends to the former. -/
theorem prescribed_projector_descends (p : U.inner.standard ⟶ U.inner.standard) :
    ∃ b' : (L₁ false 0) ⟶ (L₁ false 0),
      RestrictsToOperator (Y₀ o) (Y₀ o) (L₁ false 0) (L₁ false 0) (r₀ p o) b'
        (R₁ false 0).toLinearMap (R₁ false 0).toLinearMap := by
  let V := M₁ false 0
  let μ := zeroPrincipalStageParameter z₀ (fun _ ↦ 0)
  let r := (R₁ false 0).toLinearMap
  have hy : V.evaluation.comp r = ε₀ o :=
    LinearMap.ext (prescribed_initial_stage_evaluation (e := e) (d := d) (hd := hd) (he := he) (S := S)
    (s := s) (href := href) (Z := Z) (t := t) false 0)
  have hstage : EvaluatesInStages U.inner (V.evaluation.comp r) N₀ (χ₀ o) (U.iso o) :=
    Eq.trans (U.evaluation o) hy.symm
  exact split_stage_descent ord.moving (X := Y₀ o) V U.inner μ (χ₀ o) rfl rfl
    (split_parameterEvaluation_surjective z₀ μ V.standard) r
    (prescribedIntermediateRestriction_isStage e d hd he S s href Z false t 0)
    (U.iso o) hstage p

end ClassicalFPP.SectionFour
