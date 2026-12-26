import ClassicalFPP.SectionFourPrescribedRegularity
import ClassicalFPP.SectionFourRelativeFlagStages
import ClassicalFPP.SectionFourTrivialPrescribedIntermediateAmbient
import ClassicalFPP.SectionFourTrivialPrescribedIntermediateSeparation
import ClassicalFPP.SectionFourTrivialIntermediateComparison
import ClassicalFPP.SectionFourCompactPointSeparation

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

local notation "side₀" a:max => prescribedIntermediateSide e d S a
local notation "shift₀" a:max v:max => (prescribedIntermediateAmbientShift e d hd he S s href Z a t v)
local notation "first₀" v:max => (K.family.operator v none fstFlag (ord.initial K v fstFlag))
local notation "A₁" a:max v:max => (prescribedIntermediateAmbientEvaluation e d hd he S s href Z a t v)
local notation "L₁" a:max v:max => (prescribedIntermediateLocalStandard e d hd he S s href Z a t v)
local notation "R₁" a:max v:max => (prescribedIntermediateRestriction e d hd he S s href Z a t v)
local notation "E₁" a:max v:max => (prescribedIntermediateLocalShift e d hd he S s href Z a t v)
local notation "F₁" a:max v:max => (prescribedIntermediateLocalEvaluation e d hd he S s href Z a t v)
local notation "M₁" a:max v:max => (prescribedInitialStage e d hd he S s href Z t a v)

/-- The given compact identification respects the native
evaluation on each of the two intermediate flags. -/
theorem prescribed_shift_evaluation (a : Bool) (v : ℂ) (y : (Std 0 (side₀ a)).V) :
    ev v (side₀ a) ((shift₀ a v) y) = ev 0 (side₀ a) y :=
  (LinearMap.congr_fun (prescribedIntermediateAmbientEvaluation_eq e d hd he S s href Z t a v)
    _).symm.trans ((prescribedIntermediateAmbientShift_evaluation e d hd he S s href Z a t v y).trans
      (LinearMap.congr_fun (prescribedIntermediateAmbientEvaluation_eq e d hd he S s href Z t a 0) y))

theorem prescribed_shift_separates (a : Bool) (v : ℂ) :
    ∀ y : (Std v (side₀ a)).V, (∀ k : WithConv (A₀ →ₐ[ℂ] ℂ),
      ev v (side₀ a) (atPoint k.ofConv (Std v (side₀ a)).coaction y) = 0) → y = 0 :=
  fun y hy ↦ prescribedIntermediateAmbientEvaluation_separates e d hd he S s href Z a t v y
    (fun k ↦ (LinearMap.congr_fun
      (prescribedIntermediateAmbientEvaluation_eq e d hd he S s href Z t a v) _).trans (hy k))

/-- The initial normalized integral uses only the differences
fixed by the deformation. -/
theorem prescribed_first_shift (v : Ray) :
    IntertwinesCompactShifts (Y₀ o) ((D₀).standard o fstFlag)
      (Y₀ v) ((D₀).standard v fstFlag) (first₀ o) (first₀ v)
      (shift₀ false (v.val : ℂ)) (shift₀ true (v.val : ℂ)) :=
  prescribed_initial_compact K o v (ord.initial K o fstFlag) (ord.initial K v fstFlag)
    ((pointHomEquiv (compactCoordinateAlgebraicPointsSeparate n)
      (Y₀ o).coaction (Y₀ v).coaction).symm (shift₀ false (v.val : ℂ)).toIntertwiningMap)
    ((pointHomEquiv (compactCoordinateAlgebraicPointsSeparate n)
      ((D₀).standard o fstFlag).coaction ((D₀).standard v fstFlag).coaction).symm
      (shift₀ true (v.val : ℂ)).toIntertwiningMap)
    (prescribed_shift_evaluation (e := e) (d := d) (hd := hd) (he := he)
      (s := s) (href := href) (Z := Z) (t := t) false (v.val : ℂ))
    (prescribed_shift_evaluation (e := e) (d := d) (hd := hd) (he := he)
      (s := s) (href := href) (Z := Z) (t := t) true (v.val : ℂ))

end ClassicalFPP.SectionFour
