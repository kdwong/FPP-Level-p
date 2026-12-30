import ClassicalFPP.SectionFourTrivialPrescribedIntermediateModules
import ClassicalFPP.SectionFourTrivialAssociatedMovingDifferential
import ClassicalFPP.SectionFourTrivialPrescribedStageModules
import ClassicalFPP.SectionFourTrivialPrescribedOriginalParameter
import ClassicalFPP.SectionFourTrivialMovingRelativeTwist

noncomputable section

set_option quotPrecheck false

open LieAlgebra Representation Langlands.RealCoveringGroups CategoryTheory
open ClassicalFPP.RationalComodule
open scoped TensorProduct

set_option autoImplicit false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.SectionFour

variable {n m R j b : ℕ}
local notation "I" => @lemma47SplitBlockAxes R j b
local notation "J" => Lemma47SplitBlock R j b
local notation "Ax" => Fin n ⊕ Fin n
local notation "C" => compactSymplecticCoordinateAlgebra n
local notation "P" => originalSymplecticCartanPair n
local notation:max "B" x:arg => ℂ ⊗[ℝ] lemma47SplitCompactCoordinate x
local notation:max "L" x:arg => lemma47SplitLeviPair x
local notation:max "q" x:arg => lemma47OriginalSplitParabolicLie n x
local notation:max "r" x:arg => lemma47SplitCompactComplexRestriction x
local notation "w" => OrdinaryInduction.splitDiagonalWeights (R := ℝ)

private local instance : IsKilling ℝ (LieAlgebra.Symplectic.sp (Fin n) ℝ) := isKilling_sp
private local instance : IsKilling ℂ (ℂ ⊗[ℝ] LieAlgebra.Symplectic.sp (Fin n) ℝ) := isKilling_complexification

variable (e : Fin m ⊕ Sigma (@lemma47SplitBlockAxes R j b) ≃ Fin n)
    (d : Lemma47SplitBlock R j b → ℝ)
    (hd : ∀ i, 0 < d i) (he : Function.Injective d) (S : Finset (Fin b))

local notation "x" => lemma47SplitAxis I e d
local notation "E" => S.map (plateauTrivialLineAxis e)
local notation "c" => trivialLineMovingGrading E

variable (s : ComplementaryWallSequence (lemma47SplitAxis (@lemma47SplitBlockAxes R j b) e d)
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
    (Z : Representations (lemma47SplitLeviPair (lemma47SplitAxis (@lemma47SplitBlockAxes R j b) e d)))

local notation "slen" => (complementaryWallTimes x E).card

variable (bside : Bool)

local notation "idx" => prescribedIntermediateSide e d S bside
local notation "a" => prescribedComplementaryFlags e d S s idx
local notation "D" => prescribedFineCoefficient e d hd he S s href Z idx
local notation "part" => prescribedComplementaryFlags_associated e d S s href idx

local notation "φ" => prescribedIntermediateCompactRefinement e d S s href bside
local notation "sep" => lemma47WallCompactAlgebraicPointsSeparate a
local notation "lt" => prescribedIntermediateSide_refines e d S s href bside
local notation "N" => lemma47SplitWallNormalizedData a c (φ).val (φ).property sep lt
local notation "inc" => lemma47SplitWallParabolicInclusion a c
local notation "hL" => lemma47SplitWallLevi_preservesBracket c
local notation:max "χ" t:arg v:arg => lemma47AssociatedDeterminantParameters e a (plateauTrivialLineParameters S t v)
local notation:max "ξ" t:arg v:arg => (χ t v).pullbackAlong inc
  (lemma47SplitWallParabolicInclusion_tangent a c (φ).val (φ).property sep)
  (lemma47SplitWallParabolicInclusion_adjoint a c (φ).val (φ).property sep)
local notation:max "Std" t:arg v:arg => prescribedComplementaryStandardModule e d hd he S s href Z t v idx

local notation:max "T" t:arg v:arg => prescribedIntermediateLocalStandard e d hd he S s href Z bside t v

set_option maxHeartbeats 900000 in
/-- The central character of the moving Levi induces the same shift
on the two restrictions, with evaluation fixed in the inducing module. -/
theorem exists_prescribedIntermediateLocalShift (t : J → ℂ) (v : ℂ) :
    HasWallEvaluationPreservingShift a c (φ).val (φ).property sep lt (χ t 0) (χ t v)
      (D).inducing (trivialLineMovingLeviCharacter E v) := by
  have hsingle : ∀ i ∈ E, ∀ j : Ax, w a j = w a (.inl i) → j = .inl i :=
    fun i hi j h ↦ plateauTrivialLine_moving_axes_singleton e d hd he S i hi j ((part j _).mp h)
  have hzero : plateauTrivialLineParameters S t 0 = t := by
    funext i
    rcases i with i | (i | i) <;> simp [plateauTrivialLineParameters]
  have hχ (u : ℂ) : ((χ t u).value : B a) = 1 := rfl
  have hpar (Y : q a) :
      (χ t v).differential Y = (χ t 0).differential Y +
        (trivialLineStageCharacter a E v).differential Y := by
    let derivative (u : J → ℂ) := (lemma47AssociatedDeterminantParameters e a u).differential Y
    have hb : (χ t 0).differential Y = derivative t := congrArg derivative hzero
    have hm : (χ t v).differential Y - (χ t 0).differential Y =
        (trivialLineStageCharacter a E v).differential Y :=
      (congrArg (fun z : ℂ ↦ (χ t v).differential Y - z) hb).trans
        ((lemma47AssociatedDeterminantParameters_moving_differential e d hd he S a part t v Y).trans
          (trivialLineStageCharacter_differential a E v hsingle Y).symm)
    exact (sub_eq_iff_eq_add.mp hm).trans (add_comm _ _)
  exact exists_trivialLineMoving_parameterShift a E (φ).val (φ).property sep lt hsingle
    (χ t 0) (χ t v) (hχ 0) (hχ v) (D).inducing v hpar

end ClassicalFPP.SectionFour
