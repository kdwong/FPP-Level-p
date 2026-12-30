import ClassicalFPP.SectionFourTrivialEvaluatedNormalizedInduction
import ClassicalFPP.SectionFourTrivialPrescribedWallGrading
import ClassicalFPP.SectionFourTrivialRelativeWallPair

noncomputable section

set_option quotPrecheck false

open LieAlgebra Langlands.RealCoveringGroups Representation TauCeti.Comodule WithConv
open ClassicalFPP.RationalComodule
open scoped TensorProduct

set_option autoImplicit false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 950000

namespace ClassicalFPP.SectionFour

private local instance (n : ℕ) : IsKilling ℝ (LieAlgebra.Symplectic.sp (Fin n) ℝ) := isKilling_sp
private local instance (n : ℕ) :
    IsKilling ℂ (ℂ ⊗[ℝ] LieAlgebra.Symplectic.sp (Fin n) ℝ) := isKilling_complexification

variable {n m R j b : ℕ}

local notation "J" => Lemma47SplitBlock R j b
local notation "I" => @lemma47SplitBlockAxes R j b
local notation "Ax" => Fin n ⊕ Fin n
local notation "w" => OrdinaryInduction.splitDiagonalWeights (R := ℝ) («I» := Fin n)
local notation:max "B" a:arg => (ℂ ⊗[ℝ] lemma47SplitCompactCoordinate a)
local notation:max "r" a:arg => lemma47SplitCompactComplexRestriction a
local notation:max "L" a:arg => lemma47SplitLeviPair a
local notation "P" => originalSymplecticCartanPair n

variable (e : Fin m ⊕ Sigma (@lemma47SplitBlockAxes R j b) ≃ Fin n)
    (g : Lemma47SplitBlock R j b → ℝ)
    (hg : ∀ j, 0 < g j) (hi : Function.Injective g) (S : Finset (Fin b))

local notation "x" => @lemma47SplitAxis n (Fin m) J I e g
local notation "MovingAxes" => S.map (plateauTrivialLineAxis e)
local notation "N" => (complementaryWallTimes x MovingAxes).card

variable
    (s : ComplementaryWallSequence (lemma47SplitAxis (@lemma47SplitBlockAxes R j b) e g)
      (S.map (plateauTrivialLineAxis e)))
    (href : ∀ u v : Fin n ⊕ Fin n,
      OrdinaryInduction.splitDiagonalWeights (R := ℝ)
          (trivialLineMovingGrading (S.map (plateauTrivialLineAxis e))) u <
        OrdinaryInduction.splitDiagonalWeights (R := ℝ)
          (trivialLineMovingGrading (S.map (plateauTrivialLineAxis e))) v →
      OrdinaryInduction.splitDiagonalWeights (R := ℝ)
          (lemma47SplitAxis (@lemma47SplitBlockAxes R j b) e g) u <
        OrdinaryInduction.splitDiagonalWeights (R := ℝ)
          (lemma47SplitAxis (@lemma47SplitBlockAxes R j b) e g) v)
    (Z : Representations.{0} (lemma47SplitLeviPair (lemma47SplitAxis (@lemma47SplitBlockAxes R j b) e g)))

variable (k : Fin ((complementaryWallTimes (lemma47SplitAxis (@lemma47SplitBlockAxes R j b) e g)
    (S.map (plateauTrivialLineAxis e))).card)) (target : Bool)

local notation "fineIndex" => Option.some (complementaryFineIndex e g S k target)
local notation "fineGrading" => prescribedComplementaryFlags e g S s fineIndex
local notation "y" => s.descendingWall k
local notation "fineCoefficient" => prescribedFineCoefficient e g hg hi S s href Z fineIndex
local notation:max "fineEval" t:arg v:arg =>
  prescribedComplementaryNativeEvaluation e g hg hi S s href Z t v fineIndex

local notation "φ" => prescribedWallCompactRefinement e g S s k target
local notation "lt" => prescribedWallGrade_lt e g S s k target
local notation "sep" => prescribedWallFinePointsSeparate e g hg hi S s href Z k target
local notation "N₀" => lemma47SplitWallNormalizedData fineGrading y (φ).val (φ).property sep lt
local notation:max "χ" t:arg v:arg => lemma47AssociatedDeterminantParameters e fineGrading (plateauTrivialLineParameters S t v)
local notation:max "ξ" t:arg v:arg => (χ t v).pullbackAlong (lemma47SplitWallParabolicInclusion fineGrading y)
  (lemma47SplitWallParabolicInclusion_tangent fineGrading y (φ).val (φ).property sep)
  (lemma47SplitWallParabolicInclusion_adjoint fineGrading y (φ).val (φ).property sep)
local notation "hL" => lemma47SplitWallLevi_preservesBracket y

private def prescribedWallEvaluatedStandard (t : J → ℂ) (v : ℂ) :
    Σ M : Representations.{0} (L y), M.V →ₗ[ℂ] (fineCoefficient).inducing.V :=
  evaluatedNormalizedInduction («P» := L y) («L» := L fineGrading)
    (N₀) hL (ξ t v) (fineCoefficient).inducing

/-- The two local standard modules of an adjacent wall, obtained with the
original coefficients and the restricted determinant differentials. -/
abbrev prescribedWallRelativeStandardModule (t : J → ℂ) (v : ℂ) : Representations.{0} (L y) :=
  (prescribedWallEvaluatedStandard e g hg hi S s href Z k target t v).1

abbrev prescribedWallNativeEvaluation (t : J → ℂ) (v : ℂ) :
    (prescribedWallRelativeStandardModule e g hg hi S s href Z k target t v).V →ₗ[ℂ] (fineCoefficient).inducing.V :=
  (prescribedWallEvaluatedStandard e g hg hi S s href Z k target t v).2

/-- The local inducing evaluation, written in the original coefficient. -/
def prescribedWallRelativeEvaluation (t : J → ℂ) (v : ℂ) :
    (prescribedWallRelativeStandardModule e g hg hi S s href Z k target t v).V →ₗ[ℂ] Z.V :=
  (fineCoefficient).equiv.symm.toLinearMap.comp (prescribedWallNativeEvaluation e g hg hi S s href Z k target t v)

/-- The inclusion of the original fine compact stabilizer into the
compact group of the coarsened flag, in the original coordinates. -/
def prescribedWallOriginalCompactRestriction : (B y) →ₐc[ℂ] (B x) :=
  (fineCoefficient).compact.symm.toBialgHom.comp (φ).val

theorem prescribedWallOriginalCompactRestriction_ambient :
    (prescribedWallOriginalCompactRestriction e g hg hi S s href Z k target).comp (r y) = r x := by
  let C₁ := (fineCoefficient).compact
  let q₁ := (φ).val
  change (C₁.symm.toBialgHom.comp q₁).comp (r y) = r x
  calc
    _ = C₁.symm.toBialgHom.comp (r fineGrading) :=
      (BialgHom.comp_assoc _ _ _).trans (congrArg (fun f ↦ C₁.symm.toBialgHom.comp f) (φ).property)
    _ = C₁.symm.toBialgHom.comp (C₁.toBialgHom.comp (r x)) :=
      congrArg (fun f ↦ C₁.symm.toBialgHom.comp f) (fineCoefficient).restriction.symm
    _ = _ := BialgHom.ext fun v ↦ C₁.symm_apply_apply ((r x) v)

end ClassicalFPP.SectionFour
