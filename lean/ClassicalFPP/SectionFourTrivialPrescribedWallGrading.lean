import ClassicalFPP.SectionFourTrivialPrescribedStageModules
import ClassicalFPP.SectionFourTrivialFineWallCompactInclusion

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

def complementaryFineIndex (k : Fin N) (target : Bool) : Fin (N + 1) :=
  if target then k.succ else k.castSucc

variable (k : Fin ((complementaryWallTimes (lemma47SplitAxis (@lemma47SplitBlockAxes R j b) e g)
    (S.map (plateauTrivialLineAxis e))).card)) (target : Bool)

local notation "fineIndex" => Option.some (complementaryFineIndex e g S k target)
local notation "fineGrading" => prescribedComplementaryFlags e g S s fineIndex
local notation "y" => s.descendingWall k
local notation "fineCoefficient" => prescribedFineCoefficient e g hg hi S s href Z fineIndex
local notation:max "fineEval" t:arg v:arg =>
  prescribedComplementaryNativeEvaluation e g hg hi S s href Z t v fineIndex

include s k target in
theorem prescribedWallGrade_lt (i j : Ax) (h : w y i < w y j) :
    w fineGrading i < w fineGrading j := by
  cases target
  · exact (s.descendingWall_lt k i j h).1
  · exact (s.descendingWall_lt k i j h).2

include s k target in
private theorem prescribedWallGrade_eq (i j : Ax) (h : w fineGrading i = w fineGrading j) :
    w y i = w y j := by
  cases target
  · exact s.descendingWall_eq_of_fine_eq k (Or.inl h)
  · exact s.descendingWall_eq_of_fine_eq k (Or.inr h)

include s k target in
private theorem prescribedWallCompactRefinement_nonempty :
    Nonempty {φ : (B y) →ₐc[ℂ] (B fineGrading) // φ.comp (r y) = r fineGrading} := by
  obtain ⟨φ, hφ⟩ := exists_lemma47SplitCompactRefinement fineGrading y
    (prescribedWallGrade_eq e g S s k target)
  exact ⟨⟨φ, hφ⟩⟩

include s k target in
def prescribedWallCompactRefinement :
    {φ : (B y) →ₐc[ℂ] (B fineGrading) // φ.comp (r y) = r fineGrading} :=
  Classical.choice (prescribedWallCompactRefinement_nonempty e g S s k target)

include hg hi s href Z k target in
theorem prescribedWallFinePointsSeparate : AlgebraicPointsSeparate (B fineGrading) := by
  intro f h hh
  apply (fineCoefficient).compact.symm.injective
  apply lemma47SplitCompactAlgebraicPointsSeparate (R := R) (j := j) (b := b) (m := m) e g hg hi
  intro z
  exact hh (z.comp (fineCoefficient).compact.symm.toBialgHom.toAlgHom)

end ClassicalFPP.SectionFour
