import ClassicalFPP.SectionFourTrivialPrescribedFineCoefficients
import ClassicalFPP.SectionFourTrivialFineWallCompactInclusion
import ClassicalFPP.SectionFourTrivialIntermediateParabolic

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
    (S : Finset (Fin b))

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

local notation "slen" => (complementaryWallTimes x E).card

def prescribedIntermediateSide (target : Bool) : Option (Fin (slen + 1)) :=
  if target then some 0 else none

variable (bside : Bool)

local notation "idx" => prescribedIntermediateSide e d S bside
local notation "a" => prescribedComplementaryFlags e d S s idx
include s href in
theorem prescribedIntermediateSide_refines : ∀ i j : Ax, w c i < w c j → w a i < w a j := by
  cases bside
  · exact href
  · intro i j hij
    change w (s.descendingFlag 0) i < w (s.descendingFlag 0) j
    rw [s.descendingFlag_zero]
    exact (trivialLineIntermediate_signed_lt x E i j).mpr (.inl hij)

include s href in
def prescribedIntermediateCompactRefinement : {φ : (B c) →ₐc[ℂ] (B a) // φ.comp (r c) = r a} :=
  Classical.choice (by
    obtain ⟨φ, hφ⟩ := exists_lemma47SplitCompactRefinement a c (fun i j h ↦ by
      rcases lt_trichotomy (w c i) (w c j) with hij | hij | hij
      · exact ((prescribedIntermediateSide_refines e d S s href bside i j hij).ne h).elim
      · exact hij
      · exact ((prescribedIntermediateSide_refines e d S s href bside j i hij).ne h.symm).elim)
    exact ⟨⟨φ, hφ⟩⟩)

end ClassicalFPP.SectionFour
