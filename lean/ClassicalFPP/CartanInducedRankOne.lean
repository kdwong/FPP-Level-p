import ClassicalFPP.SectionFourOriginalBottomInput
import ClassicalFPP.SectionFourNormalizedStagesInput
import ClassicalFPP.PairTrivialCoefficients

/-! Normalized compact-Cartan induction for the split rank-one group.

The representations below are defined by the actual cohomological
induction functor. Their discrete-series interpretation requires the
separately supplied Salamanca-Riba--Vogan correspondence.
-/

noncomputable section
open LieAlgebra Langlands.RealCoveringGroups
open scoped TensorProduct Classical

set_option autoImplicit false

namespace ClassicalFPP.OrdinaryInduction.RankOneCartan

open SectionFour

attribute [local instance] LieRing.ofAssociativeRing
private local instance : IsKilling ℝ (LieAlgebra.Symplectic.sp (Fin 1) ℝ) := isKilling_sp
private local instance : IsKilling ℂ (ℂ ⊗[ℝ] LieAlgebra.Symplectic.sp (Fin 1) ℝ) :=
  isKilling_complexification

def positiveWeight : Fin 1 → ℤ := fun _ ↦ 2
def negativeWeight : Fin 1 → ℤ := fun _ ↦ -2

private theorem positiveWeight_antitone : Antitone positiveWeight := fun _ _ _ ↦ le_refl _
private theorem negativeWeight_antitone : Antitone negativeWeight := fun _ _ _ ↦ le_refl _

private theorem positiveWeight_content_ne_zero : signedContent positiveWeight ≠ 0 := by
  intro h
  have hi := congrFun h (0 : Fin 1)
  norm_num [positiveWeight, signedContent, absoluteSites, site, splitSymplecticContent] at hi
  norm_num [Multiset.filter_singleton] at hi

private theorem negativeWeight_content_ne_zero : signedContent negativeWeight ≠ 0 := by
  intro h
  have hi := congrFun h (0 : Fin 1)
  norm_num [negativeWeight, signedContent, absoluteSites, site, splitSymplecticContent] at hi
  norm_num [Multiset.filter_singleton] at hi

def positiveParabolic := originalContentParabolic 1 positiveWeight
  positiveWeight_antitone positiveWeight_content_ne_zero

def negativeParabolic := originalContentParabolic 1 negativeWeight
  negativeWeight_antitone negativeWeight_content_ne_zero

/-- The actual normalized Cartan induction on the positive side. -/
def positiveInduced : Representations.{0} (originalSymplecticCartanPair 1).pairCoordinates :=
  positiveParabolic.rightCohomologicalInduction positiveParabolic.degree
    (Representations.trivialCoefficients positiveParabolic.leviPair (ModuleCat.of ℂ ℂ))

/-- The actual normalized Cartan induction on the negative side. -/
def negativeInduced : Representations.{0} (originalSymplecticCartanPair 1).pairCoordinates :=
  negativeParabolic.rightCohomologicalInduction negativeParabolic.degree
    (Representations.trivialCoefficients negativeParabolic.leviPair (ModuleCat.of ℂ ℂ))

end ClassicalFPP.OrdinaryInduction.RankOneCartan
