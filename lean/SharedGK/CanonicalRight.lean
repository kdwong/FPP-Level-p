import SharedGK.CanonicalLie
import SharedGK.CanonicalZuckerman
import SharedGK.JointIsomorphism
import SharedGK.RightInduction

/-! Normalized right cohomological induction, in every degree. -/

noncomputable section
open Langlands.HarishChandra
open CategoryTheory Langlands.RealCoveringGroups LieAlgebra ClassicalFPP.RationalComodule
open scoped TensorProduct
namespace ClassicalFPP.ABPTV

variable {A₀ B g₀ : Type} [CommRing A₀] [HopfAlgebra ℝ A₀]
  [LieRing g₀] [LieAlgebra ℝ g₀] [FiniteDimensional ℝ g₀]
  [IsSemisimple ℝ g₀] [IsKilling ℂ (ℂ ⊗[ℝ] g₀)]
  [CommRing B] [HopfAlgebra ℂ B] {P : CartanPair A₀ g₀}
  (Q : ProperThetaStableParabolic P B)
  [Algebra.FiniteType ℂ (ℂ ⊗[ℝ] A₀)]
  (ha : IsLinearlyReductive.{0} (ℂ ⊗[ℝ] A₀)) (hb : IsLinearlyReductive.{0} B)


/-- The normalization, the rational Lie adjunction and the derived
Zuckerman comparison together identify the functors on morphisms as
well as on objects. -/
def rightInductionIdentity (n : ℕ) :
    Q.rightCohomologicalInductionFunctor n ⋙ (ambientIdentity ha P).functor ≅
      (leviIdentity Q hb).functor ⋙ rightInduction Q ha hb n :=
  composeIdentity (normalizedCoinductionIdentity Q hb) (zuckermanIdentity Q ha hb n)

/-- Right induction in the category of the specified pair, applied to the
given inducing module in its original vector space. -/
abbrev induced (n : ℕ) (Z : GKModule.{0} Q.leviPair) :
    GK.{0} (ambient P ha) :=
  (rightInduction Q ha hb n).obj ((leviIdentity Q hb).functor.obj Z)

def rightInductionIso (n : ℕ) (Z : GKModule.{0} Q.leviPair) :
    (ambientIdentity ha P).functor.obj (Q.rightCohomologicalInduction n Z) ≅
      induced Q ha hb n Z :=
  (rightInductionIdentity Q ha hb n).app Z

theorem induced_joint_subquotient_iff (n : ℕ) (Z : GKModule.{0} Q.leviPair)
    (Y : JointRepresentation.{0} (Points (ℂ ⊗[ℝ] A₀)) (ℂ ⊗[ℝ] g₀)) :
    Y.IsJointSubquotient ((Q.rightCohomologicalInduction n Z).joint
      (ambientPresentation P ha)) (ambient P ha) ↔
    Y.IsJointSubquotient (induced Q ha hb n Z).toJointRepresentation (ambient P ha) := by
  have h := GK.jointSubquotient_iff_of_iso Y (rightInductionIso Q ha hb n Z)
  rw [ambient_joint] at h
  exact h

end ClassicalFPP.ABPTV
