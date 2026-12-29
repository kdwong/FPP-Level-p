import SharedGK.Modules.Basic
import SharedGK.FullParabolic.FullParabolic
import SharedGK.CompactFunctors.RegularBernstein
import SharedGK.DerivedFunctors.Derived

/-! Normalized left induction from the whole pair. -/
noncomputable section
open CategoryTheory Langlands.HarishChandra ClassicalFPP ClassicalFPP.ABPTV
namespace Langlands.RealCoveringGroups.HarishChandraPair.FullParabolic

variable {K g : Type} [Group K] [LieRing g] [LieAlgebra ℂ g] (H : HarishChandraPair K g)

local notation "P" => fullProjection H
local notation "T" => fullStable H
local notation "R" => CompactMap.identity H

theorem opposed : Opposed P P where
  intersection := inf_idem _
  sum := by ext; simp

/-- The map on the regular balanced tensor is the action of the Hecke algebra. -/
def bernsteinIso : (R).bernstein ≅ 𝟭 (GK.{0} H) :=
  (R).regularBernsteinIso rfl

def leftBernsteinIso : (R).leftBernstein 0 ≅ 𝟭 (GK.{0} H) := by
  letI := (Adjunction.id.ofNatIsoLeft (bernsteinIso H).symm).isLeftAdjoint
  exact (R).bernstein.leftDerivedZeroIsoSelf ≪≫ bernsteinIso H

def leftLieIso : (T).restrict ⋙ (T).induce ≅ 𝟭 (GK.{0} H) := by
  letI := full H
  letI := faithful H
  exact asIso (T).inductionAdjunction.counit

/-- When both opposed algebras are the whole Lie algebra the normalized
left induced functor in degree zero is the identity up to natural isomorphism. -/
def leftInductionIso :
    (T).restrict ⋙ (R).leftCohomologicalInduction (opposed H) 0 ≅ 𝟭 (GK.{0} H) := by
  let j : (opposed H).normalizedInduction ≅ (T).induce :=
    Functor.isoWhiskerRight (inflationIso H) (T).induce ≪≫ Functor.leftUnitor _
  let e : (R).leftCohomologicalInduction (opposed H) 0 ≅ (T).induce :=
    Functor.isoWhiskerLeft (opposed H).normalizedInduction (leftBernsteinIso H) ≪≫
      Functor.rightUnitor _ ≪≫ j
  exact Functor.isoWhiskerLeft (T).restrict e ≪≫ leftLieIso H

end Langlands.RealCoveringGroups.HarishChandraPair.FullParabolic
