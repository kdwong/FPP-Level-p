import ClassicalFPP.ParabolicCompactHermitian
import SharedGK.CanonicalCoordinates
import SharedGK.RadicalDeterminant
import ClassicalFPP.RightCohomologicalFunctor

/-! Normalization and inflation in the canonical coordinates. -/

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

open GKModule

local notation "L" => Equivalence.functor (leviIdentity Q hb)
local notation "π" => positiveProjection Q hb
local notation "ν" => negativeProjection Q hb

private def determinantComponent (Z : GKModule.{0} Q.leviPair) :
    (L).obj (Q.normalizedLevi Z) ≅ (π).twist.obj ((L).obj Z) := by
  refine GK.isoOfLinearEquiv (LinearEquiv.refl ℂ Z.V) ?_ ?_
  · intro k v
    change Z.V at v
    let T := leviPresentation Q hb
    refine (T.action_apply (Q.normalizedLevi Z).coaction k v).trans ?_
    refine (Q.normalizedLevi_atPoint_action Z k.ofConv v).trans ?_
    refine Eq.trans ?_ (GK.twisted_compactAction (π).determinant ((L).obj Z) k v).symm
    exact congrArg₂ (fun (c : ℂ) (x : Z.V) ↦ c • x)
      (congrArg k.ofConv (positiveDeterminant_value Q hb).symm)
      (T.action_apply Z.coaction k v).symm
  · intro x v
    change Z.V at v
    refine (Q.leviDeterminantTwist_apply Z.action x v).trans ?_
    refine Eq.trans ?_ (GK.twisted_lieAction (π).determinant ((L).obj Z) x v).symm
    exact congrArg (fun a : ℂ ↦ Z.action x v + a • v)
      (positiveDeterminant_differential Q hb x).symm

/-- Normalization agrees on every inducing module and morphism. -/
def determinantIdentity :
    Q.determinantFunctor ⋙ L ≅ L ⋙ (π).twist :=
  NatIso.ofComponents (determinantComponent Q hb) (fun _ ↦ GK.hom_ext rfl)

def inflationIdentity :
    Q.parabolicInflationFunctor ⋙ (parabolicIdentity Q hb).functor ≅ L ⋙ (π).inflate :=
  NatIso.ofComponents (fun _ ↦ Iso.refl _) (fun _ ↦ GK.hom_ext rfl)

def oppositeInflationIdentity :
    Q.oppositeInflationFunctor ⋙ (oppositeIdentity Q hb).functor ≅ L ⋙ (ν).inflate :=
  NatIso.ofComponents (fun _ ↦ Iso.refl _) (fun _ ↦ GK.hom_ext rfl)

end ClassicalFPP.ABPTV
